import DilationAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set Finset Filter Function AddCircle
open scoped Topology ComplexConjugate

noncomputable section
namespace CantorTransfers.Dilation

local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
private abbrev space {p : ℕ} (μ : Invariant p) := Lp ℂ 2 (μ.val : Measure Circle)

private def koop {p : ℕ} (μ : Invariant p) : space μ →L[ℂ] space μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ _ μ.property).toContinuousLinearMap

private def vchar {p : ℕ} (μ : Invariant p) (a : ℤ) : space μ :=
  ContinuousMap.toLp 2 (μ.val : Measure Circle) ℂ (fourier a)

private theorem fourier_z (a t : ℤ) (x : Circle) :
    fourier a (t • x) = fourier (a*t) x := by simp only [fourier_apply,mul_smul]

private theorem koop_char {p : ℕ} (μ : Invariant p) (a : ℤ) :
    koop μ (vchar μ a) = vchar μ (a*p) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving (vchar μ a) μ.property
  have h2 := μ.property.quasiMeasurePreserving.ae_eq_comp
    ((fourier (T:=1) a).coeFn_toLp (p:=2) (𝕜:=ℂ) (μ.val : Measure Circle))
  have h3 := (fourier (T:=1) (a*p)).coeFn_toLp (p:=2) (𝕜:=ℂ) (μ.val : Measure Circle)
  filter_upwards [h1,h2,h3] with x hx hy hz
  change Lp.compMeasurePreserving _ μ.property (vchar μ a) x = _
  change (vchar μ (a*p)) x = fourier (a*p) x at hz
  rw [hx,hz]
  change (vchar μ a) (p • x) = _
  change (vchar μ a) (p • x) = fourier a (p • x) at hy
  rw [hy, ← natCast_zsmul x p, fourier_z]

private theorem iter_char {p : ℕ} (μ : Invariant p) (a : ℤ) (n : ℕ) :
    (koop μ)^[n] (vchar μ a) = vchar μ (a*(p:ℤ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,koop_char,pow_succ,mul_assoc]

private theorem inner_char {p : ℕ} (μ : Invariant p) (a b : ℤ) :
    inner ℂ (vchar μ a) (vchar μ b) =
      ∫ x : Circle, fourier (b-a) x ∂(μ.val : Measure Circle) := by
  rw [vchar,vchar,MeasureTheory.ContinuousMap.inner_toLp]
  simp only [← fourier_neg,← fourier_add,sub_eq_add_neg]

private theorem haar_char {a : ℤ} (ha : a ≠ 0) :
    (∫ x : Circle, fourier a x ∂haarAddCircle) = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ:=haarAddCircle)
    (fourier_add_half_inv_index ha (by norm_num))

private def realchar (a : ℤ) : C(Circle,ℝ) :=
  ⟨fun x => (fourier a x).re, Complex.continuous_re.comp (fourier a).continuous⟩

private theorem shifted_scalar {p : ℕ} (μ : Invariant p) (a : ℤ) (N : ℕ) :
    (inner ℂ (vchar μ a) (koop μ (birkhoffAverage ℂ (koop μ) _root_.id (N+1) (vchar μ a)))).re =
      (∑ n ∈ range (N+1), ∫ x : Circle, realchar a (((p:ℤ)^(n+1)-1) • x)
        ∂(μ.val : Measure Circle)) / ((N:ℝ)+1) := by
  have term (n : ℕ) :
      (inner ℂ (vchar μ a) (koop μ ((koop μ)^[n] (vchar μ a)))).re =
        ∫ x : Circle, realchar a (((p:ℤ)^(n+1)-1) • x) ∂(μ.val : Measure Circle) := by
    rw [iter_char,koop_char,inner_char]
    change _ = ∫ x : Circle, (fourier a (((p:ℤ)^(n+1)-1) • x)).re ∂_
    simp only [fourier_z,mul_sub,mul_one,pow_succ,mul_assoc]
    symm
    exact integral_re ((fourier _).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  simp only [birkhoffAverage,birkhoffSum,id_eq,map_smul,map_sum,inner_smul_right,inner_sum,
    Nat.cast_add_one, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
    ← Complex.ofReal_add, ← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum,term]
  ring

/-- If the dilations p^(n+1)-1 average to Haar, every nonconstant Fourier coefficient vanishes. -/
theorem minus_one_haar_forces_fourier {p : ℕ} (μ : Invariant p) (hg : averageToHaar p μ)
    {a : ℤ} (ha : a ≠ 0) : (∫ x : Circle, fourier a x ∂(μ.val : Measure Circle)) = 0 := by
  let U := koop μ
  let v := vchar μ a
  let K := U.eqLocus (1 : space μ →L[ℂ] space μ)
  let w := K.orthogonalProjectionOnto v
  have hu : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    change ‖Lp.compMeasurePreserving _ μ.property u‖ ≤ _
    simp
  have hc := U.tendsto_birkhoffAverage_orthogonalProjection hu v
  have hw : U (w : space μ) = w := w.property
  have ht : Tendsto (fun N : ℕ => (inner ℂ v (U (birkhoffAverage ℂ U _root_.id (N+1) v))).re)
      atTop (𝓝 (inner ℂ v (w : space μ)).re) := by
    rw [← hw]
    exact (Complex.continuous_re.tendsto _).comp (tendsto_const_nhds.inner (𝕜:=ℂ)
      ((U.continuous.tendsto _).comp (hc.comp (tendsto_add_atTop_nat 1))))
  have htest := hg (realchar a)
  have hh : (∫ x : Circle, realchar a x ∂haarAddCircle) = 0 := by
    change (∫ x : Circle, (fourier a x).re ∂_) = 0
    exact (integral_re (μ:=haarAddCircle) ((fourier (T:=1) a).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).trans (congrArg Complex.re (haar_char ha))
  simp only [U,v,shifted_scalar] at ht
  rw [hh] at htest
  have he := tendsto_nhds_unique ht htest
  have hz : ‖w‖^2 = 0 := by
    rw [← K.re_inner_starProjection_eq_normSq v]
    exact (inner_re_symm (𝕜:=ℂ) (K.starProjection v) v).trans he
  have hw0 : w=0 := norm_eq_zero.mp (by nlinarith [norm_nonneg w])
  have hold : vchar μ 0 ∈ K := by
    change koop μ (vchar μ 0) = vchar μ 0
    simp [koop_char]
  have hs := K.inner_orthogonalProjectionOnto_eq_of_mem_left ⟨vchar μ 0,hold⟩ v
  change inner ℂ (⟨vchar μ 0,hold⟩ : K) w = inner ℂ (vchar μ 0) v at hs
  rw [hw0,inner_zero_right] at hs
  simpa only [v,inner_char,sub_zero] using hs.symm

private def intTest (ρ : Measure Circle) [IsFiniteMeasure ρ] : C(Circle,ℂ) →L[ℂ] ℂ :=
  (innerSL ℂ (ContinuousMap.toLp 2 ρ ℂ (1 : C(Circle,ℂ)))).comp (ContinuousMap.toLp 2 ρ ℂ)

private theorem intTest_apply (ρ : Measure Circle) [IsFiniteMeasure ρ] (f : C(Circle,ℂ)) :
    intTest ρ f = ∫ x, f x ∂ρ := by
  change inner ℂ (ContinuousMap.toLp 2 ρ ℂ (1 : C(Circle,ℂ))) (ContinuousMap.toLp 2 ρ ℂ f) = _
  rw [MeasureTheory.ContinuousMap.inner_toLp]
  simp

/-- For every invariant input probability, these averages converge to Haar exactly at Haar. -/
theorem minus_one_average_iff_haar {p : ℕ} (hp : 1 < p) (μ : Invariant p) :
    averageToHaar p μ ↔ (μ.val : Measure Circle) = haarAddCircle := by
  constructor
  · intro hg
    have hlin : intTest (μ.val : Measure Circle) = intTest haarAddCircle := by
      apply ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
        (span_fourier_closure_eq_top (T:=1)))
      rintro f ⟨a,rfl⟩
      rw [intTest_apply,intTest_apply]
      by_cases ha : a=0
      · subst a
        simp only [fourier_zero,integral_const,probReal_univ,one_smul]
      · rw [minus_one_haar_forces_fourier μ hg ha,haar_char ha]
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let g : C(Circle,ℂ) := ⟨fun x => (f x : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
    have h : intTest (μ.val : Measure Circle) g = intTest haarAddCircle g := congrArg (· g) hlin
    simpa only [intTest_apply,g,ContinuousMap.coe_mk,integral_complex_ofReal,Complex.ofReal_inj] using h
  · intro heq f
    have hterm (n : ℕ) : (∫ x : Circle, f (((p:ℤ)^(n+1)-1) • x) ∂(μ.val : Measure Circle)) =
        ∫ x : Circle, f x ∂haarAddCircle := by
      rw [heq]
      have hpos : 1 < (p:ℤ)^(n+1) := one_lt_pow₀ (by exact_mod_cast hp) (Nat.succ_ne_zero n)
      have hstat := Measure.measurePreserving_zsmul (G:=Circle) haarAddCircle (sub_ne_zero.mpr hpos.ne')
      have hm := integral_map (μ:=haarAddCircle) hstat.measurable.aemeasurable
        (f:=f) f.continuous.aestronglyMeasurable
      rw [hstat.map_eq] at hm
      exact hm.symm
    simp only [hterm,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one]
    convert! (tendsto_const_nhds (α:=ℕ) (x:=∫ x : Circle, f x ∂haarAddCircle) (f:=atTop)) using 1
    ext N
    field_simp

#print axioms minus_one_haar_forces_fourier
#print axioms minus_one_average_iff_haar

end CantorTransfers.Dilation
