import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Tactic

open MeasureTheory Set Finset Filter Function
open scoped Topology

noncomputable section
namespace CantorTransfers.Dilation

abbrev Circle := AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

/-- The invariant probability space, with its actual weak subspace topology. -/
abbrev Invariant (p : ℕ) :=
  {μ : ProbabilityMeasure Circle //
    MeasurePreserving (fun x : Circle => p • x) (μ : Measure Circle) (μ : Measure Circle)}

def moment (μ : ProbabilityMeasure Circle) : ℝ := ∫ x, ‖x‖ ∂(μ : Measure Circle)

private def radiusTest : C(Circle,ℝ) := ⟨(‖·‖),continuous_norm⟩

private theorem continuous_moment : Continuous moment :=
  ProbabilityMeasure.continuous_integral_continuousMap radiusTest

private theorem haar_pos : 0 < ∫ x : Circle, ‖x‖ ∂AddCircle.haarAddCircle := by
  let x : Circle := ((1/2:ℝ) : Circle)
  have hx : x ≠ 0 := by
    change ¬ ((1/2:ℝ) : AddCircle (1:ℝ)) = 0
    rw [AddCircle.coe_eq_zero_iff_of_mem_Ico (by constructor <;> norm_num)]
    norm_num
  exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero continuous_norm
    (HasCompactSupport.of_compactSpace _) (fun _ => norm_nonneg _) (norm_ne_zero_iff.mpr hx)

private theorem power_stationary (p : ℕ) (μ : Invariant p) (n : ℕ) :
    MeasurePreserving (fun x : Circle => (p^n) • x)
      (μ.val : Measure Circle) (μ.val : Measure Circle) := by
  induction n with
  | zero =>
    simpa only [pow_zero,one_nsmul,Function.id_def] using (MeasurePreserving.id (μ.val : Measure Circle))
  | succ n ih =>
    simpa only [pow_succ,mul_nsmul,Function.comp_def] using μ.property.comp ih

/-- A short sum of two orbit digits has bounded mean distance to zero. -/
theorem minus_one_moment (p : ℕ) (μ : Invariant p) (n : ℕ) :
    (∫ x : Circle, ‖(((p:ℤ)^n-1) • x)‖ ∂(μ.val : Measure Circle)) ≤ 2*moment μ.val := by
  let ρ : Measure Circle := μ.val
  have hp := power_stationary p μ n
  have hstat : (∫ x : Circle, ‖(p^n) • x‖ ∂ρ) = moment μ.val := by
    have h := integral_map (μ := (μ.val : Measure Circle)) hp.measurable.aemeasurable (f:=fun t : Circle => ‖t‖)
      continuous_norm.aestronglyMeasurable
    rw [hp.map_eq] at h
    exact h.symm
  have hi (f : Circle → ℝ) (hc : Continuous f) : Integrable f ρ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ x : Circle, (‖(p^n) • x‖ + ‖x‖) ∂ρ := by
      refine integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop)) (fun x => ?_)
      rw [sub_zsmul,one_zsmul,← Int.natCast_pow,natCast_zsmul]
      simpa only [sub_eq_add_neg] using (norm_sub_le ((p^n) • x) x)
    _ = _ := by
      rw [integral_add (hi _ (by fun_prop)) (hi _ continuous_norm),hstat]
      change moment μ.val + moment μ.val = 2 * moment μ.val
      ring

/-- Weak convergence of the Cesàro averaged dilations, stated on continuous test functions. -/
def averageToHaar (p : ℕ) (μ : Invariant p) : Prop :=
  ∀ f : C(Circle,ℝ), Tendsto (fun N : ℕ =>
    (∑ n ∈ range (N+1), ∫ x : Circle, f (((p:ℤ)^(n+1)-1) • x) ∂(μ.val : Measure Circle)) /
    ((N:ℝ)+1)) atTop (𝓝 (∫ x : Circle, f x ∂AddCircle.haarAddCircle))

private def nearZero (p : ℕ) : Set (Invariant p) :=
  {μ | 2*moment μ.val < ∫ x : Circle, ‖x‖ ∂AddCircle.haarAddCircle}

private theorem nearZero_nonempty (p : ℕ) : (nearZero p).Nonempty := by
  let μ : ProbabilityMeasure Circle := ⟨Measure.dirac 0, inferInstance⟩
  have h : MeasurePreserving (fun x : Circle => p • x) (μ : Measure Circle) (μ : Measure Circle) := by
    refine ⟨by fun_prop,?_⟩
    change Measure.map _ (Measure.dirac _) = Measure.dirac _
    rw [Measure.map_dirac' (by fun_prop)]
    simp
  refine ⟨⟨μ,h⟩,?_⟩
  change 2*(∫ x : Circle, ‖x‖ ∂Measure.dirac 0) < _
  simpa using haar_pos

/-- An open set of invariant laws fails the genuine Cesàro weak-convergence test. -/
theorem minus_one_average_not_dense (p : ℕ) :
    ¬ Dense {μ : Invariant p | averageToHaar p μ} := by
  intro hd
  have ho : IsOpen (nearZero p) := isOpen_lt
    (continuous_const.mul (continuous_moment.comp continuous_subtype_val)) continuous_const
  obtain ⟨μ,hμ,ht⟩ := hd.inter_open_nonempty (nearZero p) ho (nearZero_nonempty p)
  have hlim := ht radiusTest
  have bound (N : ℕ) :
      (∑ n ∈ range (N+1), ∫ x : Circle, radiusTest (((p:ℤ)^(n+1)-1) • x) ∂(μ.val : Measure Circle))
        / ((N:ℝ)+1) ≤ 2*moment μ.val := by
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).2
    calc
      _ ≤ ∑ _n ∈ range (N+1), 2*moment μ.val :=
        sum_le_sum (fun n _hn => minus_one_moment p μ (n+1))
      _ = _ := by simp [mul_comm]
  exact (not_le_of_gt hμ) (le_of_tendsto hlim (Eventually.of_forall bound))

#print axioms minus_one_moment
#print axioms minus_one_average_not_dense

end CantorTransfers.Dilation
