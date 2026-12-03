import DilationAverage
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Baire.LocallyCompactRegular

open MeasureTheory Set Finset Filter Function
open scoped Topology

noncomputable section
namespace CantorTransfers.Dilation.Question56

local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- The nonatomic inputs whose positive-length Cesàro means converge weakly to Haar. -/
def good (p : ℕ) (c : ℕ → ℤ) : Set (Invariant p) :=
  {μ | NullSingletonClass (μ.val : Measure Circle) ∧
    ∀ f : C(Circle, ℝ), Tendsto (fun N : ℕ =>
      (∑ n ∈ range (N+1), ∫ x : Circle, f (c n • x) ∂(μ.val : Measure Circle)) /
      ((N : ℝ)+1)) atTop (𝓝 (∫ x : Circle, f x ∂AddCircle.haarAddCircle))}

private theorem invariant_compact (p : ℕ) : CompactSpace (Invariant p) := by
  let T : Circle → Circle := fun x => p • x
  have hc : Continuous T := by dsimp [T]; fun_prop
  have heq : {μ : ProbabilityMeasure Circle | MeasurePreserving T
      (μ : Measure Circle) (μ : Measure Circle)} =
      {μ : ProbabilityMeasure Circle | μ.map hc.measurable.aemeasurable = μ} := by
    ext μ
    constructor
    · intro h
      exact ProbabilityMeasure.toMeasure_injective h.map_eq
    · intro h
      exact ⟨hc.measurable, congrArg (fun ν : ProbabilityMeasure Circle => (ν : Measure Circle)) h⟩
  have hclosed : IsClosed {μ : ProbabilityMeasure Circle | MeasurePreserving T
      (μ : Measure Circle) (μ : Measure Circle)} := by
    rw [heq]
    exact isClosed_eq (ProbabilityMeasure.continuous_map hc) continuous_id
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Failure of residuality in the actual ambient space of all invariant laws. -/
theorem minus_one_not_residual (p : ℕ) :
    good p (fun n => (p : ℤ)^(n+1)-1) ∉ residual (Invariant p) := by
  let : CompactSpace (Invariant p) := invariant_compact p
  intro h
  exact minus_one_average_not_dense p ((dense_of_mem_residual h).mono (fun _ hμ => hμ.2))

/-- The universal yes/no assertion in Badea–Grivaux Question 5.6 is false for every base. -/
theorem universal_assertion_false (p : ℕ) (hp : 1 < p) :
    ¬ ∀ c : ℕ → ℤ, StrictMono c → good p c ∈ residual (Invariant p) := by
  intro hall
  apply minus_one_not_residual p
  apply hall
  intro i j hij
  apply sub_lt_sub_right _ 1
  exact pow_lt_pow_right₀ (by exact_mod_cast hp) (Nat.add_lt_add_right hij 1)

#print axioms minus_one_not_residual
#print axioms universal_assertion_false

end CantorTransfers.Dilation.Question56
