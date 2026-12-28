module

public import NonLocalLib.Application.H7FifthGenerating
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · The actual finite contour for the L1 decrement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open Real Filter Topology Set MeasureTheory
open scoped NNReal ENNReal
variable {α τ t s r p : ℝ} {x y z : ℂ} {μ : Measure ℝ}
open NonLocalLib.Application.H7Continue (b)
variable {j k m n : ℕ}
open NonLocalLib.Application.H7.OneSided
open NonLocalLib.Application.H9Continue
variable {K d θ δ R : ℝ} {q : ℂ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {U : E →ₗ[ℂ] E} {g x₀ : E} {Y : ℕ → E} {smooth : Bool}

theorem clock_factor (h : diskPoint τ z ≠ 1) :
    diskPoint τ z / (1-diskPoint τ z) = (tick ((τ:ℂ)*z))⁻¹ := by
  have hh := disk_base h
  rw [reciprocalClock,discreteBase] at hh
  have hn := sub_ne_zero.mpr h.symm
  rw [div_eq_mul_inv,hh]
  have he := mul_inv_cancel₀ hn
  rw [hh] at he
  linear_combination -he

theorem transformed_load (Q : Sectorial U K) (hK : 0 < K) (hz : Wedge K z)
    (v : E) (smooth : Bool) [CompleteSpace E] :
    resolve U (forcing (timeTerm smooth U v) q) z =
      (q/(1-q)) • timeTerm smooth U (resolve U v z) := by
  apply same_load Q hK hz
  have hl := resolves Q hK v z hz
  unfold Load at hl ⊢
  rw [forcing,map_smul,smul_comm z,← smul_add]
  cases smooth
  · exact congrArg (fun y => (q/(1-q)) • y) hl
  · simpa only [timeTerm,ite_true,map_add,map_smul] using
      congrArg (fun y => (q/(1-q)) • U y) hl

theorem transformed_value [CompleteSpace E] (A : Narrow K d θ) (a : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K) (v : E) (smooth : Bool)
    (hz : z ∈ patch δ R θ ∪ patch δ R (-θ)) :
    (τ:ℂ) • responseFunction α τ U (timeTerm smooth U v) (diskPoint τ z) =
      discreteTime smooth τ (spectrum α τ) U (resolve U v) z := by
  have hs : diskPoint τ z ∈ sheet τ δ R θ := Or.inr ⟨z,hz,rfl⟩
  have hn : diskPoint τ z ≠ 1 := a.no_pole hs
  rw [responseFunction,transformed_load Q (zero_lt_one.trans_le A.size)
    (sheet_wedge A a ha ha' hs),clock_factor hn,disk_symbol hn,smul_smul]
  rfl

variable {F G : ℂ → E}

theorem finite_scale (t δ R θ : ℝ) (c : ℂ) (F : ℂ → E) :
    c • finiteContour t δ R θ F = finiteContour t δ R θ (fun z => c • F z) := by
  have he : (fun z => Complex.exp ((t:ℂ)*z) • c • F z) =
      (fun z => c • Complex.exp ((t:ℂ)*z) • F z) := funext fun _ => smul_comm _ _ _
  rw [finiteContour,finiteContour,he,contour,contour,branch_scale,branch_scale,
    ← smul_sub,smul_comm]

theorem finite_congr (he : ∀ z ∈ patch δ R θ ∪ patch δ R (-θ), F z = G z) (t : ℝ) :
    finiteContour t δ R θ F = finiteContour t δ R θ G := by
  unfold finiteContour contour
  congr 2
  · apply branch_eq
    intro z hz
    rw [he _ (Or.inl hz)]
  · apply branch_eq
    intro z hz
    rw [he _ (Or.inr hz)]

-- claim: H7-t4-1@1
/-- Exact coefficient extraction on the finite contour for both initializations. -/
theorem difference_inversion [CompleteSpace E] (A : Narrow K d θ) (a : Sector τ δ R θ)
    (ha : 0 < α) (ha' : α < 1) (Q : Sectorial U K)
    (h : DifferenceRows α τ n U (timeTerm smooth U g) Y) :
    Y n = finiteContour ((n:ℝ)*τ) δ R θ
      (discreteTime smooth τ (spectrum α τ) U (resolve U g)) := by
  rw [coefficient_formula a (difference_expansion A a ha ha' Q h)
    (response_analytic A a ha ha' Q _),finite_scale]
  exact finite_congr (fun _ hz => transformed_value A a ha ha' Q g smooth hz) _

#print axioms difference_inversion

end NonLocalLib.Application.H7.Fifth
