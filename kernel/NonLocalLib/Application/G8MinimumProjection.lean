module

public import NonLocalLib.Application.G8MinimumRange
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The variational argument for the weighted Hilbert norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {A : Set X} {P : X →L[ℝ] Y} {C : ℝ}

theorem minimize (ha : A.Nonempty) (hc : IsClosed A) (hv : Convex ℝ A)
    (h : ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ C * ‖P x - P y‖) :
    ∃! x, x ∈ A ∧ ∀ y ∈ A, ‖P x‖^2 / 2 ≤ ‖P y‖^2 / 2 := by
  have hi := closed_image hc h
  have hs : Convex ℝ (P '' A) := hv.linear_image P.toLinearMap
  obtain ⟨u,⟨x,hx,rfl⟩,hn⟩ := exists_norm_eq_iInf_of_complete_convex
    (ha.image P) hi.isComplete hs 0
  have he (z) (hz : z ∈ P '' A) : ‖P x‖ ≤ ‖z‖ := by
    have hh := hn.le.trans (ciInf_le
      (show BddBelow (Set.range (fun w : P '' A => ‖(0:Y)-w.val‖)) from
        ⟨0,by rintro _ ⟨w,rfl⟩; exact norm_nonneg _⟩) ⟨z,hz⟩)
    simpa only [zero_sub,norm_neg] using hh
  refine ⟨x,⟨hx,fun y hy => div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (he _ ⟨y,hy,rfl⟩) _) (by norm_num)⟩,?_⟩
  rintro y ⟨hy,hm⟩
  have eq : ‖P x‖ = ‖P y‖ := by
    apply (he _ ⟨y,hy,rfl⟩).antisymm
    nlinarith [hm x hx,norm_nonneg (P x),norm_nonneg (P y)]
  have ht : P x = P y := by
    by_contra hne
    apply ((norm_midpoint_lt_iff eq).2 hne).not_ge
    apply he
    rw [smul_add]
    exact hs ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ (by norm_num) (by norm_num) (by norm_num)
  have hz := h y hy x hx
  rw [ht,sub_self,norm_zero,mul_zero] at hz
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hz)

end NonLocalLib.Application.G8.Balls.Variational
