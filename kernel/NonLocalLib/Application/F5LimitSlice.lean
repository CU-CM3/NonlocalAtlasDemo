module

public import NonLocalLib.Application.F5LimitProbe
public import NonLocalLib.Application.F5LimitFubini
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric annular curvature in coordinates on the limiting plane
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
local notation "μH" => (volume : Measure H)
local notation "prodV" => (Measure.prod (volume : Measure H) (volume : Measure ℝ))

def samplePair (L : H →ₗᵢ[ℝ] X) (e w : X) (a s t R : ℝ) (E : Set X) (q : X)
    (y : H) (l : ℝ) :=
  let z := probe L e w a y l
  FlatScale.symm E q z * shell s t R z

def slice (L : H →ₗᵢ[ℝ] X) (e w : X) (a s t R : ℝ) (E : Set X) (q : X) :=
  ∫ y, ∫ l, samplePair L e w a s t R E q y l

variable [NeZero n]

theorem Frame.integral (h : Frame e L) :
    ∃ κ > (0:ℝ), ∀ (w : X) (a s t R : ℝ) (E : Set X) (q : X),
      0 < ⟪w,e⟫ → 0 < a → 0 < s → 0 < t → 0 < R → MeasurableSet E →
      slice L e w a s t R E q =
        ⟪w,e⟫/a * (κ * (2 * (truncated s t E q - truncated s R E q))) := by
  obtain ⟨κ,hκ,eq⟩ := h.slicing
  refine ⟨κ,hκ,fun w a s t R E q hw ha hs ht hr he => ?_⟩
  let f := fun z => FlatScale.symm E q z * shell s t R z
  have hi : Integrable f vol := by
    have hm := shell_int hs ht hr he q
    refine (hm.add hm.comp_neg).congr (Eventually.of_forall fun z => ?_)
    simp [f,FlatScale.symm,shell,cut,add_mul]
  have u : ∀ y, (∫ l, samplePair L e w a s t R E q y l) =
      ⟪w,e⟫/a * ∫ l : ℝ, f (L y + l • e) :=
    fun y => line_shift ha hw ⟪w,L y⟫ (fun l => f (L y + l • e))
  unfold slice
  simp_rw [u]
  rw [integral_const_mul,eq f hi]
  unfold f
  rw [integral_symm hs ht hr he]

omit [NeZero n] [FiniteDimensional ℝ H] in
theorem pair_measurable (he : MeasurableSet E) (e w q : X)
    (a s t R : ℝ) :
    Measurable (Function.uncurry (samplePair L e w a s t R E q)) := by
  have u := probe_cont (L:=L) e w a
  have h : Measurable (fun z : X => FlatScale.symm E q z * shell s t R z) :=
    (((phase_meas he).comp (measurable_const.add measurable_id)).add
      ((phase_meas he).comp (measurable_const.add measurable_neg))).mul
        ((cut_meas _ _ _).sub (cut_meas _ _ _))
  exact h.comp u.measurable

end NonLocalLib.Application.F5.Passage
