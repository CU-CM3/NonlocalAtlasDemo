module
public import NonLocalLib.Kernel.SpecialSections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slicing a compactly supported Sobolev field by the weak identity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PhaseField
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} {k : ℕ} {U : Set E}
    {u v : E → ℝ} {G F : E → E} {h ε η : ℝ}

structure WeakField (u : E → ℝ) (G : E → E) : Prop where
  meas : Measurable u
  grad : Measurable G
  base : Integrable u
  density : Integrable G
  square : Integrable (fun x => u x ^ 2)
  energy : Integrable (fun x => ‖G x‖ ^ 2)
  weak : ∀ e : E, ‖e‖ = 1 → ∀ φ : E → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ →
    -(∫ x, u x * fderiv ℝ φ x e) = ∫ x, ⟪G x,e⟫ * φ x

omit [FiniteDimensional ℝ E] in
theorem vacant (k : ℕ) : Oriented k (∅ : Set E) (fun _ => (0:E)) := by
  refine ⟨MeasurableSet.empty,measurable_const,fun _ => ∅,?_,?_,?_,?_⟩
  · intro i
    exact ⟨MeasurableSet.empty,by simp,continuous_const.continuousOn,by simp⟩
  · intro i j _
    exact disjoint_left.mpr fun _ hx _ => hx.elim
  · simp
  simp

theorem WeakField.sections (H : WeakField u G) (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) :
    ∀ᵐ z : Screen e ∂volume, SpecialLine univ ∅ (u ∘ point e z)
      ((fun x => ⟪G x,e⟫) ∘ point e z) (fun _ => 0) := by
  have hh : Directional k univ ∅ (fun _ => 0) e (univ.indicator u)
      (univ.indicator (fun x => ⟪G x,e⟫)) (fun _ => 0) := by
    rw [indicator_univ,indicator_univ]
    refine ⟨isOpen_univ,vacant k,empty_subset _,H.base,Integrable.inner_const H.density e,
      measurable_const,integrable_zero _ _ _,?_⟩
    intro φ hφ hk _
    simpa using H.weak e he φ hφ hk
  simpa [chord,Function.comp_def] using hh.special hd he

#print axioms vacant
#print axioms WeakField.sections

end NonLocalLib.Kernel.PhaseField
