module

public import NonLocalLib.Application.E6InitialCover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · An energy estimate from zero to infinity for bounded data
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Initial

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t s b B : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {u v : bounded μ}

theorem whole (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) {G : ℝ → Energy κ}
    (hG : ∀ t > 0, Power κ m (T.evolve t.toNNReal f.val) (G t))
    (hi : ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b))) :
    MemLp G 2 (volume.restrict (Ioi 0)) ∧
      (∫ t in Ioi (0:ℝ), ‖G t‖^2) ≤ storage μ m f.val := by
  have hp (t : ℝ) (ht : 0 < t) : Power κ m (T.run t.toNNReal f).val (G t) := by
    rw [← T.agree]
    exact hG t ht
  apply cover (storage_nn hm f)
  intro a b ha hb
  have h := drop hκ hm hT f (Real.toNNReal_pos.mpr ha) (hp a ha)
  have hs := sub_nonneg.mp ((show 0 ≤ (a.toNNReal:ℝ) * ‖G a‖^2 by positivity).trans h)
  exact ⟨hi a b ha hb,(slab hκ hm hT f ha hb hp (hi a b ha hb)).trans
    ((sub_le_self _ (storage_nn hm _)).trans hs)⟩

#print axioms whole

end Initial

end NonLocalLib.Application.E6Continue
