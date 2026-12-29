module
public import NonLocalLib.Application.I6PhysicalFields
public import NonLocalLib.Application.I6GradedGridCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · uniqueness from physical sections and gluing at knots
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

/-- A path determines both components of an energy vector. -/
theorem path_injective [CompleteSpace H] (B : Base H F) (S : Scale s Y)
    (hinj : Function.Injective B.inc) {z w : energy B S}
    (he : EqOn (path (z : Space F H Y) s) (path (w : Space F H Y) s) (Icc 0 Y)) : z = w := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [reweight S (z : Space F H Y),reweight S (w : Space F H Y),
    energy_compatible B S z.property,energy_compatible B S w.property,
    path_velocity S (z : Space F H Y),path_velocity S (w : Space F H Y),
    ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (Measure.ae_ne volume Y)]
    with t hz hw cz cw dz dw ht hn
  have hu := hinj (cz.trans ((he (Ioc_subset_Icc_self ht)).trans cw.symm))
  have hv := dz.unique (dw.congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hn)] with y hy
    exact he hy))
  rw [hz,hw,weighted,weighted,hu,hv]

theorem glue_paths {Z : Type*} {A : ℕ → ℝ} {f g : ℝ → Z} (hM : 0 < M)
    (he : ∀ i < M, EqOn f g (Icc (A i) (A (i+1)))) :
    EqOn f g (Icc (A 0) (A M)) := by
  induction M with
  | zero => exact (lt_irrefl _ hM).elim
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact he 0 (Nat.succ_pos 0)
    intro t ht
    by_cases hn : t ≤ A n
    · exact ih (Nat.pos_of_ne_zero h0)
        (fun i hi => he i (Nat.lt_succ_of_lt hi)) ⟨ht.1,hn⟩
    exact he n (Nat.lt_succ_self _) ⟨(not_le.mp hn).le,ht.2⟩

#print axioms path_injective
#print axioms glue_paths

end NonLocalLib.Application.I6.Graded.Cylinder
