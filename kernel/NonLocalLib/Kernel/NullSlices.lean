module
public import NonLocalLib.Kernel.CriticalSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Null surfaces and almost-everywhere line identities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

theorem null_projection (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hT : surface k E T = 0) : volume (screenMap e '' T) = 0 := by
  have hd' := dim_screen he
  have h := surface_image (J:=T) (screenMap e).lipschitzWith.lipschitzOnWith k
  rw [surface_eq (show finrank ℝ (Screen e) = k by omega),hT,mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

theorem null_slices (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hT : surface k E T = 0) :
    ∀ᵐ z : Screen e ∂volume, chord T e z = ∅ := by
  have ha : ∀ᵐ z : Screen e ∂volume, z ∉ screenMap e '' T := by
    rw [ae_iff]
    simpa only [not_not,ofPred_mem_eq] using null_projection hd he hT
  exact ha.mono fun _ hz => empty_chord hz

theorem drop_null (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1)
    (hT : surface k E T = 0) (J : Set E) :
    total e J = total e (J \ T) :=
  lintegral_congr_ae (drop_shadow (null_projection hd he hT) J)

theorem encountered_union (he : ‖e‖ = 1)
    {C : ℕ → Set E} (hm : ∀ i, MeasurableSet (C i))
    (hp : Pairwise (Function.onFun Disjoint C))
    (hc : ∀ i, AEMeasurable (encounters e (C i)) volume) :
    AEMeasurable (encounters e (⋃ i, C i)) volume ∧
    total e (⋃ i, C i) = ∑' i, total e (C i) := by
  simp only [total,encounters_union he hm hp]
  exact ⟨AEMeasurable.tsum hc,lintegral_tsum hc⟩

#print axioms null_projection
#print axioms null_slices
#print axioms drop_null
#print axioms encountered_union

end NonLocalLib.Kernel.Slicing
