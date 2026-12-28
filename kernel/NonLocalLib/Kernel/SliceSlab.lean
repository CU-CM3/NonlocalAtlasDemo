module

public import NonLocalLib.Kernel.SliceDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Counting each oriented line once by integrating base points in a unit slab -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}

abbrev Body (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Integration over this unit slab and the full line counts each
spatial point once. It avoids a choice of a frame in each hyperplane. -/
def slab (e : Body d) := {y : Body d | ⟪y,e⟫ ∈ Ioo (0:ℝ) 1}

theorem slab_meas (e : Body d) : MeasurableSet (slab e) :=
  (isOpen_Ioo.preimage (show Continuous (fun y => ⟪y,e⟫) by fun_prop)).measurableSet

theorem slab_at {e : Body d} (he : ‖e‖ = 1) (x : Body d) (v : ℝ≥0∞) :
    (∫⁻ t : ℝ, (slab e).indicator (fun _ => v) (x - t • e)) = v := by
  have h (t : ℝ) : (slab e).indicator (fun _ => v) (x - t • e) =
      (Ioo (0:ℝ) 1).indicator (fun _ => v) (⟪x,e⟫-t) := by
    simp [Set.indicator,slab,inner_sub_left,real_inner_smul_left,he]
  simp_rw [h]
  rw [lintegral_sub_left_eq_self,lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo]
  simp

theorem slab_change {e : Body d} (he : ‖e‖ = 1) {F : Body d → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ y in slab e, ∫⁻ t : ℝ, F (y + t • e)) = ∫⁻ x, F x := by
  let G := fun (t : ℝ) (x : Body d) => (slab e).indicator (fun _ => F x) (x-t • e)
  have hG : Measurable (Function.uncurry G) := by
    have hm : Measurable (fun p : ℝ × Body d => p.2-p.1 • e) :=
      (show Continuous _ by fun_prop).measurable
    have hh := (hf.comp (measurable_snd (α := ℝ))).indicator ((slab_meas e).preimage hm)
    convert hh using 1
    ext p
    by_cases h : p.2-p.1 • e ∈ slab e <;>
      simp [Function.uncurry,G,Set.indicator,Set.mem_preimage,h]
  rw [lintegral_lintegral_swap (f := fun y (t : ℝ) => F (y+t • e))
    (hf.comp (show Continuous (fun p : Body d × ℝ => p.1+p.2 • e) by fun_prop).measurable).aemeasurable]
  have ht (t : ℝ) : (∫⁻ y in slab e, F (y+t • e)) = ∫⁻ x, G t x := by
    rw [← lintegral_indicator (slab_meas e),← lintegral_add_right_eq_self (G t) (t • e)]
    apply lintegral_congr
    intro y
    unfold G
    rw [add_sub_cancel_right]
    by_cases hy : y ∈ slab e <;> simp [hy]
  simp_rw [ht]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  exact lintegral_congr fun x => slab_at he x (F x)

#print axioms slab_meas
#print axioms slab_at
#print axioms slab_change
end NonLocalLib.Kernel.SliceLimit
