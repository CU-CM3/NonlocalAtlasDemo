module

public import NonLocalLib.Application.E6ChangeIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The dynamic equation in the weighted physical energy space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Clock

open E6TimePairing Spectral Module
open scoped ContDiff

variable {Y : Type*} [NormedAddCommGroup Y] {a b c : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {σ m : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {U V : ℝ≥0 → State E} {f g : State E}
    {φ : ℝ × E → ℝ}

open Layer

structure Solution (hσ : σ ∈ Ioo (0:ℝ) 2) (m : ℝ) (f : State E)
    (U : ℝ≥0 → State E) (H : ℝ → Dir E hσ) : Prop where
  initial : U 0 = f
  time : Continuous U
  bounded : ∀ t, MemLp (⇑(U t)) ⊤ volume
  energy : MemLp H 2 (volume.restrict (Ioi 0))
  pressure : ∀ᵐ t : ℝ, 0 < t → HasTrace (H t) (pressure m ∘ ⇑(U t.toNNReal))
  equation : ∀ a b : ℝ, 0 < a → a ≤ b → WeakIdentity hσ a b U H

theorem produce (hσ : σ ∈ Ioo (0:ℝ) 2) (hu : Initial.BoundedEnergy hσ m f U) :
    ∃ H, Solution hσ m f (speed (scale hσ) U) H := by
  obtain ⟨hw,hb,G,hg,_,hp,he⟩ := hu
  let c := scale hσ
  have hc : 0 < c := scale_pos hσ
  refine ⟨fun t => Layer.extension E hσ (G (c*t)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · rw [speed,mul_zero,hw.initial]
  · exact hw.time.comp (continuous_const.mul continuous_id)
  · exact fun _ => hb _
  · exact (dilate_sq hc hg).continuousLinearMap_comp (Layer.extension E hσ)
  · filter_upwards [dilate_ae hc hp] with t ht ht'
    rw [speed_eq hc]
    exact ⟨_,trace_extension _,ht (mul_pos hc ht')⟩
  intro a b ha hab
  exact identity_of_boundary (equation hc (he _ _ (mul_pos hc ha) (mul_le_mul_of_nonneg_left hab hc.le)))

-- claim: E6-t7-3@1
/-- Theorem 7.3, p. 21. The inputs include all signs, all positive
powers and all orders in (0,2). The time change calibrates the
weighted physical equation with the precise Γ coefficient of (3.4).
Only positivity of the scalar variational cost is needed. -/
theorem constructed (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (f : State E) (hf : MemLp (⇑f) ⊤ volume) :
    ∃ U H, Solution hσ m f U H ∧
      ∀ g : State E, MemLp (⇑g) ⊤ volume → ∃ V Z, Solution hσ m g V Z ∧
        ∀ t : ℝ≥0, ‖Lp.posPart (U t - V t)‖ ≤ ‖Lp.posPart (f - g)‖ := by
  obtain ⟨U,hu,hl⟩ := Initial.construction hσ hm f hf
  obtain ⟨H,hH⟩ := produce hσ hu
  refine ⟨_,H,hH,?_⟩
  intro g hg
  obtain ⟨V,hv,_⟩ := Initial.construction hσ hm g hg
  obtain ⟨Z,hZ⟩ := produce hσ hv
  exact ⟨_,Z,hZ,fun t => hl g V hv _⟩

#print axioms produce
#print axioms constructed

end Clock

end NonLocalLib.Application.E6Continue
