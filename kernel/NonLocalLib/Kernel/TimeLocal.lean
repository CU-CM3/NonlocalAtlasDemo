module
public import NonLocalLib.Kernel.TimeIntegrability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting both time terms to the support region
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.TimeProbes
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {d : ℕ} {U : Set (Body d)} {T : ℝ}
variable {F G : ℝ × Body d → ℝ}
  {V W : ℝ → SliceField U ℝ}
variable {D : Set (Body d)} {A : ℝ × Body d → Body d}

theorem section_inner_local (hsub : D ⊆ U) (hs : tsupport A ⊆ Ioo 0 T ×ˢ D)
    (u : SliceField U (Body d)) (t : ℝ) :
    (∫ x in U, ⟪u x,A (t,x)⟫) = ∫ x in D, ⟪u x,A (t,x)⟫ := by
  have h (S : Set (Body d)) (hS : D ⊆ S) : ∀ᵐ x ∂volume, x ∉ S → ⟪u x,A (t,x)⟫ = 0 := by
    filter_upwards with x hx
    have ha : A (t,x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm => hx (hS (hs hm).2)
    rw [ha,inner_zero_right]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero (h U hsub),
    setIntegral_eq_integral_of_ae_compl_eq_zero (h D Subset.rfl)]

theorem vector_term_integrable (hsub : D ⊆ U) (u : SliceField U (Body d))
    (hc : Continuous A) (hk : HasCompactSupport A) (t : ℝ) :
    IntegrableOn (fun x => ⟪u x,A (t,x)⟫) D :=
  (bulk_integrable (Lp.memLp u) (section_mem hc hk U t)).mono_set hsub

#print axioms section_inner_local
#print axioms vector_term_integrable

end NonLocalLib.Kernel.TimeProbes
