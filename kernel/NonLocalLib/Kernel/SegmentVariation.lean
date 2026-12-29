module
public import NonLocalLib.Kernel.LocalAeConstants
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local control of oscillation by both parts of a special derivative
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.SliceLimit
variable {U S : Set ℝ} {w f g : ℝ → ℝ} {a b M : ℝ}

theorem norm_primitive {μ : Measure ℝ} (h : Integrable f μ) (x : ℝ) :
    ‖cumulative μ f x‖ ≤ ∫ t, ‖f t‖ ∂μ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_le_integral h.norm (Eventually.of_forall fun _ => norm_nonneg _))

theorem SpecialLine.oscillation (h : SpecialLine U S w f g)
    (hs : Icc a b ⊆ U) (hab : a < b) :
    ∃ l : ℝ, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Icc a b → ‖w t - l‖ ≤ lineVariation S f g := by
  let F := fun t => cumulative MeasureTheory.volume f t + cumulative (Measure.count.restrict S) g t
  have hv (t) : ‖F t‖ ≤ lineVariation S f g :=
    (norm_add_le _ _).trans (add_le_add (norm_primitive h.volume t) (norm_primitive h.surface t))
  obtain ⟨c,hc,he⟩ := local_constants (r:=fun t => w t - F t) h.domain (by
    intro t ht
    obtain ⟨l,hl⟩ := h.primitive t ht
    exact ⟨l,hl.mono fun y hy => by unfold F; linarith⟩)
  have hq {x} (hx : x ∈ Icc a b) : c a = c x :=
    isPreconnected_Icc.induction₂ (fun i j => c i = c j)
      (fun i hi => ((hc i (hs hi)).filter_mono nhdsWithin_le_nhds).mono fun _ h' => h'.symm)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (left_mem_Icc.mpr hab.le) hx
  refine ⟨c a,local_full_global ?_⟩
  intro x
  by_cases hx : x ∈ Icc a b
  · filter_upwards [he x (hs hx)] with y hy _
    rw [hq hx,← hy,sub_sub_cancel]
    exact hv y
  filter_upwards [Eventually.filter_mono inf_le_left (isClosed_Icc.isOpen_compl.mem_nhds hx)]
    with y hy h'
  exact False.elim (hy h')

#print axioms norm_primitive
#print axioms SpecialLine.oscillation

end NonLocalLib.Kernel.Slicing
