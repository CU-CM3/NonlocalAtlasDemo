module
public import NonLocalLib.Application.P19PriceIdentity
public import NonLocalLib.Application.P19DataVersion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The extended elastic and surface functional on genuine representatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
variable {x u₀ v₀ : SliceField U (Body d)}

/-- The full bulk and jump energy. An empty set of deformations gives
infinity, so finite values certify the existence of the SBD structure. -/
def lefm [NeZero d] (k : ℕ) (D : Set (Body d)) (w : Body d → Body d)
    (a β : ℝ) (W : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ s : Deformation k D w, fractureEnergy s (axes d) a β W

theorem lefm_le [NeZero d] (s : Deformation k U w) :
    lefm k U w a β W ≤ fractureEnergy s (axes d) a β W := iInf_le _ s

theorem lefm_mono_rep [NeZero d] (he : w =ᵐ[volume.restrict U] u) :
    lefm k U w a β W ≤ lefm k U u a β W := by
  refine le_iInf fun s => ?_
  obtain ⟨t,ht⟩ := s.same_energy he.symm (axes d) a β W
  exact (lefm_le t).trans_eq ht

theorem lefm_congr [NeZero d] (he : w =ᵐ[volume.restrict U] u) :
    lefm k U w a β W = lefm k U u a β W :=
  le_antisymm (lefm_mono_rep he) (lefm_mono_rep he.symm)

theorem sbd_of_lefm [NeZero d] (he : lefm k U w a β W < ∞) : SBD k U w := by
  obtain ⟨s,_⟩ := iInf_lt_iff.mp he
  exact ⟨s⟩

theorem lefm_price [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M) :
    lefm k U w a β W = price hq U W a β w := by
  refine le_antisymm ?_ (le_iInf fun s =>
    (Deformation.fracture_eq_price hd hk hq L hin hU hb hw hM hm s).symm.le)
  rcases lt_or_eq_of_le (le_top : price hq U W a β w ≤ ∞) with hf|hf
  · obtain ⟨s⟩ := finite_price_sbd hd hk hq L hin hU hb hw hM hm hf
    exact (lefm_le s).trans_eq
      (s.fracture_eq_price hd hk hq L hin hU hb hw hM hm)
  exact le_top.trans_eq hf.symm

theorem lefm_eq_fracture [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w) (hM : 0 ≤ M) (hm : ∀ x, ‖w x‖ ≤ M)
    (s : Deformation k U w) :
    lefm k U w a β W = fractureEnergy s (axes d) a β W :=
  (lefm_price hd hk hq L hin hU hb hw hM hm).trans
    (s.fracture_eq_price hd hk hq L hin hU hb hw hM hm).symm

#print axioms lefm_le
#print axioms lefm_mono_rep
#print axioms lefm_congr
#print axioms sbd_of_lefm
#print axioms lefm_price
#print axioms lefm_eq_fracture

end NonLocalLib.Application.P19.IntegralGeometry
