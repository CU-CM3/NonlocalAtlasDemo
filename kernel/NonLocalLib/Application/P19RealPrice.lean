module
public import NonLocalLib.Application.P19VolumeLimits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Finite real energies and the vanishing-trace case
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
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}

-- claim: P19-t6-5@2
/-- Finite energies converge as real numbers, including the surface correction. -/
theorem real_limit [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) (hs : shortChords U) (hf : lefm k U (⇑x) a β W < ∞) :
    Tendsto (fun n => Horizon.PD (δ n) W f x) atTop (𝓝 (bodyLimit k x a β W).toReal) := by
  have hq := (axes d).norm_eq_one 0
  obtain ⟨O,hO,hB,hi⟩ := surrounding hb
  obtain ⟨w,hw⟩ := has_version hU hM hx
  have he := (extension_iff hd hk hq L hin hU hb hO hB hi hl hM hw).mpr hf
  have hfin : bodyLimit k x a β W < ∞ := by
    rw [← center_formula hd hk hq L hin hU hb hO hB hi hl hM hw,
      center_lefm hd hk hq L hin hU hb hO hB hM hw]
    exact ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨he,hf⟩).ne (by norm_num)
  refine ((ENNReal.tendsto_toReal hfin.ne).comp
    (body_limit hd hk L hin hU hb hδ ht hM hx hl hs)).congr' ?_
  exact .of_forall fun n => ENNReal.toReal_ofReal (pd_nonnegative L hU hb (hδ n) x)

-- claim: P19-t7-1@2
/-- At a zero mean trace the two interior conclusions follow even without
a short-segment condition. The trace concerns the target alone. -/
theorem interior_zero_trace [NeZero d] (hd : d = k + 1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hδ : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hx : ∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M)
    (hl : ThinLayer U B) (hz : zeroMeanTrace k x) :
    Tendsto (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f x)) atTop
      (𝓝 (lefm k U (⇑x) a β W)) ∧
    ∀ v : ℕ → SliceField U (Body d), Tendsto v atTop (𝓝 x) →
      lefm k U (⇑x) a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop :=
  ⟨(interior_pointwise_iff hd hk L hin hU hb hδ ht hM hx hl).mpr
    (.inr (zero_charge_of_trace hU hb hz)),
    fun _ hv => interior_lower hd hk L hin hU hb hδ ht hM hx hv⟩

#print axioms real_limit
#print axioms interior_zero_trace

end NonLocalLib.Application.P19.IntegralGeometry
