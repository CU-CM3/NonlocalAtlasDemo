module
public import NonLocalLib.Application.P19ZeroExtension
public import NonLocalLib.Application.P19LayerData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Extension estimates on bodies with a thin inner layer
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

theorem bound_whole [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hw : BoundedVersion x w M) (he : 0 < ε) :
    exteriorPrice hq W f ε x ≤
      2 * (lefm k U (⇑x) a β W + allowance d K β B) := by
  have hh := (longitudinal hq).layer_bound hq (normalization_nonneg d) L.cap L.meas L.bound
    L.nonneg L.concave L.continuous L.initial L.start L.stop hU hb hw.1 hw.mem hl he
  rw [hw.cost (longitudinal hq) hU L.meas L.profile.measurable he,
    ← physical_slice L hq hU hb he x] at hh
  rw [body_lefm hd hk hq L hin hU hb hM hw]
  refine (le_trans le_self_add (exact_count L hq hU hb he x).le).trans ?_
  exact mul_le_mul_right hh _

theorem controlled_extension [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    lefm k U (⇑x) a β W ≤ lefm k O (zeroOutside x) a β W ∧
    lefm k O (zeroOutside x) a β W ≤
      2 * (lefm k U (⇑x) a β W + allowance d K β B) := by
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  have hp (n) : 0 < s n := by unfold s; positivity
  have ht : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rw [zero_lefm hd hk hq L hin hU hO hB hM hw]
  constructor
  · rw [body_lefm hd hk hq L hin hU hb hM hw]
    exact compare_windows L hq hU hb hO hB hp ht hM hw hi
  exact le_of_tendsto (outer_limit L hq hU hb hO hB hp ht hM hw hi)
    (.of_forall fun n => bound_whole hd hk hq L hin hU hb hl hM hw (hp n))

theorem extension_iff [NeZero d] (hd : d = k + 1) (hk : 0 < k) (hq : ‖q‖ = 1)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hl : ThinLayer U B) (hM : 0 ≤ M) (hw : BoundedVersion x w M) :
    lefm k O (zeroOutside x) a β W < ∞ ↔ lefm k U (⇑x) a β W < ∞ := by
  obtain ⟨h,g⟩ := controlled_extension hd hk hq L hin hU hb hO hB hi hl hM hw
  exact ⟨fun he => h.trans_lt he,fun he => g.trans_lt (ENNReal.mul_lt_top
    (by simp) (ENNReal.add_lt_top.mpr ⟨he,lt_top_iff_ne_top.mpr (allowance_finite _ _ _ _)⟩))⟩

#print axioms bound_whole
#print axioms controlled_extension
#print axioms extension_iff

end NonLocalLib.Application.P19.IntegralGeometry
