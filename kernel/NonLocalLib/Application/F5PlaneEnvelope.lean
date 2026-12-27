module

public import NonLocalLib.Application.F5PlaneRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform envelopes for translated values and second differences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

theorem gauge_mono (ha : 0 ≤ α) (hxy : ‖x‖ ≤ ‖y‖) : gauge α x ≤ gauge α y :=
  add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hxy (by positivity))

theorem Grows.neg (hf : Grows α f) : Grows α (-f) := by
  obtain ⟨K,hK,h⟩ := hf
  exact ⟨K,hK,fun x => by simpa using h x⟩

theorem Grows.add (hf : Grows α f) (hg : Grows α g) : Grows α (f+g) := by
  obtain ⟨K,hK,h⟩ := hf
  obtain ⟨L,hL,k⟩ := hg
  refine ⟨K+L,by positivity,fun x => ?_⟩
  rw [Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x) (k x))

variable [InnerProductSpace ℝ H]

theorem AtScale.shift (bound : AtScale b C f) (hc : 0 < C)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : b ≤ 1+α)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (z : H) :
    |f (x+z)| ≤ (4*C*R^b)*gauge α z := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have u := bound.recenter hc ha' hb hR hx (R⁻¹ • z)
  rw [smul_inv_smul₀ hr.ne'] at u
  apply u.trans
  apply mul_le_mul_of_nonneg_left (gauge_mono ha _) (by positivity)
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R⁻¹)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)

theorem AtScale.difference (bound : AtScale b C f) (hc : 0 < C)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hb : b ≤ 1+α)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (z : H) :
    |second f x z| ≤ (10*C*R^b)*gauge α z := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  have u := bound.shift hc ha ha' hb hR hx z
  have w := bound.shift hc ha ha' hb hR hx (-z)
  rw [gauge_neg,← sub_eq_add_neg] at w
  have v := (bound _ hR _ hx).trans
    (le_mul_of_one_le_right (by positivity) (gauge_one α z))
  unfold second
  rw [abs_le] at *
  constructor <;> linarith

theorem Grows.shift (hf : Grows α f) (ha : 0 ≤ α) (ha' : α ≤ 1) (x : H) :
    Grows α (fun z => f (x+z)) := by
  obtain ⟨K,hK,bound⟩ := hf.scale ha
  refine ⟨4*K*(1+‖x‖)^(1+α),by positivity,?_⟩
  exact bound.shift hK ha ha' le_rfl (by simp) (by linarith)

end NonLocalLib.Application.F5.Planar
