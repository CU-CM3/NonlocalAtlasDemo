module

public import NonLocalLib.Application.F4ContinueDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, Assumption 5.1 and a strict upper test at a maximum

The barrier has the precise cutoff and the power R³ from p. 611.
A second, arbitrarily small capped quadratic enforces the strict
touching convention in Definition 2.2.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v w q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {δ R ε η M : ℝ}
local notation "X" => Space n

def dome (R : ℝ) (z : X) := min 1 (‖z‖^2/R^3)

def PositiveBarrier (K : Set (X → ℝ)) :=
  ∃ R₀ ≥ (1:ℝ), ∀ R > R₀, ∃ δ > (0:ℝ), ∀ k ∈ K, ∀ x ∈ ball (0:X) R,
    δ < linear k (dome R) x

theorem dome_regular (R : ℝ) : Continuous (dome (n:=n) R) := by
  unfold dome
  fun_prop

theorem dome_pos (hR : 1 < R) {z : X} (hz : z ≠ 0) : 0 < dome R z :=
  lt_min zero_lt_one (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) (pow_pos (zero_lt_one.trans hR) _))

theorem dome_range (hR : 1 < R) (z : X) : dome R z ∈ Icc (0:ℝ) 1 := by
  have h : 0 < R := by linarith
  exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩

theorem dome_data (hR : 1 < R) : Datum (dome (n:=n) R) := by
  refine ⟨(dome_regular _).measurable,1,one_pos,fun z => ?_⟩
  rw [abs_of_nonneg (dome_range hR z).1]
  exact (dome_range hR z).2

theorem dome_smooth (hR : 1 < R) (hx : x ∈ ball (0:X) R) : ContDiffAt ℝ 2 (dome R) x := by
  have hp : 0 < R := by linarith
  have hs : ContDiff ℝ 2 (fun y : X => ‖y‖^2/R^3) := (contDiff_id.norm_sq ℝ).div_const _
  have hh : ‖x‖^2/R^3 < 1 := by
    rw [div_lt_one (by positivity)]
    rw [mem_ball_zero_iff] at hx
    exact (pow_lt_pow_left₀ hx (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)).trans
      (pow_lt_pow_right₀ hR (by norm_num))
  refine hs.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [(hs.continuous.tendsto x).eventually (gt_mem_nhds hh)] with y hy
  exact min_eq_right hy.le

def cap (R M ε η : ℝ) (x y : X) := M - ε*dome R y + η*dome R (y-x)

theorem cap_data (hR : 1 < R) (M ε η : ℝ) (x : X) : Datum (cap R M ε η x) := by
  refine ⟨(show Continuous (cap R M ε η x) by
    have hh := dome_regular (n:=n) R
    unfold cap
    fun_prop).measurable,|M|+|ε|+|η|+1,by positivity,fun y => ?_⟩
  have hh (c : ℝ) (z : X) : |c*dome R z| ≤ |c| := by
    rw [abs_mul,abs_of_nonneg (dome_range hR z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (dome_range hR z).2
  unfold cap
  exact (abs_add_le _ _).trans ((add_le_add
    ((abs_sub _ _).trans (add_le_add le_rfl (hh _ _))) (hh _ _)).trans
      (le_add_of_nonneg_right zero_le_one))

theorem cap_smooth (hR : 1 < R) (hx : x ∈ ball (0:X) R) (M ε η : ℝ) :
    ContDiffAt ℝ 2 (cap R M ε η x) x := by
  have hh := dome_smooth hR hx
  have ht : ContDiffAt ℝ 2 (dome R) (x-x) :=
    dome_smooth hR (by rw [sub_self]; exact mem_ball_self (by linarith))
  exact (contDiffAt_const.sub (contDiffAt_const.mul hh)).add
    (contDiffAt_const.mul (ht.comp x (f:=fun y => y-x) (contDiffAt_id.sub contDiffAt_const)))

theorem cap_touch (hR : 1 < R) (hx : x ∈ ball (0:X) R) (hη : 0 < η)
    (hh : ∀ y, w y + ε*dome R y ≤ w x + ε*dome R x) :
    Above (cap R (w x + ε*dome R x) ε η x) w x := by
  refine ⟨cap_data hR _ _ _ _,cap_smooth hR hx _ _ _,by simp [cap,dome],fun y => ?_,?_⟩
  · unfold cap
    linarith [hh y,mul_nonneg hη.le (dome_range hR (y-x)).1]
  refine Eventually.of_forall fun y hy => ?_
  unfold cap
  linarith [hh y,mul_pos hη (dome_pos hR (sub_ne_zero.mpr hy))]

theorem jump_cap (R M ε η : ℝ) (x z : X) :
    jump (cap R M ε η x) x z = -ε*jump (dome R) x z + η*jump (dome R) 0 z := by
  simp only [jump,cap,add_sub_cancel_left,sub_self,zero_add]
  ring

theorem linear_cap (hR : 1 < R) (hx : x ∈ ball (0:X) R)
    (hen : Envelope K W) (hk : k ∈ K) (M ε η : ℝ) :
    linear k (cap R M ε η x) x = -ε*linear k (dome R) x + η*linear k (dome R) 0 := by
  have h₁ := hen.integrable_member (dome_data hR) (quad_of_smooth (dome_smooth hR hx)) hk
  have h₂ := hen.integrable_member (dome_data hR) (quad_of_smooth (dome_smooth hR
    (mem_ball_self (zero_lt_one.trans hR)))) hk
  have heq (z : X) : k z * jump (cap R M ε η x) x z =
      -ε*(k z*jump (dome R) x z) + η*(k z*jump (dome R) 0 z) := by
    rw [jump_cap]; ring
  unfold linear
  simp_rw [heq]
  rw [integral_add (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,integral_const_mul]

theorem cap_bound (hR : 1 < R) (hx : x ∈ ball (0:X) R)
    (hen : Envelope K W) (hd : ∀ k ∈ K, ∀ x ∈ ball (0:X) R, δ < linear k (dome R) x)
    (he : 0 < ε) (hη : 0 < η) (M : ℝ) :
    plus K (cap R M ε η x) x ≤ -ε*δ + η*plus K (dome R) 0 := by
  refine csSup_le (hen.nonempty.image _) ?_
  rintro _ ⟨k,hk,rfl⟩
  change linear k (cap R M ε η x) x ≤ _
  rw [linear_cap hR hx hen hk]
  exact add_le_add (mul_le_mul_of_nonpos_left (hd k hk x hx).le (neg_nonpos.mpr he.le))
    (mul_le_mul_of_nonneg_left (hen.member_le (dome_data hR)
      (quad_of_smooth (dome_smooth hR (mem_ball_self (zero_lt_one.trans hR)))) hk) hη.le)

theorem max_contradiction (hR : 1 < R) (hx : x ∈ ball (0:X) R)
    (hen : Envelope K W) (hδ : 0 < δ)
    (hd : ∀ k ∈ K, ∀ x ∈ ball (0:X) R, δ < linear k (dome R) x)
    (he : 0 < ε) (hh : ∀ y, w y + ε*dome R y ≤ w x + ε*dome R x)
    (h : ∀ q, Above q w x → 0 ≤ plus K q x) : False := by
  have hi : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht := (hi.mul_const (plus K (dome R) 0)).const_add (-ε*δ)
  rw [zero_mul,add_zero] at ht
  have hp : 0 ≤ -ε*δ := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (h _ (cap_touch hR hx hη hh)).trans (cap_bound hR hx hen hd he hη _)
  exact (mul_neg_of_neg_of_pos (neg_neg_of_pos he) hδ).not_ge hp

#print axioms max_contradiction

end NonLocalLib.Application.F4.Viscosity
