module

public import NonLocalLib.Application.F4ContinueDoubled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the two patched viscosity tests

The quadratic penalty cancels under simultaneous translations outside
the patched balls. Inside them its second difference is computed exactly
and absorbed later by the small-jump moment.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Viscosity
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {u v q W k f g : Space n → ℝ} {K : Set (Space n → ℝ)}
  {a b x : Space n} {Ω S : Set (Space n)} {I : Operator n} {r M : ℝ}
local notation "X" => Space n

def topTest (u q : X → ℝ) (M : ℝ) (a b z : X) :=
  u a + q z - q a + M*(‖z-b‖^2 - ‖a-b‖^2) + ‖z-a‖^2

def botTest (v : X → ℝ) (M : ℝ) (a b z : X) :=
  v b - M*(‖a-z‖^2 - ‖a-b‖^2) - ‖z-b‖^2

def matched (u v q : X → ℝ) (M r : ℝ) (a b : X) :=
  difference (patch u (topTest u q M a b) a r) a -
  difference (patch v (botTest v M a b) b r) b

theorem top_equal (u q : X → ℝ) (M : ℝ) (a b : X) : topTest u q M a b a = u a := by
  simp [topTest]

theorem bot_equal (v : X → ℝ) (M : ℝ) (a b : X) : botTest v M a b b = v b := by
  simp [botTest]

theorem MaxPair.top (h : MaxPair u v q S M a b) (hb : b ∈ S) {z : X}
    (hz : z ∈ S) (hne : z ≠ a) : u z < topTest u q M a b z := by
  have hh := h z hz b hb
  unfold topTest
  linarith only [hh,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

theorem MaxPair.bot (h : MaxPair u v q S M a b) (ha : a ∈ S) {z : X}
    (hz : z ∈ S) (hne : z ≠ b) : botTest v M a b z < v z := by
  have hh := h a ha z hz
  unfold botTest
  linarith only [hh,sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]

theorem top_smooth (h : ContDiffOn ℝ 2 q S) (u : X → ℝ) (M : ℝ) (a b : X) :
    ContDiffOn ℝ 2 (topTest u q M a b) S := by
  have hd (c : X) : ContDiffOn ℝ 2 (fun z => ‖z-c‖^2) S :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).contDiffOn
  exact (((contDiffOn_const.add h).sub contDiffOn_const).add
    (contDiffOn_const.mul ((hd b).sub contDiffOn_const))).add (hd a)

theorem bot_smooth (v : X → ℝ) (M : ℝ) (a b : X) : ContDiff ℝ 2 (botTest v M a b) := by
  have hd : ContDiff ℝ 2 (fun z => ‖a-z‖^2) := (contDiff_const.sub contDiff_id).norm_sq ℝ
  exact (contDiff_const.sub (contDiff_const.mul (hd.sub contDiff_const))).sub
    ((contDiff_id.sub contDiff_const).norm_sq ℝ)

theorem tested_pair (hu : Datum u) (hv : Datum v) (hi : Elliptic I K)
    (hU : UpperTests I u f Ω) (hV : LowerTests I v g Ω)
    (h : MaxPair u v q S M a b) (hs : S ⊆ Ω) (hq : ContDiffOn ℝ 2 q S)
    (hr : 0 < r) (ha : closedBall a r ⊆ S) (hb : closedBall b r ⊆ S) :
    f a - g b ≤ plus K (matched u v q M r a b) 0 ∧
    Datum (matched u v q M r a b) ∧ QuadAt (matched u v q M r a b) 0 := by
  have haa := ha (mem_closedBall_self hr.le)
  have hbb := hb (mem_closedBall_self hr.le)
  have hp := (top_smooth hq u M a b).mono ha
  have hd : ContDiffOn ℝ 2 (botTest v M a b) (closedBall b r) := (bot_smooth _ _ _ _).contDiffOn
  have h₁ := hU a (hs haa) r hr (ha.trans hs) _ hp (top_equal _ _ _ _ _)
    (fun _ hz => h.top hbb (ha (mem_closedBall.mpr hz.le)))
  have h₂ := hV b (hs hbb) r hr (hb.trans hs) _ hd (bot_equal _ _ _ _)
    (fun _ hz => h.bot haa (hb (mem_closedBall.mpr hz.le)))
  have hx := patch_data hu hp
  have hy := patch_data hv hd
  have hx' := patch_smooth hp hr u
  have hy' := patch_smooth hd hr v
  exact ⟨(sub_le_sub h₁ h₂).trans (elliptic_test hi hx hy hx' hy'),(hx.shift a).sub (hy.shift b),
    quad_of_smooth ((shifted_smooth hx').sub (shifted_smooth hy'))⟩

theorem matched_center (u v q : X → ℝ) (M : ℝ) (hr : 0 < r) (a b : X) :
    matched u v q M r a b 0 = u a - v b := by
  simp [matched,difference,patch,hr,top_equal,bot_equal]

theorem matched_out (u v q : X → ℝ) (M : ℝ) (a b : X) {z : X} (hz : r ≤ ‖z‖) :
    matched u v q M r a b z = u (a+z) - v (b+z) := by
  simp [matched,difference,patch,dist_eq_norm,hz.not_gt]

theorem matched_in (u v q : X → ℝ) (M : ℝ) (a b : X) {z : X} (hz : ‖z‖ < r) :
    matched u v q M r a b z = topTest u q M a b (a+z) - botTest v M a b (b+z) := by
  simp [matched,difference,patch,dist_eq_norm,hz]

theorem matched_small (u v q : X → ℝ) (M : ℝ) (a b : X) {z : X} (hz : ‖z‖ < r) :
    jump (matched u v q M r a b) 0 z = jump q a z + 4*(M+1)*‖z‖^2 := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hz
  rw [jump,zero_add,zero_add,matched_center _ _ _ _ hr,matched_in _ _ _ _ _ _ hz,
    matched_in _ _ _ _ _ _ (by simpa : ‖-z‖ < r)]
  simp only [topTest,botTest,jump,add_sub_cancel_left,norm_neg,
    show a+z-b = (a-b)+z by abel,show a+ -z-b = (a-b)-z by abel,
    show a-(b+z) = (a-b)-z by abel,show a-(b+ -z) = (a-b)+z by abel,
    norm_sub_sq_real,norm_add_sq_real]
  ring

theorem MaxPair.matched_together (h : MaxPair u v q S M a b)
    {z : X} (ha : a+z ∈ S) (hb : b+z ∈ S) (hz : r ≤ ‖z‖) :
    matched u v q M r a b z - (u a-v b) ≤ q (a+z)-q a := by
  have ht := h _ ha _ hb
  rw [add_sub_add_right_eq_sub] at ht
  rw [matched_out _ _ _ _ _ _ hz]
  linarith

#print axioms tested_pair

end NonLocalLib.Application.F4.Viscosity
