module

public import NonLocalLib.Application.E5TraceResolvent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E6 · Comparing two unrelated grids of implicit solutions

A change in the time step can be absorbed into the source of the
stationary equation. Order contraction applied to two such changes
gives the convex recurrence for the distance on a rectangular grid.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerComparison
open MeasureTheory Filter Real Topology E6Mild E5Tests NonLocalLib.Kernel
open ContractiveExtension
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h k r : ℝ} {J : Resolver μ}
    {f u v g : X → ℝ} {G H : Energy κ}

def mix (a : ℝ) (u f : X → ℝ) (x : X) := (1-a)*u x+a*f x

theorem mixed (a : ℝ) (hu : Integrable u μ) (hf : Integrable f μ) :
    Integrable (mix a u f) μ := (hu.const_mul _).add (hf.const_mul _)

theorem change_step (hs : E6Jump.Step μ κ m h u f G)
    (hf : Integrable f μ) (a : ℝ) :
    E6Jump.Step μ κ m (a*h) u (mix a u f) G := by
  refine ⟨hs.finite,hs.power,hs.trace,?_⟩
  intro w W hw ht
  have he := hs.equation _ _ hw ht
  rw [real_inner_smul_left] at he ⊢
  have hd : E5Tests.dual μ (mix a u f) w =
      (1-a)*E5Tests.dual μ u w + a*E5Tests.dual μ f w := by
    rw [E5Tests.dual,E5Tests.dual,E5Tests.dual,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hw.pair hs.finite).const_mul _) ((hw.pair hf).const_mul _)]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by unfold mix; ring
  rw [hd]
  linarith only [congrArg (fun z : ℝ => a*z) he]

theorem distance (hm : 0 < m) (hh : 0 < h)
    (hs : E6Jump.Step μ κ m h u f G) (ht : E6Jump.Step μ κ m h v g H)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    OrderGap.distance μ u v ≤ OrderGap.distance μ f g := by
  rw [OrderGap.sum hs.finite ht.finite,OrderGap.sum hf hg]
  exact add_le_add (hs.gap ht hm hh hf hg) (ht.gap hs hm hh hg hf)

theorem dist_eq (f g : Lp ℝ 1 μ) : dist f g = OrderGap.distance μ f g := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm,OrderGap.distance]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with x hx
  rw [hx,Pi.sub_apply,Real.norm_eq_abs]

theorem rectangle (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hh : 0 < h) (hk : 0 < k) (u v : bounded μ) :
    dist (J h u).val (J k v).val ≤
      h/(h+k)*dist (J h u).val v.val + k/(h+k)*dist u.val (J k v).val := by
  obtain ⟨G,hG⟩ := hJ h hh u
  obtain ⟨H,hH⟩ := hJ k hk v
  let a := h/(h+k)
  let b := k/(h+k)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : a+b = 1 := by unfold a b; rw [← add_div,div_self (by positivity)]
  have he : a*k = b*h := by unfold a b; ring
  have hu := L1.integrable_coeFn u.val
  have hv := L1.integrable_coeFn v.val
  have h₁ := change_step hG hu b
  have h₂ := change_step hH hv a
  rw [he] at h₂
  rw [dist_eq,dist_eq,dist_eq]
  apply (distance hm (mul_pos hb hh) h₁ h₂ (mixed b hG.finite hu) (mixed a hH.finite hv)).trans
  have hA : Integrable (fun x => a*|(J h u).val x-v.val x|) μ :=
    (hG.finite.sub hv).abs.const_mul a
  have hB : Integrable (fun x => b*|u.val x-(J k v).val x|) μ :=
    (hu.sub hH.finite).abs.const_mul b
  change OrderGap.distance μ _ _ ≤ a * OrderGap.distance μ (J h u).val v.val +
    b * OrderGap.distance μ u.val (J k v).val
  rw [OrderGap.distance,OrderGap.distance,OrderGap.distance,← integral_const_mul,
    ← integral_const_mul,← integral_add hA hB]
  apply integral_mono (((mixed b hG.finite hu).sub (mixed a hH.finite hv)).abs)
    (((hG.finite.sub hv).abs.const_mul a).add ((hu.sub hH.finite).abs.const_mul b))
  intro x
  simp only [Pi.sub_apply,Pi.add_apply,mix]
  rw [show 1-b=a by linarith only [hab],show 1-a=b by linarith only [hab]]
  change |a*(J h u).val x+b*u.val x-(b*(J k v).val x+a*v.val x)| ≤
    a*|(J h u).val x-v.val x| + b*|u.val x-(J k v).val x|
  rw [show a*(J h u).val x+b*u.val x-(b*(J k v).val x+a*v.val x) =
    a*((J h u).val x-v.val x)+b*(u.val x-(J k v).val x) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb])

theorem first (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hh : 0 < h) (hr : 0 < r) (f : bounded μ) :
    dist (J h (J r f)).val (J r f).val ≤ h * (dist (J r f).val f.val / r) := by
  obtain ⟨G,hG⟩ := hJ r hr f
  obtain ⟨H,hH⟩ := hJ h hh (J r f)
  have hf := L1.integrable_coeFn f.val
  have h₁ := change_step hG hf (h/r)
  rw [div_mul_cancel₀ _ hr.ne'] at h₁
  rw [dist_eq,dist_eq]
  apply (distance hm hh hH h₁ hG.finite (mixed _ hG.finite hf)).trans
  rw [show h*(OrderGap.distance μ (J r f).val f.val/r) =
    h/r * OrderGap.distance μ (J r f).val f.val by ring,
    OrderGap.distance,OrderGap.distance,← integral_const_mul]
  apply le_of_eq
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    simp only [mix]
    rw [show (J r f).val x-((1-h/r)*(J r f).val x+h/r*f.val x) =
      h/r*((J r f).val x-f.val x) by ring,abs_mul,abs_of_pos (div_pos hh hr)]

theorem along (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hh : 0 < h) (hr : 0 < r) (f : bounded μ) (i : ℕ) :
    dist ((J h)^[i] (J r f)).val (J r f).val ≤ (i:ℝ)*h*(dist (J r f).val f.val/r) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    apply (dist_triangle _ (J h (J r f)).val _).trans
    have hl := (hJ.lip hm hh).dist_le_mul ((J h)^[i] (J r f)) (J r f)
    rw [NNReal.coe_one,one_mul,Subtype.dist_eq] at hl
    exact (add_le_add (hl.trans ih) (first hm hJ hh hr f)).trans_eq (by ring)

#print axioms rectangle
#print axioms along

end NonLocalLib.Application.E6EulerComparison
