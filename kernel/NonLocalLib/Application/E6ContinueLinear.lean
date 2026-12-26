module

public import NonLocalLib.Application.E6ContinueSolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Linearity of the evolution at m = 1

First subtract two stationary equations. Resolvent uniqueness gives
linearity at every grid point. Convergence and L¹ contraction pass the
identity to all data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {J : Resolver μ} {T : Flow (bounded μ)} {s t h : ℝ}

theorem pairing_sub {w : X → ℝ} {W : Energy κ} (hw : Test κ w W)
    (u v : Lp ℝ 1 μ) {f : X → ℝ} (hf : ∀ᵐ x ∂μ, f x = u x-v x) :
    E5Tests.dual μ f w = E5Tests.dual μ u w - E5Tests.dual μ v w := by
  obtain ⟨M,hM⟩ := hw.bound
  have hb : E6TimePairing.Bounded w M := ⟨hw.meas,by simpa only [Real.norm_eq_abs] using hM⟩
  rw [E5Tests.dual,E5Tests.dual,E5Tests.dual,← integral_sub (hb.finite u) (hb.finite v)]
  apply integral_congr_ae
  filter_upwards [hf] with x hx
  rw [hx,sub_mul]

theorem subtract {u v f g k : Lp ℝ 1 μ} {G H : Energy κ}
    (hu : E6Jump.Step μ κ 1 h u f G) (hv : E6Jump.Step μ κ 1 h v g H) (hk : k = f-g) :
    E6Jump.Step μ κ 1 h (fun x => u x-v x) k (G-H) := by
  have he (u : X → ℝ) : pressure 1 ∘ u = u := funext fun _ => E6Mild.identity _
  have hp := hu.power.sub hv.power
  have hi := hu.trace.subtract hv.trace zero_lt_one hu.power.meas hv.power.meas
  refine ⟨hu.finite.sub hv.finite,?_,?_,?_⟩
  · change Lift κ (fun x => pressure 1 (u x) - pressure 1 (v x)) (G-H) at hp
    simpa only [Power,he,E6Mild.identity] using hp
  · simpa only [he] using hi
  intro w W hw hwt
  rw [pairing_sub hw u v (Eventually.of_forall fun _ => rfl),
    pairing_sub (f := k) hw f g (by rw [hk]; exact Lp.coeFn_sub f g),smul_sub,inner_sub_left]
  linarith only [hu.equation w W hw hwt,hv.equation w W hw hwt]

theorem mesh (hJ : Stationary μ κ 1 J) (hh : 0 < h)
    (u v f : bounded μ) (hf : f.val = u.val-v.val) (n : ℕ) :
    ((J h)^[n] f).val = ((J h)^[n] u).val - ((J h)^[n] v).val := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    obtain ⟨G,hG⟩ := hJ h hh ((J h)^[n] u)
    obtain ⟨H,hH⟩ := hJ h hh ((J h)^[n] v)
    obtain ⟨P,hP⟩ := hJ h hh ((J h)^[n] f)
    apply Lp.ext
    exact (E6Elliptic.unique zero_lt_one hh (L1.integrable_coeFn _) hP
      (subtract hG hH ih)).trans (Lp.coeFn_sub _ _).symm

def S (T : Flow (bounded μ)) (t : ℝ) (f : Lp ℝ 1 μ) := T.evolve t.toNNReal f

theorem compose (T : Flow (bounded μ)) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Lp ℝ 1 μ) :
    S T s (S T t f) = S T (s+t) f := by
  unfold S
  rw [← T.add,Real.toNNReal_add hs ht]

theorem sub (hT : BoundedFlow κ 1 J T) (ht : 0 < t) (u v : Lp ℝ 1 μ) :
    S T t (u-v) = S T t u - S T t v := by
  have ht' := Real.toNNReal_pos.mpr ht
  have hb (a b : bounded μ) : S T t (a.val-b.val) = S T t a.val - S T t b.val := by
    let c : bounded μ := ⟨a.val-b.val,MemLp.ae_eq (Lp.coeFn_sub _ _).symm
      ((show MemLp a.val ∞ μ from a.property).sub (show MemLp b.val ∞ μ from b.property))⟩
    change T.evolve t.toNNReal c.val = T.evolve t.toNNReal a.val - T.evolve t.toNNReal b.val
    rw [T.agree,T.agree,T.agree]
    apply tendsto_nhds_unique (hT.limit c _ ht')
    apply ((hT.limit a _ ht').sub (hT.limit b _ ht')).congr'
    exact Eventually.of_forall fun n => (mesh hT.equation
      (E6EulerGrid.width_pos ht' n) a b c rfl (n+1)).symm
  obtain ⟨a,ha,_⟩ := truncate u
  obtain ⟨b,hb',_⟩ := truncate v
  have hc : Continuous (S T t) := (T.lipschitz _).continuous
  apply tendsto_nhds_unique ((hc.tendsto _).comp (ha.sub hb'))
  apply (((hc.tendsto _).comp ha).sub ((hc.tendsto _).comp hb')).congr'
  exact Eventually.of_forall fun n => (hb (a n) (b n)).symm

theorem zero (hT : BoundedFlow κ 1 J T) (ht : 0 < t) : S T t 0 = 0 := by
  simpa only [sub_self] using sub hT ht 0 0

theorem norm_le (hT : BoundedFlow κ 1 J T) (ht : 0 < t) (u : Lp ℝ 1 μ) :
    ‖S T t u‖ ≤ ‖u‖ := by
  have hh : dist (S T t u) (S T t 0) ≤ dist u 0 :=
    (T.lipschitz _).dist_le_mul u 0 |>.trans_eq (by simp)
  simpa only [zero hT ht,dist_zero_right] using hh

#print axioms sub
#print axioms norm_le

end Linear

end NonLocalLib.Application.E6Continue
