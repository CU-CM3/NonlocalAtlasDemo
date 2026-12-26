module

public import NonLocalLib.Application.E6EulerFlow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Two energy bounds on the nonlinear grid

Testing a resolvent against its own pressure controls the sum of
the squared jump norms by the initial potential. Testing also
against the previous pressure controls the temporal dissipation by
the drop in the squared jump norm. We use the actual bounded tests
allowed by the jump step.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m a h k t : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}

variable {u v : bounded μ} {G P : Energy κ}

theorem test_power (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hp : Power κ m u.val P) :
    ∃ w : X → ℝ, Test κ w P ∧ E6Jump.Trace μ m w ∧
      w =ᵐ[μ] pressure m ∘ (u.val : X → ℝ) := by
  obtain ⟨B,hB,hb⟩ := E6StepMoment.bound u
  obtain ⟨n,hn⟩ := exists_nat_ge (B^m)
  let w := pressure m ∘ (u.val : X → ℝ)
  obtain ⟨Z,hZ⟩ := clip_test hp n
  have he : clip n ∘ w =ᵐ[μ] w := by
    filter_upwards [hb] with x hx
    exact clip_same n ((magnitude hm _).trans_le ((rpow_le_rpow (abs_nonneg _) hx hm.le).trans hn))
  have eq : Z = P := by
    apply Lp.ext
    filter_upwards [hp.rep,hZ.rep,E6TraceGraph.pairwise hκ he] with z hz hz' hv
    rw [hz',hz,inc,inc,hv.1,hv.2]
  have hi : E6Jump.Trace μ m w := by
    have h : (fun x => |w x|^(E6Jump.q m)) = (fun x => |u.val x|^(m+1)) := by
      funext x
      rw [show w x = pressure m (u.val x) by rfl,magnitude hm,← rpow_mul (abs_nonneg _),
        E6Jump.q,mul_add,mul_one,mul_inv_cancel₀ hm.ne']
    unfold E6Jump.Trace
    rw [h]
    exact E6StepIteration.initial_finite (le_add_of_nonneg_left hm.le) u
  refine ⟨clip n ∘ w,eq ▸ hZ,?_,he⟩
  exact Integrable.congr hi (he.symm.fun_comp fun x => |x|^(E6Jump.q m))

theorem step_increment (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hs : E6Jump.Step μ κ m h u.val v.val G) {z : bounded μ} (hp : Power κ m z.val P) :
    Integrable (fun x => (u.val x - v.val x)*pressure m (z.val x)) μ ∧
      (∫ x, (u.val x-v.val x)*pressure m (z.val x) ∂μ) = -h*⟪G,P⟫ := by
  obtain ⟨w,hw,hi,he⟩ := test_power hκ hm hp
  have hu := L1.integrable_coeFn u.val
  have hv := L1.integrable_coeFn v.val
  have ha : (fun x => (u.val x - v.val x)*w x) =ᵐ[μ]
      (fun x => (u.val x - v.val x)*pressure m (z.val x)) := by
    filter_upwards [he] with x hx
    rw [hx,Function.comp_apply]
  refine ⟨(hw.pair (hu.sub hv)).congr ha,?_⟩
  have h₁ := hs.equation w P hw hi
  rw [hw.subtract hu hv,real_inner_smul_left] at h₁
  rw [← integral_congr_ae ha,neg_mul]
  exact h₁

theorem potential_int (hm : 0 < m) (u : bounded μ) :
    Integrable (fun x => potential m (u.val x)) μ :=
  (E6StepIteration.initial_finite (le_add_of_nonneg_left hm.le) u).div_const _

theorem storage_nn (hm : 0 < m) (u : bounded μ) :
    0 ≤ storage μ m u.val := integral_nonneg fun _ => by unfold potential; positivity

theorem discharge (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hs : E6Jump.Step μ κ m h u.val v.val G) :
    h*‖G‖^2 + storage μ m u.val ≤ storage μ m v.val := by
  obtain ⟨hi,he⟩ := step_increment hκ hm hs hs.power
  have h₁ := potential_int hm u
  have h₂ := potential_int hm v
  have hb : (∫ x, potential m (u.val x) - potential m (v.val x) ∂μ) ≤
      ∫ x, (u.val x-v.val x)*pressure m (u.val x) ∂μ :=
    integral_mono (h₁.sub h₂) hi fun _ => ImplicitFlow.support hm _ _
  rw [integral_sub h₁ h₂,he,real_inner_self_eq_norm_sq] at hb
  unfold storage
  linarith only [hb]

def action (m : ℝ) (x y : ℝ) := (x-y)*(pressure m x-pressure m y)

theorem action_nn (hm : 0 < m) (x y : ℝ) : 0 ≤ action m x y :=
  E6Dissipation.product_pos monotone_id (pressure_strict hm).monotone x y

theorem dissipate (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hh : 0 < h)
    (hs : E6Jump.Step μ κ m h u.val v.val G) (hp : Power κ m v.val P) :
    Integrable (fun x => action m (u.val x) (v.val x)) μ ∧
      2 * (∫ x, action m (u.val x) (v.val x) ∂μ) ≤ h*(‖P‖^2-‖G‖^2) := by
  obtain ⟨hi,he⟩ := step_increment hκ hm hs hs.power
  obtain ⟨hj,hf⟩ := step_increment hκ hm hs hp
  have hb := real_inner_le_norm G P
  have h₁ : 2 * ⟪G,P⟫ ≤ ‖P‖^2+‖G‖^2 := by nlinarith only [hb,sq_nonneg (‖P‖-‖G‖)]
  simp only [action,mul_sub]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left h₁ hh.le]

theorem energy_le (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hh : 0 < h)
    (hs : E6Jump.Step μ κ m h u.val v.val G) (hp : Power κ m v.val P) :
    ‖G‖^2 ≤ ‖P‖^2 := by
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hh
  exact (mul_nonneg (by norm_num) (integral_nonneg fun _ => action_nn hm _ _)).trans
    (dissipate hκ hm hh hs hp).2

theorem grid_discharge (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hJ : Stationary μ κ m J) (hh : 0 < h) (f : bounded μ) (n : ℕ) :
    ∃ G, Power κ m ((J h)^[n+1] f).val G ∧
      ((n+1:ℕ):ℝ)*h*‖G‖^2 + storage μ m ((J h)^[n+1] f).val ≤ storage μ m f.val := by
  induction n with
  | zero =>
    obtain ⟨G,hG⟩ := hJ h hh f
    refine ⟨G,hG.power,?_⟩
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one] using discharge hκ hm hG
  | succ n ih =>
    obtain ⟨P,hP,hb⟩ := ih
    obtain ⟨G,hG⟩ := hJ h hh ((J h)^[n+1] f)
    rw [Function.iterate_succ_apply']
    refine ⟨G,hG.power,?_⟩
    have hu := energy_le hκ hm hh hG hP
    have ha := mul_le_mul_of_nonneg_left hu (show 0 ≤ ((n+1:ℕ):ℝ)*h by positivity)
    rw [Nat.cast_succ]
    linarith only [ha,hb,discharge hκ hm hG]

#print axioms grid_discharge

end NonLocalLib.Application.E6Continue
