module

public import NonLocalLib.Application.E6ContinueEnergy
public import NonLocalLib.Application.E6ContinuePower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Signed power trajectories

A weighted triangle inequality on the grid keeps the time factor
sharp. Lower semicontinuity and one shared subsequence then give the
estimate at two endpoints of the actual evolution.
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

variable {u v w : bounded μ} {G P : Energy κ}

def zed (m : ℝ) (U : Lp ℝ 1 μ) (x : X) := pressure (midpoint m) (U x)
def cost (m : ℝ) (U V : Lp ℝ 1 μ) (x : X) := (zed m U x-zed m V x)^2
def distance (μ : Measure X) (m : ℝ) (U V : Lp ℝ 1 μ) := ∫ x, cost m U V x ∂μ

theorem zed_meas (hm : 0 < m) (U : Lp ℝ 1 μ) : Measurable (zed m U) :=
  (pcontinuous (midpoint_pos hm)).measurable.comp (Lp.stronglyMeasurable _).measurable

theorem zed_sq (hm : 0 < m) (u : bounded μ) :
    Integrable (fun x => (zed m u.val x)^2) μ := by
  have he (x : X) : (zed m u.val x)^2 = |u.val x|^(m+1) := by
    rw [← sq_abs,zed,magnitude (midpoint_pos hm),← rpow_mul_natCast (abs_nonneg _),
      Nat.cast_ofNat,show midpoint m * (2:ℝ) = m+1 by unfold midpoint; ring]
  simp_rw [he]
  exact E6StepIteration.initial_finite (le_add_of_nonneg_left hm.le) u

theorem cost_int (hm : 0 < m) (u v : bounded μ) : Integrable (cost m u.val v.val) μ := by
  have hl (w : bounded μ) : MemLp (zed m w.val) 2 μ :=
    (memLp_two_iff_integrable_sq (zed_meas hm _).aestronglyMeasurable).mpr (zed_sq hm _)
  have hd := (hl u).sub (hl v)
  exact (memLp_two_iff_integrable_sq hd.aestronglyMeasurable).mp hd

theorem cost_step (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hh : 0 < h)
    (hs : E6Jump.Step μ κ m h u.val v.val G) (hp : Power κ m v.val P) :
    distance μ m u.val v.val ≤ h*constant m*(‖P‖^2-‖G‖^2) := by
  obtain ⟨hi,hb⟩ := dissipate hκ hm hh hs hp
  have h₀ : 0 ≤ (∫ x, action m (u.val x) (v.val x) ∂μ) := integral_nonneg fun x => action_nn hm (u.val x) (v.val x)
  have h₁ := mul_le_mul_of_nonneg_left (show (∫ x,action m (u.val x) (v.val x) ∂μ) ≤
      h*(‖P‖^2-‖G‖^2) by linarith only [hb,h₀]) (constant_pos m).le
  unfold distance
  rw [mul_comm h,mul_assoc]
  rw [← integral_const_mul] at h₁
  exact (integral_mono (cost_int hm u v) (hi.const_mul (constant m)) fun x =>
    gap hm _ _).trans h₁

theorem triangle_weighted (hm : 0 < m) (u v w : bounded μ) {r : ℝ} (_hr : 0 < r) :
    r * distance μ m u.val w.val ≤
      (r+1) * distance μ m v.val w.val + (r+1)*r * distance μ m u.val v.val := by
  unfold distance
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((cost_int hm v w).const_mul (r+1)) ((cost_int hm u v).const_mul _)]
  apply integral_mono ((cost_int hm u w).const_mul r)
    (((cost_int hm v w).const_mul _).add ((cost_int hm u v).const_mul _))
  intro x
  simp only [Pi.add_apply,cost]
  nlinarith only [sq_nonneg (r*(zed m u.val x-zed m v.val x) -
    (zed m v.val x-zed m w.val x))]

theorem grid_cost (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hJ : Stationary μ κ m J) (hh : 0 < h) (f : bounded μ) (hp : Power κ m f.val P)
    (n : ℕ) :
    ∃ G, Power κ m ((J h)^[n+1] f).val G ∧ ‖G‖^2 ≤ ‖P‖^2 ∧
      distance μ m ((J h)^[n+1] f).val f.val ≤
        ((n+1:ℕ):ℝ)*h*constant m*(‖P‖^2-‖G‖^2) := by
  induction n with
  | zero =>
    obtain ⟨G,hG⟩ := hJ h hh f
    refine ⟨G,hG.power,energy_le hκ hm hh hG hp,?_⟩
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,Function.iterate_one] using
      cost_step hκ hm hh hG hp
  | succ n ih =>
    obtain ⟨F,hF,hfp,hd⟩ := ih
    let v := (J h)^[n+1] f
    let r : ℝ := ((n+1:ℕ):ℝ)
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨G,hG⟩ := hJ h hh v
    rw [Function.iterate_succ_apply',Nat.cast_succ]
    refine ⟨G,hG.power,(energy_le hκ hm hh hG hF).trans hfp,?_⟩
    apply le_of_mul_le_mul_left _ hr
    refine (triangle_weighted hm (J h v) v f hr).trans ?_
    apply (add_le_add (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ r+1))
      (mul_le_mul_of_nonneg_left (cost_step hκ hm hh hG hF) (by positivity : 0 ≤ (r+1)*r))).trans_eq
    unfold r
    ring

theorem evolution_cost (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (f : bounded μ) (hp : Power κ m f.val P) {s : ℝ≥0} (hs : 0 < s) :
    ∃ G, Power κ m (T.run s f).val G ∧ ‖G‖^2 ≤ ‖P‖^2 ∧
      distance μ m (T.run s f).val f.val ≤
        (s:ℝ) * constant m * (‖P‖^2-‖G‖^2) := by
  let u : ℕ → bounded μ := fun n => (J (width s n))^[n+1] f
  let v := T.run s f
  choose F hF hle hd using fun n =>
    grid_cost hκ hm hT.equation (E6EulerGrid.width_pos hs n) f hp n
  have hk (n : ℕ) : ‖F n‖^2 ∈ Icc (0:ℝ) (‖P‖^2) := ⟨sq_nonneg _,hle n⟩
  obtain ⟨B,hB,i,hi,he⟩ := isCompact_Icc.tendsto_subseq (x := fun n => ‖F n‖^2) hk
  have hu : Tendsto (fun n => (u (i n)).val) atTop (𝓝 v.val) :=
    (hT.limit f s hs).comp hi.tendsto_atTop
  obtain ⟨G,hG,hb⟩ := power_limit hκ hm hu (P := F ∘ i)
    (fun n => hF (i n)) (fun _ => le_rfl) he
  refine ⟨G,hG,hb.trans hB.2,?_⟩
  obtain ⟨j,hj,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hC : ∀ᵐ x ∂μ, Tendsto (fun n => cost m (u (i (j n))).val f.val x)
      atTop (𝓝 (cost m v.val f.val x)) := by
    filter_upwards [hlim] with x hx
    exact ((((pcontinuous (midpoint_pos hm)).tendsto _).comp hx).sub_const _).pow _
  have hK (n : ℕ) : distance μ m (u (i (j n))).val f.val ≤
      (s:ℝ)*constant m*(‖P‖^2-‖F (i (j n))‖^2) := by
    have h := hd (i (j n))
    rw [E6EulerGrid.exact_time] at h
    exact h
  have hD : Tendsto (fun n => (s:ℝ)*constant m*(‖P‖^2-‖F (i (j n))‖^2))
      atTop (𝓝 ((s:ℝ)*constant m*(‖P‖^2-B))) :=
    ((he.comp hj.tendsto_atTop).const_sub _).const_mul _
  have hM : Measurable (cost m v.val f.val) :=
    ((zed_meas hm _).sub (zed_meas hm _)).pow_const (2:ℕ)
  have hl := bounded_ae (fun n => cost_int hm (u (i (j n))) f)
    (fun _ _ => sq_nonneg _) hK hD hM hC
  exact hl.2.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hb _)
    (mul_nonneg s.coe_nonneg (constant_pos m).le))

#print axioms evolution_cost

end NonLocalLib.Application.E6Continue
