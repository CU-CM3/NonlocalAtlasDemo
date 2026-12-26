module

public import NonLocalLib.Application.E6ContinueClose
public import NonLocalLib.Application.E6EulerSlope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Scalar short-time increments for finite-energy data

Only the observation along a fixed energy test is used, and the
neighborhood where it varies little is restricted to an energy sublevel.
Each intermediate Euler state stays on this sublevel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6EulerGrid E6EulerConvergence E6TimePairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m ε D h : ℝ} {J : Resolver μ} {T : Flow (bounded μ)}
    {f : bounded μ} {G W : Energy κ} {w : X → ℝ}

theorem iterate_bound (hκ : κ ≪ μ.prod μ) (hm : 0 < m)
    (hJ : Stationary μ κ m J) (hh : 0 < h) (hf : Power κ m f.val G) (j : ℕ) :
    ∃ P, Power κ m ((J h)^[j] f).val P ∧ ‖P‖^2 ≤ ‖G‖^2 := by
  induction j with
  | zero => exact ⟨G,hf,le_rfl⟩
  | succ j ih =>
    obtain ⟨P,hP,hb⟩ := ih
    obtain ⟨Q,hQ⟩ := hJ h hh ((J h)^[j] f)
    rw [Function.iterate_succ_apply']
    exact ⟨Q,hQ.power,(energy_le hκ hm hh hQ hP).trans hb⟩

open Classical in
def selector (κ : Measure (X × X)) (m : ℝ) (u : Lp ℝ 1 μ) : Energy κ :=
  if h : ∃ P, Power κ m u P then h.choose else 0

theorem selector_eq {u : Lp ℝ 1 μ} (h : Power κ m u G) :
    selector κ m u = G := by
  have he : ∃ P, Power κ m u P := ⟨G,h⟩
  rw [selector,dite_eq_left he]
  exact unique_jump he.choose_spec h

theorem lin_cts (hw : Test κ w W) : Continuous (lin μ w) := by
  obtain ⟨M,hM⟩ := hw.bound
  have hb : Bounded w M := ⟨hw.meas,by simpa only [Real.norm_eq_abs] using hM⟩
  rw [continuous_iff_continuousAt]
  intro u
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have he : Tendsto (fun v => dist v u) (𝓝 u) (𝓝 0) := by
    simpa only [id_eq,dist_self] using
      ((continuous_id.dist continuous_const).tendsto u :
        Tendsto (fun v => dist v u) (𝓝 u) (𝓝 (dist u u)))
  have hh := he.mul_const M
  rw [zero_mul] at hh
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun y => by rw [Real.dist_eq]; exact hb.estimate _ _) hh

theorem energy_short (hκ : κ ≪ μ.prod μ) (hm : 0 < m) (hT : BoundedFlow κ m J T)
    (hd : Approx J) (hf : Power κ m f.val G) (hw : Test κ w W)
    (htw : E6Jump.Trace μ m w) (D : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ g : bounded μ, dist g.val f.val < δ →
      ∀ P, Power κ m g.val P → ‖P‖^2 ≤ D → ∀ t > (0:ℝ≥0), (t:ℝ) < δ →
      |lin μ w (T.run t g).val - lin μ w g.val - (t:ℝ)*(-⟪G,W⟫)| ≤ (t:ℝ)*ε := by
  let F := lin μ w
  let H := fun u : Lp ℝ 1 μ => -⟪selector κ m u,W⟫
  have hF : Continuous F := lin_cts hw
  have he : E6EulerSlope.Balance J F H := by
    intro h hh u
    obtain ⟨P,hP⟩ := hT.equation h hh u
    unfold F H
    rw [selector_eq hP.power]
    simpa only [E5Tests.dual,lin,real_inner_smul_left,mul_neg] using hP.equation w W hw htw
  obtain ⟨η,hη,h₀⟩ := weak_close hκ hm hf W D hε
  obtain ⟨r,hr,hf⟩ := hd f (η/4) (by positivity)
  let C := dist (J r f).val f.val/r
  have hC : 0 ≤ C := div_nonneg dist_nonneg hr.le
  let δ := min (η/4) (η/4/(1+C))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro g hg P hp hb₀ t ht ht'
  have h₁ : (t:ℝ)*C < η/4 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) t.coe_nonneg).trans_lt
      ((lt_div_iff₀ (by positivity : 0 < 1+C)).mp (ht'.trans_le (min_le_right _ _)))
  have hn : dist g.val f.val < η/4 := hg.trans_le (min_le_left _ _)
  have hJ := hT.equation
  have hb (n j : ℕ) (hj : j ≤ n+1) :
      |H ((J (width t n))^[j] g).val - (-⟪G,W⟫)| ≤ ε := by
    obtain ⟨Q,hQ,hq⟩ := iterate_bound hκ hm hJ (width_pos ht n) hp j
    unfold H
    rw [selector_eq hQ,neg_sub_neg,abs_sub_comm]
    apply le_of_lt
    apply h₀ _ Q hQ (hq.trans hb₀)
    have hw := width_pos ht n
    have ha : (j:ℝ)*width t n * C < η/4 :=
      (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hw.le).trans_eq (exact_time _ _))
        hC).trans_lt h₁
    apply (dist_triangle _ ((J (width t n))^[j] (J r f)).val _).trans_lt
    apply (add_le_add (close hm hJ hw g (J r f) j) (dist_triangle _ (J r f).val _)).trans_lt
    have h₂ := (E6EulerComparison.along hm hJ hw hr f j).trans_lt ha
    linarith only [h₂,hf,hn,dist_triangle g.val f.val (J r f).val,dist_comm f.val (J r f).val]
  have hl := (((hF.continuousAt.tendsto.comp (hT.limit g t ht)).sub_const
    (F g.val)).sub_const ((t:ℝ)*(-⟪G,W⟫))).abs
  apply le_of_tendsto hl
  exact Eventually.of_forall fun n => by
    have hi := E6EulerSlope.telescope he (width_pos ht n) g (n+1) (hb n)
    rw [exact_time] at hi
    exact hi

#print axioms energy_short

end NonLocalLib.Application.E6Continue
