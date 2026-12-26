module

public import NonLocalLib.Application.E6EulerFull
public import NonLocalLib.Application.E6Derivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# E6 · Homogeneity and the positive-time increment estimate

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Proposition 8.1 and Theorem 8.1 on PDF pp. 22–23. The rescaling
argument allows signed solutions and nonuniform datum truncations.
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
theorem amplitude (m : ℝ) (ha : 0 ≤ a) (x : ℝ) :
    pressure m (a*x) = a^m * pressure m x := by
  rw [pressure,pressure,mul_sub,← mul_rpow ha (le_max_right _ _),
    ← mul_rpow ha (le_max_right _ _), mul_max_of_nonneg _ _ ha, mul_max_of_nonneg _ _ ha,
    mul_zero,mul_neg]

theorem resize {u f g : X → ℝ} {G : Energy κ} (hm : 0 < m) (ha : 0 ≤ a)
    (hs : E6Jump.Step μ κ m h u f G) (he : k*a^m = a*h)
    (hg : ∀ᵐ x ∂μ, g x = a*f x) :
    E6Jump.Step μ κ m k (fun x => a*u x) g (a^m • G) := by
  have hx : pressure m ∘ (fun x => a*u x) = fun x => a^m * (pressure m ∘ u) x :=
    funext fun x => amplitude m ha _
  refine ⟨hs.finite.const_mul _,⟨?_,?_⟩,?_,?_⟩
  · rw [hx]
    exact measurable_const.mul hs.power.meas
  · rw [hx]
    filter_upwards [hs.power.rep,Lp.coeFn_smul (a^m) G] with z hz hs'
    rw [hs',Pi.smul_apply,smul_eq_mul,hz,inc,inc,mul_sub]
  · rw [hx]
    apply hs.trace.dominated hm (measurable_const.mul hs.power.meas) (rpow_nonneg ha m)
    intro x
    rw [Pi.mul_apply,abs_mul,abs_of_nonneg (rpow_nonneg ha _)]
  intro w W hw hi
  have eq : E5Tests.dual μ g w = a * E5Tests.dual μ f w := by
    rw [E5Tests.dual,E5Tests.dual,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hg] with x hx'
    rw [hx',mul_assoc]
  have eq' : E5Tests.dual μ (fun x => a*u x) w = a*E5Tests.dual μ u w := by
    rw [E5Tests.dual,E5Tests.dual,← integral_const_mul]
    simp_rw [mul_assoc]
  rw [eq,eq',← mul_sub,hs.equation w W hw hi,smul_smul,he,mul_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_left,mul_neg]

theorem dilate_grid (hJ : Stationary μ κ m J) (hm : 0 < m)
    (hh : 0 < h) (hk : 0 < k) (ha : 0 ≤ a)
    (he : k*a^m = a*h) (f g : bounded μ) (hg : g.val = a • f.val) (n : ℕ) :
    ((J k)^[n] g).val = a • ((J h)^[n] f).val := by
  induction n with
  | zero => exact hg
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let u := (J h)^[n] f
    let v := (J k)^[n] g
    have hv : ∀ᵐ x ∂μ, v.val x = a * u.val x := by
      rw [show v.val = a • u.val from ih]
      exact Lp.coeFn_smul a u.val
    obtain ⟨G,hG⟩ := hJ h hh u
    obtain ⟨F,hF⟩ := hJ k hk v
    apply Lp.ext
    exact (E6Elliptic.unique hm hk (L1.integrable_coeFn _) hF
      (resize hm ha hG he hv)).trans (Lp.coeFn_smul a (J h u).val).symm

theorem dilate (hT : BoundedFlow κ m J T) (hm : 0 < m)
    {s r : ℝ≥0} (hs : 0 < s) (hr : 0 < r) (ha : 0 ≤ a)
    (he : (r:ℝ)*a^m = a*(s:ℝ)) (f : Lp ℝ 1 μ) :
    T.evolve r (a • f) = a • T.evolve s f := by
  have hw (n : ℕ) : width r n * a^m = a * width s n := by
    rw [width,width,div_mul_eq_mul_div,he,mul_div_assoc]
  have hbd (v : bounded μ) : T.evolve r (a • v.val) = a • T.evolve s v.val := by
    let g : bounded μ := ⟨a • v.val,MemLp.ae_eq (Lp.coeFn_smul a v.val).symm
      (MemLp.const_smul (show MemLp v.val ∞ μ from v.property) a)⟩
    change T.evolve r g.val = _
    rw [T.agree,T.agree]
    apply tendsto_nhds_unique (hT.limit g r hr)
    apply ((hT.limit v s hs).const_smul a).congr'
    exact Eventually.of_forall fun n => (dilate_grid hT.equation hm
      (E6EulerGrid.width_pos hs n) (E6EulerGrid.width_pos hr n) ha (hw n) v g rfl (n+1)).symm
  have eq : (fun u => T.evolve r (a • u)) = fun u => a • T.evolve s u := by
    apply T.denseRange.equalizer
    · exact (T.lipschitz r).continuous.comp (continuous_id.const_smul a)
    · exact (T.lipschitz s).continuous.const_smul a
    funext v
    exact hbd v
  exact congrFun eq f

theorem law (hT : BoundedFlow κ m J T) (hm : 0 < m) (hn : m ≠ 1) (f : Lp ℝ 1 μ) :
    TimeScaling.Law (fun t => T.evolve t.toNNReal) f m := by
  constructor
  · intro s hs
    have hs' := Real.toNNReal_pos.mpr hs
    simpa only [zero_smul] using dilate hT hm hs' hs' (a := 0) le_rfl
      (by rw [zero_rpow hm.ne',mul_zero,zero_mul]) f
  · intro s _ u v
    simpa only [dist_eq_norm] using T.nonexpansive s.toNNReal u v
  intro t ht h hh
  have hp : 0 < 1 + h/t := by
    rw [show 1+h/t = (t+h)/t by field_simp]
    exact div_pos hh ht
  let b := TimeScaling.factor m t h
  have hb : 0 < b := rpow_pos_of_pos hp _
  have hd : b^(1-m) = 1+h/t :=
    rpow_inv_rpow hp.le (sub_ne_zero.mpr (Ne.symm hn))
  apply dilate hT hm (Real.toNNReal_pos.mpr ht) (Real.toNNReal_pos.mpr hh) hb.le
  rw [Real.coe_toNNReal _ hh.le,Real.coe_toNNReal _ ht.le]
  have eq : t+h = (1+h/t)*t := by field_simp
  rw [eq,← hd]
  change b^(1-m)*t*b^m = b*t
  rw [mul_right_comm,← rpow_add hb,sub_add_cancel,rpow_one]

def speed (m τ M : ℝ) := 2*M / (|m-1| * τ)

theorem travel {S : ℝ → Lp ℝ 1 μ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (H : TimeScaling.Law S f m) (hn : m ≠ 1) {τ s r : ℝ}
    (hc : Continuous (fun x => S x f)) (hτ : 0 < τ) (hs : τ ≤ s) (hr : s ≤ r) :
    ‖S r f - S s f‖ ≤ speed m τ ‖f‖ * (r-s) := by
  let F := fun x => ‖S x f - S s f‖
  let L := speed m τ ‖f‖
  let B := fun x => L*(x-s)
  have hF : Continuous F := (hc.sub continuous_const).norm
  have hB : Continuous B := continuous_const.mul (continuous_id.sub continuous_const)
  have hd (x : ℝ) (_ : x ∈ Ico s r) : HasDerivWithinAt B L (Ici x) x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const s).const_mul L).hasDerivWithinAt
  have hi : F s ≤ B s := by simp [F,B]
  apply image_le_of_liminf_slope_right_le_deriv_boundary (B' := fun _ => L)
    hF.continuousOn hi hB.continuousOn hd _ (show r ∈ Icc s r from ⟨hr,le_rfl⟩)
  intro x hx q hq
  have hx₀ := hs.trans hx.1
  have hx' := hτ.trans_le hx₀
  have hv : speed m x ‖f‖ ≤ L := by
    have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hp hτ)
      (mul_le_mul_of_nonneg_left hx₀ hp.le)
  have ht : Tendsto (fun y : ℝ => y-x) (𝓝[>] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hx'' : Tendsto (fun y : ℝ => y-x) (𝓝 x) (𝓝 (x-x)) :=
        tendsto_id.sub_const x
      rw [sub_self] at hx''
      exact hx''.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (sub_pos.mpr (show x < y from hy)).ne'
  have hlim := (TimeScaling.limit hn hx' ‖f‖).comp ht
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin,hlim.eventually (gt_mem_nhds (hv.trans_lt hq))] with y hy hb
  have hy' : x < y := hy
  have he := H.increment hx' (h := y-x) (by rw [add_sub_cancel]; exact hx'.trans hy')
  rw [add_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr hy'))] at he
  rw [slope_def_field,div_eq_inv_mul]
  apply lt_of_le_of_lt _ hb
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_pos.mpr hy').le)
  simpa only [F,sub_sub_sub_cancel_right] using norm_sub_norm_le (S y f - S s f) (S x f - S s f)

-- claim: E6-t8-1@1
/-- The positive-time L¹ increment estimate behind (8.2), for the signed
fractional Euler flow with arbitrary L¹ initial data and nonlinear exponent.
The proof constructs this flow with the jump resolvent, recovers the scaling
law by uniqueness of each scaled step, and uses the right upper slope.
This estimate by itself does not identify an arbitrary weak solution or
exclude a singular part of its distributional time derivative. -/
theorem nonlinear_increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (ν : Measure E) [ν.IsAddHaarMeasure] {σ c : ℝ}
    (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m) (hn : m ≠ 1) :
    ∃ R : Resolver ν, ∃ V, BoundedFlow (jumps ν σ c) m R V ∧
      ∀ f : Lp ℝ 1 ν, Mild R f (fun t => V.evolve t f) ∧
        ∀ τ s r : ℝ, 0 < τ → τ ≤ s → s ≤ r →
          ‖V.evolve r.toNNReal f - V.evolve s.toNNReal f‖ ≤
            2*‖f‖ / (|m-1| * τ) * (r-s) := by
  obtain ⟨R,V,hV⟩ := E6EulerFlow.fractional ν hσ hc hm
  refine ⟨R,V,hV,fun f => ⟨hV.mild hm f,?_⟩⟩
  intro τ s r hτ hs hr
  exact travel (law hV hm hn f) hn ((V.time hV.time f).comp continuous_real_toNNReal) hτ hs hr

#print axioms nonlinear_increment

end NonLocalLib.Application.E6Continue
