module

public import NonLocalLib.Application.C13
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function Metric Filter Topology Module NonLocalLib.Kernel
open NonLocalLib.Kernel.Fractional NonLocalLib.Kernel.Translation
open scoped RealInnerProductSpace NNReal ENNReal Classical
namespace NonLocalLib.Application.C13
variable {n : ℕ} {s r : ℝ} {u : Space n → ℝ} {φ : Space n → Space n}
local notation "E" => Space n

/-- The signed normalization of Definition 2.1. -/
def prefactor (n : ℕ) (s : ℝ) :=
  -((n:ℝ) + s - 1) * Real.Gamma (((n:ℝ) + s - 1) / 2) /
    (Real.pi ^ ((n:ℝ)/2) * 2 ^ (1-s) * Real.Gamma ((1-s)/2))

def massRow (s : ℝ) (u : E → ℝ) (x y : E) :=
  |u y - u x| / ‖x-y‖ ^ ((n:ℝ) + s)

/-- Equation (19), a nonnegative iterated integral with only the
outer endpoint restricted to the compact set. -/
def condition19 (s : ℝ) (u : E → ℝ) :=
  ∀ K : Set E, IsCompact K →
    (∫⁻ x in K, ∫⁻ y : E, ENNReal.ofReal (massRow s u x y)) < ∞

def gradRow (s : ℝ) (u : E → ℝ) (x y : E) :=
  (u x - u y) • kernel 1 s (x-y)

def divRow (s : ℝ) (φ : E → E) (x y : E) :=
  ⟪φ x + φ y,kernel 1 s (x-y)⟫

/-- Symmetric removal of the open ball, including integrability on
each of its complements. -/
def Principal {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : E) (F : E → X) (v : X) :=
  (∀ r > 0, IntegrableOn F (ball x r)ᶜ) ∧
    Tendsto (fun r => ∫ y in (ball x r)ᶜ, F y) (𝓝[>] 0) (𝓝 v)

theorem kernel_norm (hs : 0 < s) (z : E) :
    ‖kernel 1 s z‖ = 1 / ‖z‖ ^ ((n:ℝ) + s) := by
  rw [norm_kernel zero_le_one hs, one_mul, weight, one_div]
  simp only [Space,finrank_euclideanSpace_fin,show -(n:ℝ) - s = -((n:ℝ)+s) by ring,
    Real.rpow_neg (norm_nonneg z)]

theorem local_rows (hs : 0 < s) (hi : LocallyIntegrable u volume)
    (hj : condition19 s u) (K : Set E) (hK : IsCompact K) :
    Integrable (uncurry (gradRow s u)) ((volume.restrict K).prod volume) := by
  have hu := hi.aestronglyMeasurable
  have m : AEStronglyMeasurable (uncurry (gradRow s u)) ((volume.restrict K).prod volume) :=
    ((hu.restrict.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
      (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).smul
      ((measurable_kernel 1 s).comp_measurable
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  rw [← integrable_norm_iff m]
  refine ⟨m.norm,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => norm_nonneg _)).mpr ?_⟩
  rw [lintegral_prod _ m.norm.aemeasurable.ennreal_ofReal]
  convert hj K hK using 1
  congr 1
  funext x
  congr 1
  funext y
  rw [uncurry_apply_pair,gradRow,massRow,norm_smul,kernel_norm hs,
    Real.norm_eq_abs,abs_sub_comm (u x),mul_one_div]

theorem increment (s : ℝ) (u : E → ℝ) (x z : E) :
    gradRow s u x (x+z) = slope (kernel 1 s) u x z := by
  rw [gradRow,sub_add_eq_sub_sub,sub_self,zero_sub,odd,← neg_sub (u (x+z)) (u x),
    neg_smul_neg]
  rfl

theorem slope_rows (hs : 0 < s) (hi : LocallyIntegrable u volume)
    (hj : condition19 s u) (K : Set E) (hK : IsCompact K) :
    Integrable (uncurry (slope (kernel 1 s) u)) ((volume.restrict K).prod volume) := by
  apply ((measurePreserving_prod_add (volume.restrict K) volume).integrable_comp_of_integrable
    (local_rows hs hi hj K hK)).congr
  filter_upwards with p
  exact increment s u p.1 p.2

theorem principal_of_integrable [NeZero n] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : E) {F : E → X} (i : Integrable F) : Principal x F (∫ y, F y) := by
  refine ⟨fun _ _ => i.restrict,?_⟩
  simp_rw [← integral_indicator measurableSet_ball.compl]
  have h : ∀ᵐ y : E ∂volume, y ≠ x := by
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact measure_singleton x
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖F y‖)
    (Eventually.of_forall fun _ => i.aestronglyMeasurable.indicator measurableSet_ball.compl)
    (Eventually.of_forall fun r => Eventually.of_forall fun y => norm_indicator_le_norm_self _ _)
    i.norm ?_
  filter_upwards [h] with y hy
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (dist_pos.mpr hy))]
    with r hr
  exact (indicator_of_mem (show y ∈ (ball x r)ᶜ from
    mt mem_ball.mp (show r < dist y x from hr).not_gt) F).symm

/-- The principal value in Definition 2.1 agrees almost everywhere
with the absolutely convergent row. -/
theorem gradient_principal [NeZero n] (hs : 0 < s) (hi : LocallyIntegrable u volume)
    (hj : condition19 s u) :
    ∀ᵐ x : E ∂volume, Integrable (massRow s u x) ∧
      Principal x (gradRow s u x) (gradient volume (kernel 1 s) u x) := by
  have loc (m : ℕ) : ∀ᵐ x : E ∂volume, x ∈ closedBall (0:E) m →
      Integrable (gradRow s u x) := by
    rw [← ae_restrict_iff' measurableSet_closedBall]
    exact (local_rows hs hi hj _ (isCompact_closedBall _ _)).prod_right_ae
  filter_upwards [ae_all_iff.mpr loc] with x hx
  obtain ⟨m,hm⟩ := exists_nat_gt ‖x‖
  have row := hx m (mem_closedBall.mpr (by rw [dist_zero_right]; exact hm.le))
  constructor
  · apply row.norm.congr
    filter_upwards with y
    rw [gradRow,norm_smul,kernel_norm hs,Real.norm_eq_abs,
      abs_sub_comm (u x),mul_one_div,massRow]
  · have eq : (∫ y, gradRow s u x y) = gradient volume (kernel 1 s) u x := by
      rw [← integral_add_left_eq_self _ x]
      simp only [increment,gradient]
    rw [← eq]
    exact principal_of_integrable x row

theorem tail_kernel [NeZero n] (hs : 0 < s) (lt : s < 1) (hr : 0 < r) :
    IntegrableOn (kernel 1 s : E → E) (ball 0 r)ᶜ := by
  have b : Integrable (fun z : E => majorant (finrank ℝ E) 1 s r⁻¹ 1 ‖z‖) :=
    majorant_integrable hs lt _ _ _
  apply b.restrict.mono' (measurable_kernel _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (show MeasurableSet (ball (0:E) r) from measurableSet_ball).compl] with z hz
  have h : r ≤ ‖z‖ := le_of_not_gt (fun l => hz (mem_ball_zero_iff.mpr l))
  rw [norm_kernel zero_le_one hs,majorant,weight]
  refine le_mul_of_one_le_left (by positivity) ?_
  split
  · rw [← div_eq_inv_mul]
    exact (one_le_div hr).mpr h
  norm_num

theorem odd_pair [NeZero n] (hs : 0 < s) (lt : s < 1) (hr : 0 < r) (v : E) :
    IntegrableOn (fun z => ⟪v,kernel 1 s z⟫) (ball (0:E) r)ᶜ ∧
      (∫ z in (ball (0:E) r)ᶜ, ⟪v,kernel 1 s z⟫) = 0 := by
  have b : Integrable (kernel 1 s : E → E) (volume.restrict (ball 0 r)ᶜ) :=
    tail_kernel hs lt hr
  refine ⟨b.const_inner (𝕜:=ℝ) v,?_⟩
  rw [← integral_indicator measurableSet_ball.compl]
  let f := (ball (0:E) r)ᶜ.indicator (fun z => ⟪v,kernel 1 s z⟫)
  have h (z : E) : f (-z) = -f z := by
    by_cases b : r ≤ ‖z‖ <;> simp [f,odd,b]
  have eq := integral_neg_eq_self f volume
  simp_rw [h] at eq
  rw [integral_neg] at eq
  exact neg_eq_self.mp eq

theorem translate_tail (x : E) (r : ℝ) (F : E → ℝ) :
    (∫ y in (ball x r)ᶜ, F y) = ∫ z in (ball (0:E) r)ᶜ, F (x+z) := by
  rw [← integral_indicator measurableSet_ball.compl,← integral_indicator measurableSet_ball.compl,
    ← integral_add_left_eq_self _ x]
  apply integral_congr_ae
  filter_upwards with z
  simp [indicator,mem_ball,dist_eq_norm]

theorem translate_tail_iff (x : E) (r : ℝ) (F : E → ℝ) :
    IntegrableOn F (ball x r)ᶜ ↔ IntegrableOn (fun z => F (x+z)) (ball (0:E) r)ᶜ := by
  have m := measurePreserving_add_left (volume : Measure E) x
  rw [← m.integrableOn_comp_preimage (m.measurable.measurableEmbedding (add_right_injective x))]
  have b : (fun z => x+z) ⁻¹' (ball x r)ᶜ = (ball (0:E) r)ᶜ := by
    ext z
    simp [mem_ball,dist_eq_norm]
  rw [b]
  rfl

theorem div_expand (s : ℝ) (φ : E → E) (x z : E) :
    divRow s φ x (x+z) =
      -(trace (kernel 1 s) φ x z + ⟪2 • φ x,kernel 1 s z⟫) := by
  rw [divRow,sub_add_eq_sub_sub,sub_self,zero_sub,odd,inner_neg_right,trace,
    inner_add_left,inner_sub_left,two_smul,inner_add_left]
  ring

theorem div_tail [NeZero n] (hs : 0 < s) (lt : s < 1) (hr : 0 < r)
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : E) :
    IntegrableOn (fun y => ‖φ x + φ y‖ / ‖x-y‖ ^ ((n:ℝ)+s)) (ball x r)ᶜ := by
  rw [translate_tail_iff]
  obtain ⟨B,h⟩ := hc.exists_bound_of_continuous hd.continuous
  have m : Measurable (fun z => ‖φ x + φ (x+z)‖ / ‖x-(x+z)‖ ^ ((n:ℝ)+s)) :=
    (measurable_const.add (hd.continuous.measurable.comp
      (measurable_const.add measurable_id))).norm.div
        ((measurable_const.sub (measurable_const.add measurable_id)).norm.pow_const _)
  apply (Integrable.const_mul (Integrable.norm (tail_kernel (n:=n) hs lt hr)) (2*B)).mono'
    m.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_of_nonneg (by positivity),sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,
    kernel_norm hs,mul_one_div]
  exact div_le_div_of_nonneg_right ((norm_add_le _ _).trans
    ((add_le_add (h _) (h _)).trans_eq (two_mul _).symm)) (by positivity)

/-- Lemma 3.5 for the summed divergence row. The discarded odd term
is integrable on every complement of a positive-radius ball. -/
theorem divergence_principal [NeZero n] (hs : 0 < s) (lt : s < 1)
    (hd : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (x : E) :
    Principal x (divRow s φ x) (-(divergence volume (kernel 1 s) φ x)) := by
  obtain ⟨B,b⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  have t : Integrable (trace (kernel 1 s) φ x) :=
    trace_integrable hd.continuous.stronglyMeasurable (measurable_kernel _ _)
      (majorant_integrable hs lt 1 L B) (majorizes zero_le_one hs l b) x
  constructor
  · intro r hr
    rw [translate_tail_iff]
    simp only [div_expand]
    exact (t.restrict.add (odd_pair hs lt hr (2 • φ x)).1).neg
  · apply (principal_of_integrable (0:E) t).2.neg.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    obtain ⟨i,j⟩ := odd_pair hs lt (show 0 < r from hr) (2 • φ x)
    rw [translate_tail x]
    simp only [div_expand,integral_neg,integral_add t.restrict i,j,add_zero]

def Ds (s : ℝ) (u : E → ℝ) (x : E) :=
  prefactor n s • gradient volume (kernel 1 s) u x

def divs (s : ℝ) (φ : E → E) (x : E) :=
  prefactor n s * divergence volume (kernel 1 s) φ x

-- claim: C13-t3-6@1
/-- Bellido, Cueto and Mora-Corral (2020), Theorem 3.6, pp. 965–966.
Condition (19) is imposed on the original endpoints. Both operators
are identified with Definitions 2.1 and 3.1 using their signed
coefficient and the indicated centered principal values. The gradient
row actually converges absolutely almost everywhere. Both global
pairings are absolutely integrable for each compactly supported C¹
test, without a global L¹ assumption on the function. -/
theorem fractional_parts [NeZero n] (hs : 0 < s) (lt : s < 1)
    (hi : LocallyIntegrable u volume) (hj : condition19 s u) :
    LocallyIntegrable (Ds s u) volume ∧
    (∀ᵐ x : E ∂volume, Integrable (massRow s u x) ∧
      ∃ v, Principal x (gradRow s u x) v ∧ Ds s u x = prefactor n s • v) ∧
    (∀ φ : E → E, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x : E, (∀ r > 0, IntegrableOn
        (fun y => ‖φ x + φ y‖ / ‖x-y‖ ^ ((n:ℝ)+s)) (ball x r)ᶜ) ∧
        ∃ d, Principal x (divRow s φ x) d ∧ divs s φ x = -prefactor n s * d) ∧
      Integrable (fun x => ⟪Ds s u x,φ x⟫) ∧
      Integrable (fun x => u x * divs s φ x) ∧
      (∫ x, ⟪Ds s u x,φ x⟫) = -(∫ x, u x * divs s φ x)) := by
  refine ⟨locallyIntegrable_iff.mpr ?_,?_,?_⟩
  · exact fun K hK => (integrable_gradient (slope_rows hs hi hj K hK)).smul (prefactor n s)
  · filter_upwards [gradient_principal hs hi hj] with x h
    exact ⟨h.1,_,h.2,rfl⟩
  intro φ hd hc
  refine ⟨fun x => ⟨fun _ hr => div_tail hs lt hr hd hc x,
    _,divergence_principal hs lt hd hc x,by rw [neg_mul_neg]; rfl⟩,?_⟩
  obtain ⟨B,b⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨L,l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hd one_ne_zero
  have hK : IsCompact (tsupport φ) := hc
  obtain ⟨a,g,e⟩ := Translation.local_parts hK.measurableSet
    (hi.integrableOn_isCompact hK) hd.continuous.stronglyMeasurable
    (fun _ hx => image_eq_zero_of_notMem_tsupport hx) b (measurable_kernel 1 s)
    (odd 1 s) (majorant_integrable hs lt 1 L B) (majorizes zero_le_one hs l b) (slope_rows hs hi hj _ hK)
  have first (x : E) : ⟪Ds s u x,φ x⟫ =
      prefactor n s * ⟪φ x,gradient volume (kernel 1 s) u x⟫ := by
    rw [Ds,real_inner_smul_left,real_inner_comm]
  have second (x : E) : u x * divs s φ x =
      prefactor n s * (u x * divergence volume (kernel 1 s) φ x) := by
    rw [divs,mul_left_comm]
  simp_rw [first,second]
  exact ⟨g.const_mul _,a.const_mul _,by rw [integral_const_mul,integral_const_mul,e,mul_neg,neg_neg]⟩

#print axioms fractional_parts

end NonLocalLib.Application.C13
