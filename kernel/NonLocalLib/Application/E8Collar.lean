module

public import NonLocalLib.Application.E6Coercivity
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Extension by a folding map

Bonforte, Sire and Vázquez (2015), (93)–(97), PDF pp. 29–30.
Use the same exponent on the domain and on the ambient space.
The collar geometry is stated independently of Sobolev functions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Collar
open Real MeasureTheory Filter Set Metric Module E12Energy E6Coercivity
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {Ω U : Set E} {r : E → E} {χ u : E → ℝ}
    {p a d L C : ℝ}

/-- Fold a collar U back into Ω. The pushforward condition counts the
multiplicity of the fold and allows a bounded change of volume. -/
structure Fold (μ : Measure E) (Ω U : Set E) (r : E → E) (d L C : ℝ) : Prop where
  width : 0 < d
  stretch : 0 < L
  volume : 0 < C
  measurable : Measurable r
  patch : MeasurableSet U
  near : ∀ x ∉ U, d ≤ infDist x Ω
  fix : ∀ x ∈ Ω, r x = x
  lip : ∀ x ∈ U, ∀ y ∈ U, ‖r x - r y‖ ≤ L * ‖x-y‖
  pull : (μ.restrict U).map r ≤ ENNReal.ofReal C • μ.restrict Ω

def cutoff (d : ℝ) (Ω : Set E) (x : E) := max (1 - infDist x Ω / d) 0

def extend (d : ℝ) (Ω : Set E) (r : E → E) (u : E → ℝ) (x : E) :=
  cutoff d Ω x * u (r x)

def massTerm (U : Set E) (p : ℝ) (u : E → ℝ) (r : E → E) :=
  U.indicator fun x => |u (r x)|^p

def pairTerm (U : Set E) (p a : ℝ) (u : E → ℝ) (r : E → E) :=
  (U ×ˢ U).indicator (density p a u ∘ Prod.map r r)

omit [MeasurableSpace E] [BorelSpace E] in
theorem cutoff_range (hd : 0 < d) (Ω : Set E) (x : E) :
    cutoff d Ω x ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_right _ _, max_le (sub_le_self _ (div_nonneg infDist_nonneg hd.le)) zero_le_one⟩

theorem pull_bound {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {V : Set X} {f : X → ℝ} {r : X → X} (hv : MeasurableSet V)
    (hr : Measurable r) (hC : 0 ≤ C) (h : (μ.restrict V).map r ≤ ENNReal.ofReal C • ν)
    (hf : Integrable f ν) (hn : ∀ x, 0 ≤ f x) :
    Integrable (V.indicator (f ∘ r)) μ ∧
      (∫ x, V.indicator (f ∘ r) x ∂μ) ≤ C * ∫ x, f x ∂ν := by
  have hi := hf.smul_measure (ENNReal.ofReal_ne_top (r := C))
  have hm := hi.mono_measure h
  refine ⟨IntegrableOn.integrable_indicator (hm.comp_measurable hr) hv,?_⟩
  have h0 := integral_mono_measure h (Eventually.of_forall hn) hi
  rw [integral_map hr.aemeasurable hm.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal hC,smul_eq_mul] at h0
  rw [integral_indicator hv]
  exact h0

omit [BorelSpace E] in
theorem Fold.pair_pull [SFinite μ] (h : Fold μ Ω U r d L C) :
    ((μ.prod μ).restrict (U ×ˢ U)).map (Prod.map r r) ≤
      ENNReal.ofReal (C*C) • (μ.restrict Ω).prod (μ.restrict Ω) := by
  rw [← Measure.prod_restrict, ← Measure.map_prod_map _ _ h.measurable h.measurable]
  have hh := Measure.prod_mono h.pull h.pull
  rwa [Measure.prod_smul_left, Measure.prod_smul_right,smul_smul,
    ← ENNReal.ofReal_mul h.volume.le] at hh

def K (d : ℝ) := max d⁻¹ 1

omit [MeasurableSpace E] [BorelSpace E] in
theorem cutoff_delta (Ω : Set E) (hd : 0 < d) (x y : E) :
    |cutoff d Ω x - cutoff d Ω y| ≤ K d * min ‖x-y‖ 1 := by
  rcases le_total ‖x-y‖ 1 with h|h
  · rw [min_eq_left h]
    apply (abs_max_sub_max_le_abs _ _ _).trans
    rw [sub_sub_sub_cancel_left, ← sub_div,abs_div,abs_of_pos hd,div_eq_inv_mul]
    have hi : |infDist y Ω - infDist x Ω| ≤ ‖x-y‖ := by
      simpa [Real.dist_eq,dist_comm y x,dist_eq_norm] using (lipschitz_infDist_pt Ω).dist_le_mul y x
    exact mul_le_mul (le_max_left _ _) hi (abs_nonneg _)
      (zero_le_one.trans (le_max_right _ _))
  · rw [min_eq_right h,mul_one]
    have hx := cutoff_range hd Ω x
    have hy := cutoff_range hd Ω y
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

omit [BorelSpace E] in
theorem Fold.zero (h : Fold μ Ω U r d L C) {x : E} (hx : x ∉ U) :
    cutoff d Ω x = 0 :=
  max_eq_right (sub_nonpos.mpr ((one_le_div h.width).mpr (h.near x hx)))

omit [BorelSpace E] in
theorem Fold.agree (h : Fold μ Ω U r d L C) (u : E → ℝ) : EqOn (extend d Ω r u) u Ω := by
  intro x hx
  simp [extend,h.fix x hx,cutoff,infDist_zero_of_mem hx]

theorem Fold.meas (h : Fold μ Ω U r d L C) (hu : Measurable u) :
    Measurable (extend d Ω r u) :=
  ((measurable_const.sub ((continuous_infDist_pt Ω).measurable.div_const d)).max
    measurable_const).mul (hu.comp h.measurable)

omit [BorelSpace E] in
theorem Fold.point (h : Fold μ Ω U r d L C) (hp : 0 < p) (u : E → ℝ) (x : E) :
    |extend d Ω r u x|^p ≤ massTerm U p u r x := by
  by_cases hx : x ∈ U
  · have hc := cutoff_range h.width Ω x
    rw [extend,massTerm,indicator_of_mem hx,abs_mul,abs_of_nonneg hc.1]
    exact rpow_le_rpow (mul_nonneg hc.1 (abs_nonneg _))
      (mul_le_of_le_one_left (abs_nonneg _) hc.2) hp.le
  · simp [extend,massTerm,hx,h.zero hx,zero_rpow hp.ne']

omit [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] in
theorem mass_nn (U : Set E) (p : ℝ) (u : E → ℝ) (r : E → E) (x : E) :
    0 ≤ massTerm U p u r x :=
  indicator_nonneg (fun _ _ => rpow_nonneg (abs_nonneg _) _) _

omit [MeasurableSpace E] [BorelSpace E] in
theorem dens_nn (p a : ℝ) (u : E → ℝ) (z : E × E) : 0 ≤ density p a u z :=
  mul_nonneg (rad_nn _ _) (rpow_nonneg (abs_nonneg _) _)

omit [BorelSpace E] in
theorem Fold.weighted (h : Fold μ Ω U r d L C) (u : E → ℝ)
    (hp : 0 < p) (ha : 0 ≤ a) {x : E} (hx : x ∈ U) (y : E) :
    radial a (x-y) * (cutoff d Ω y * |u (r x)-u (r y)|)^p ≤
      L^a * pairTerm U p a u r (x,y) := by
  by_cases hy : y ∈ U
  · have hc := cutoff_range h.width Ω y
    rw [pairTerm,indicator_of_mem (show (x,y) ∈ U ×ˢ U from ⟨hx,hy⟩)]
    change _ ≤ L^a * (radial a (r x - r y) * |u (r x)-u (r y)|^p)
    by_cases he : r x = r y
    · simp [he,zero_rpow hp.ne']
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have h1 := rpow_le_rpow_of_nonpos hr (h.lip x hx y hy) (neg_nonpos.mpr ha)
    rw [mul_rpow h.stretch.le (norm_nonneg _),rpow_neg h.stretch.le,
      inv_mul_le_iff₀ (rpow_pos_of_pos h.stretch _)] at h1
    have h2 := rpow_le_rpow (mul_nonneg hc.1 (abs_nonneg (u (r x) - u (r y))))
      (mul_le_of_le_one_left (abs_nonneg _) hc.2) hp.le
    rw [← mul_assoc]
    exact mul_le_mul h1 h2 (rpow_nonneg (mul_nonneg hc.1 (abs_nonneg _)) _)
      (mul_nonneg (rpow_nonneg h.stretch.le _) (rad_nn _ _))
  · simp [pairTerm,hy,h.zero hy,zero_rpow hp.ne']

def correction (p a : ℝ) (H : E → ℝ) (z : E × E) :=
  gain p a (z.1-z.2) * (H z.1 + H z.2)

def major (p a d L : ℝ) (H : E → ℝ) (G : E × E → ℝ) (z : E × E) :=
  2^p * ((K d)^p * correction p a H z + L^a * G z)

omit [BorelSpace E] in
theorem Fold.patch_estimate (h : Fold μ Ω U r d L C) (u : E → ℝ)
    (hp : 0 < p) (ha : 0 ≤ a) {x : E} (hx : x ∈ U) (y : E) :
    density p a (extend d Ω r u) (x,y) ≤
      major p a d L (massTerm U p u r) (pairTerm U p a u r) (x,y) := by
  have hK : 0 ≤ K d := zero_le_one.trans (le_max_right _ _)
  have hx' := cutoff_range h.width Ω y
  have hg : 0 ≤ min ‖x-y‖ 1 := le_min (norm_nonneg _) zero_le_one
  have hh : |extend d Ω r u x-extend d Ω r u y| ≤
      (K d * min ‖x-y‖ 1) * |u (r x)| + cutoff d Ω y * |u (r x)-u (r y)| := by
    apply (abs_sub_le _ (cutoff d Ω y * u (r x)) _).trans
    rw [extend,extend,← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg hx'.1]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (cutoff_delta Ω h.width x y)
      (abs_nonneg _)) _
  have h1 := (rpow_le_rpow (abs_nonneg _) hh hp.le).trans
    (NonLocalLib.Kernel.PowerTest.sum_power hp.le (by positivity)
      (mul_nonneg hx'.1 (abs_nonneg _)))
  have h2 := mul_le_mul_of_nonneg_left h1 (rad_nn a (x-y))
  rw [mul_left_comm, mul_add] at h2
  apply h2.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add _ (h.weighted u hp ha hx y)
  rw [mul_rpow (mul_nonneg hK hg) (abs_nonneg _),mul_rpow hK hg]
  let H := massTerm U p u r
  change _ ≤ K d ^ p * (gain p a (x-y) * (H x + H y))
  have he : |u (r x)|^p ≤ H x + H y := by
    rw [show H x = |u (r x)|^p from indicator_of_mem hx _]
    exact le_add_of_nonneg_right (mass_nn _ _ _ _ _)
  exact le_trans (le_of_eq (show _ = K d ^ p * (gain p a (x-y) * |u (r x)|^p) by
    unfold gain; ring)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left he (gain_pos _ _ _)) (rpow_nonneg hK _))

omit [BorelSpace E] in
theorem Fold.estimate (h : Fold μ Ω U r d L C) (u : E → ℝ)
    (hp : 0 < p) (ha : 0 ≤ a) (z : E × E) :
    density p a (extend d Ω r u) z ≤
      major p a d L (massTerm U p u r) (pairTerm U p a u r) z := by
  rcases z with ⟨x,y⟩
  by_cases hx : x ∈ U
  · exact h.patch_estimate _ hp ha hx y
  by_cases hy : y ∈ U
  · have hh := h.patch_estimate u hp ha hy x
    simpa [major,correction,gain,pairTerm,density,radial,hx,norm_sub_rev y x,
      abs_sub_comm (extend d Ω r u y) (extend d Ω r u x),
      add_comm (massTerm U p u r y) (massTerm U p u r x)] using hh
  · simp [major,correction,pairTerm,massTerm,density,extend,hx,hy,h.zero hx,h.zero hy,
      zero_rpow hp.ne']

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
    {H : E → ℝ}

theorem correction_integral (hm : Measurable H) (hn : ∀ x, 0 ≤ H x)
    (hi : Integrable H μ) (hg : Integrable (gain p a) μ) :
    (∫ z, correction p a H z ∂μ.prod μ) =
      2 * (∫ y, gain p a y ∂μ) * ∫ x, H x ∂μ := by
  let F := fun z : E × E => gain p a (z.1-z.2) * H z.1
  let G := fun z : E × E => gain p a (z.1-z.2) * H z.2
  have hh := pair_int hm hi hg
  have hF : Integrable F (μ.prod μ) := by
    refine hh.mono' (((gain_meas E p a).comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_fst)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gain_pos _ _ _) (hn _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hn _)) (gain_pos _ _ _)
  have hG : Integrable G (μ.prod μ) := by
    refine hh.mono' (((gain_meas E p a).comp (measurable_fst.sub measurable_snd)).mul
      (hm.comp measurable_snd)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gain_pos _ _ _) (hn _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hn _)) (gain_pos _ _ _)
  rw [show correction p a H = fun z => F z + G z by
    funext z; exact mul_add _ _ _,integral_add hF hG,integral_prod _ hF,integral_prod_symm _ hG]
  simp only [F,G,integral_mul_const,integral_sub_left_eq_self,integral_sub_right_eq_self,
    integral_const_mul]
  ring

def part (μ : Measure E) (p a : ℝ) (u : E → ℝ) := cost (density p a u) μ

def total (μ : Measure E) (p a : ℝ) (u : E → ℝ) :=
  powerMass μ p u + part μ p a u

def multiplier (μ : Measure E) (p a d L C : ℝ) :=
  C + 2^p * (K d ^ p * (2 * (∫ y, gain p a y ∂μ) * C) + L^a * (C*C))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem multiplier_pos (μ : Measure E) (p a d : ℝ) (hL : 0 < L) (hC : 0 < C) :
    0 < multiplier μ p a d L C := by
  have hk : 0 ≤ K d := zero_le_one.trans (le_max_right _ _)
  have hg : 0 ≤ ∫ y, gain p a y ∂μ := integral_nonneg (gain_pos _ _)
  unfold multiplier
  positivity

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem total_nonneg (μ : Measure E) (p a : ℝ) (u : E → ℝ) : 0 ≤ total μ p a u :=
  add_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _)
    (integral_nonneg (dens_nn _ _ _))

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem Fold.pull_mass (h : Fold μ Ω U r d L C)
    (hu : Space (μ.restrict Ω) p a u) :
    Integrable (massTerm U p u r) μ ∧ (∫ x, massTerm U p u r x ∂μ) ≤
      C * powerMass (μ.restrict Ω) p u :=
  pull_bound h.patch h.measurable h.volume.le h.pull hu.finite
    (fun _ => rpow_nonneg (abs_nonneg _) _)

omit [BorelSpace E] in
theorem Fold.pull_energy (h : Fold μ Ω U r d L C) (hu : Space (μ.restrict Ω) p a u) :
    Integrable (pairTerm U p a u r) (μ.prod μ) ∧
      (∫ z, pairTerm U p a u r z ∂μ.prod μ) ≤ C*C * part (μ.restrict Ω) p a u :=
  pull_bound (h.patch.prod h.patch) (h.measurable.prodMap h.measurable)
    (mul_nonneg h.volume.le h.volume.le) h.pair_pull hu.seminorm (dens_nn _ _ _)

theorem Fold.global (h : Fold μ Ω U r d L C) (hp : 0 < p) (ha : 0 ≤ a)
    (hg : Integrable (gain p a) μ) (hu : Space (μ.restrict Ω) p a u) :
    Space μ p a (extend d Ω r u) ∧ total μ p a (extend d Ω r u) ≤
      multiplier μ p a d L C * total (μ.restrict Ω) p a u := by
  let H := massTerm U p u r
  let G := pairTerm U p a u r
  let v := extend d Ω r u
  let T := total (μ.restrict Ω) p a u
  have hT : 0 ≤ T := total_nonneg _ _ _ _
  have hL := h.stretch
  have hC := h.volume
  have hk : 0 ≤ K d := zero_le_one.trans (le_max_right _ _)
  have h0 : 0 ≤ ∫ y, gain p a y ∂μ := integral_nonneg (gain_pos _ _)
  have hm : Measurable H := (((continuous_abs.measurable.comp (hu.measurable.comp h.measurable)).pow_const p).indicator h.patch)
  have hn : ∀ x, 0 ≤ H x := mass_nn _ _ _ _
  have h1 := h.pull_mass hu
  have h2 := h.pull_energy hu
  have h3 : Integrable (correction p a H) (μ.prod μ) := pair_int hm h1.1 hg
  have h4 : Integrable (major p a d L H G) (μ.prod μ) :=
    ((h3.const_mul (K d ^ p)).add (h2.1.const_mul (L^a))).const_mul (2^p)
  have hv : Measurable v := h.meas hu.measurable
  have hi : Integrable (fun x => |v x|^p) μ := by
    refine h1.1.mono' ((continuous_abs.measurable.comp hv).pow_const p).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    exact h.point hp u x
  have hj : Integrable (density p a v) (μ.prod μ) := by
    have hd : Measurable (density p a v) := by unfold density radial; fun_prop
    refine h4.mono' hd.aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (dens_nn _ _ _ _)]
    exact h.estimate u hp ha z
  refine ⟨⟨hv,hi,hj⟩,?_⟩
  have hmass : (∫ x, H x ∂μ) ≤ C*T := by
    exact h1.2.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (integral_nonneg (dens_nn _ _ _))) hC.le)
  have hpair : (∫ z, G z ∂μ.prod μ) ≤ C*C*T := by
    exact h2.2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (integral_nonneg (fun _ => rpow_nonneg (abs_nonneg _) _))) (mul_self_nonneg _))
  have he : (∫ z, major p a d L H G z ∂μ.prod μ) ≤
      2^p * (K d ^ p * (2 * (∫ y, gain p a y ∂μ) * (C*T)) + L^a * (C*C*T)) := by
    unfold major
    rw [integral_const_mul,integral_add (h3.const_mul _) (h2.1.const_mul _),
      integral_const_mul,integral_const_mul,correction_integral hm hn h1.1 hg]
    gcongr
  have hx := (integral_mono hi h1.1 (h.point hp u)).trans hmass
  have hy := (integral_mono hj h4 (h.estimate u hp ha)).trans he
  apply (add_le_add hx hy).trans_eq
  change _ = multiplier μ p a d L C * T
  unfold multiplier
  ring

def magnitude (μ : Measure E) (p a : ℝ) (u : E → ℝ) := total μ p a u ^ p⁻¹

-- claim: E8-t7-1@2
/-- A common-exponent extension for the fractional range in (93).
The constant is uniform in u, with an explicit formula. -/
theorem extension [Nontrivial E] (h : Fold μ Ω U r d L C)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (hp : 1 < p) :
    let a := order E s p
    ∃ D : ℝ, 0 < D ∧ ∀ u, Space (μ.restrict Ω) p a u →
      ∃ v, EqOn v u Ω ∧ Space μ p a v ∧
        magnitude μ p a v ≤ D * magnitude (μ.restrict Ω) p a u := by
  intro a
  have hp' := zero_lt_one.trans hp
  have hn := Nat.cast_nonneg (α := ℝ) (finrank ℝ E)
  have ha : (finrank ℝ E:ℝ) < a := lt_add_of_pos_right _ (mul_pos hs.1 hp')
  have hb : a < (finrank ℝ E:ℝ)+p := add_lt_add_right (mul_lt_of_lt_one_left hp' hs.2) _
  have hg := gain_int μ ha hb
  have hm := multiplier_pos μ p a d h.stretch h.volume
  refine ⟨_,rpow_pos_of_pos hm p⁻¹,?_⟩
  intro u hu
  obtain ⟨h1,h2⟩ := h.global hp' (hn.trans ha.le) hg hu
  refine ⟨_,h.agree u,h1,?_⟩
  rw [magnitude,magnitude,← mul_rpow hm.le (total_nonneg _ _ _ _)]
  exact rpow_le_rpow (total_nonneg _ _ _ _) h2 (inv_nonneg.mpr hp'.le)

#print axioms extension

end NonLocalLib.Application.E8Collar
