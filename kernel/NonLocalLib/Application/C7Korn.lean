module

public import NonLocalLib.Application.C7Fubini
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# C7 · tail estimates in the vector-valued fractional seminorm
-/

namespace NonLocalLib.Application.C7Tails
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open NonLocalLib.Application.C7Weighted NonLocalLib.Application.C7Integrate NonLocalLib.Application.C7Fubini NonLocalLib.Application.F8Radial
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {s r ε : ℝ} {u : E → E}

def tail (s r : ℝ) (h : E) := if r ≤ ‖h‖ then radial s h else 0

def mass (u : E → E) := ∫ x, ‖u x‖^2

def beta (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s r : ℝ) :=
  4 * ∫ h : E, tail s r h

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tail_nonneg (s r : ℝ) (h : E) : 0 ≤ tail s r h := by
  unfold tail
  split
  · exact radial_nonneg _ _
  exact le_rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem tail_meas (s r : ℝ) : Measurable (tail s r : E → ℝ) := by
  have h : Measurable (radial s : E → ℝ) := by unfold radial; fun_prop
  exact Measurable.ite (measurableSet_le measurable_const measurable_id.norm) h measurable_const

theorem tail_integrable (hs : 0 < s) (h1 : s < 1) (hr : 0 < r) :
    Integrable (tail s r : E → ℝ) := by
  have hm := tail_meas (E := E) s r
  refine ⟨hm.aestronglyMeasurable,?_⟩
  let a := (min r 1)^2
  have ha : 0 < a := by unfold a; positivity
  have h (z : E) : ‖tail s r z‖ₑ ≤ ENNReal.ofReal (1/a) *
      ENNReal.ofReal (NonLocalLib.Kernel.Fractional.weight (2*s) z * variation 1 ‖z‖) := by
    rw [Real.eNorm_eq_ofReal (tail_nonneg s r z),tail]
    split
    next hz =>
      have hw : radial s z = NonLocalLib.Kernel.Fractional.weight (2*s) z := by
        unfold radial NonLocalLib.Kernel.Fractional.weight power
        rw [show -(Module.finrank ℝ E:ℝ)-2*s = -((Module.finrank ℝ E:ℝ)+2*s) by ring,Real.rpow_neg (norm_nonneg _),one_div]
      have ha' : a ≤ variation 1 ‖z‖ := by
        unfold variation
        split
        · rw [div_one]
          exact pow_le_pow_left₀ (by positivity) ((min_le_left _ _).trans hz) 2
        · exact (pow_le_pow_left₀ (by positivity) (min_le_right r (1:ℝ)) 2).trans (by norm_num)
      rw [← hw, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ha]
      exact mul_le_mul_of_nonneg_left ha' (radial_nonneg _ _)
    simp
  unfold HasFiniteIntegral
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    integral_cost hs h1 zero_lt_one le_rfl]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

theorem beta_zero (hs : 0 < s) (h1 : s < 1) :
    Tendsto (beta E s) atTop (𝓝 0) := by
  have H : Tendsto (fun r : ℝ => ∫ h : E, tail s r h) atTop (𝓝 (∫ _ : E, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (tail s 1)
      (Eventually.of_forall fun r => (tail_meas s r).aestronglyMeasurable)
      ?_ (tail_integrable hs h1 zero_lt_one) (Eventually.of_forall fun h => ?_)
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
      filter_upwards with h
      rw [Real.norm_of_nonneg (tail_nonneg _ _ _),tail]
      split
      next h' => rw [tail,ite_eq_left (hr.trans h')]
      exact tail_nonneg _ _ _
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ‖h‖] with r hr
    rw [tail,ite_eq_right hr.not_ge]
  unfold beta
  simpa only [integral_zero,mul_zero] using H.const_mul 4

theorem finite (hs : 0 < s) (h1 : s < 1) (he : 0 < ε)
    (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^2)) :
    truncated ε (full s u) ≠ ∞ := by
  have H (h : E) : (∫⁻ x, cut ε (full s u) h x) ≤
      ENNReal.ofReal (tail s ε h) * ENNReal.ofReal (4*mass u) := by
    have hi' : Integrable (fun x => ‖u (x+h)‖^2) :=
      (measurePreserving_add_right volume h).integrable_comp_of_integrable hi
    have h₀ : Integrable (fun x => ‖u (x+h)-u x‖^2) := by
      refine ((hi'.add hi).const_mul 2).mono' (by fun_prop) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change _ ≤ 2 * (‖u (x+h)‖^2 + ‖u x‖^2)
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u (x+h)) (u x)) 2,
        sq_nonneg (‖u (x+h)‖-‖u x‖)]
    have hrow : (∫ x, ‖u (x+h)-u x‖^2) ≤ 4*mass u := by
      refine (integral_mono h₀ ((hi'.add hi).const_mul 2) ?_).trans_eq ?_
      · intro x
        change _ ≤ 2 * (‖u (x+h)‖^2 + ‖u x‖^2)
        nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u (x+h)) (u x)) 2,
          sq_nonneg (‖u (x+h)‖-‖u x‖)]
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hi' hi, integral_add_right_eq_self (fun x => ‖u x‖^2)]
      unfold mass
      ring
    by_cases hx : ε ≤ ‖h‖
    · simp only [cut,tail,ite_eq_left hx,full,ENNReal.ofReal_mul (radial_nonneg s h)]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal h₀
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hrow) _
    simp [cut,hx]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono H)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← ofReal_integral_eq_lintegral_ofReal
    (tail_integrable hs h1 he) (Eventually.of_forall (tail_nonneg _ _))]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem omitted (hs : 0 < s) (h1 : s < 1) (hr : 0 < r)
    (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^2)) :
    energy (coneCost (tail s r) u) ≤ ENNReal.ofReal (beta E s r * mass u) := by
  have hK := tail_integrable (E := E) hs h1 hr
  obtain ⟨i,b⟩ := projectedTail hu hi hK (tail_nonneg _ _)
  have hm := cone_meas hu (tail_meas s r)
  let F := Function.uncurry (coneCost (tail s r) u)
  have hF : Integrable F (volume.prod volume) := i
  have hn : ∀ᵐ z ∂volume.prod volume, 0 ≤ F z :=
    Eventually.of_forall fun z => mul_nonneg (tail_nonneg _ _ _) (sq_nonneg _)
  have he : energy (coneCost (tail s r) u) = ENNReal.ofReal (∫ z, F z ∂volume.prod volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF hn, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    rfl
  rw [he,integral_prod _ hF]
  refine ENNReal.ofReal_le_ofReal (b.trans_eq ?_)
  unfold beta mass
  ring

end NonLocalLib.Application.C7Tails

/-!
# C7 · closing the estimate on the entire cone

Absorption is performed with the lower cutoff still in place, so no
infinite energy is subtracted from itself. The cutoff then decreases
to zero by monotone convergence.
-/

namespace NonLocalLib.Application.C7Absorption
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open NonLocalLib.Application.C7Weighted NonLocalLib.Application.C7Integrate NonLocalLib.Application.C7Fubini NonLocalLib.Application.C7Tails
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {s ρ : ℝ} {Λ : Set E}

local notation "d" => Module.finrank ℝ E
local notation "V" => volume.real (ball (0:E) 1)

omit [Nontrivial E] in
private theorem choose_delta (h1 : s < 1) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ ∧ (108*factor E s)*δ^2*(δ^d*V) ≤
      (δ^power E s * coeff E ρ)/2 := by
  have ha := pos (E := E) hρ
  have he : 0 < 2-2*s := by linarith
  have ht : Tendsto (fun δ : ℝ => (108*factor E s)*V*δ^(2-2*s)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using
      ((Real.continuousAt_rpow_const 0 (2-2*s) (Or.inr he.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul ((108*factor E s)*V)
  have hu := ht.eventually (gt_mem_nhds (half_pos ha))
  have hb : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < ρ :=
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,hb',ht',hd⟩ := (hb.and (hu.and eventually_mem_nhdsWithin)).exists
  have hd' : 0 < δ := hd
  refine ⟨δ,hd',hb'.le,?_⟩
  have eq : δ^2 * δ^d = δ^(2-2*s) * δ^power E s := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hd', ← Real.rpow_add hd']
    unfold power
    congr 1
    push_cast
    ring
  have hz := mul_le_mul_of_nonneg_right ht'.le (Real.rpow_nonneg hd'.le (power E s))
  calc
    _ = (108*factor E s)*V*(δ^2*δ^d) := by ring
    _ = (108*factor E s)*V*δ^(2-2*s) * δ^power E s := by rw [eq,← mul_assoc]
    _ ≤ _ := hz
    _ = _ := by ring

private theorem absorb {A B C D : ℝ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hd : 0 ≤ D) (hsmall : B*D*C ≤ A/2) {X Y : ℝ≥0∞} (hx : X ≠ ∞)
    (h : ENNReal.ofReal A * X ≤ ENNReal.ofReal B *
      (ENNReal.ofReal C * Y + ENNReal.ofReal C * Y +
        ENNReal.ofReal D * (ENNReal.ofReal C * X))) :
    X ≤ ENNReal.ofReal (4*B*C/A) * Y := by
  by_cases hy : Y = ∞
  · rw [hy,ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
    exact le_top
  have hf := ENNReal.mul_ne_top (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top hy
  have hf' := ENNReal.mul_ne_top (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top hx
  have hg := ENNReal.mul_ne_top (a := ENNReal.ofReal D) ENNReal.ofReal_ne_top hf'
  have ht := ENNReal.mul_ne_top (a := ENNReal.ofReal B) ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hf,hf⟩,hg⟩)
  have H := ENNReal.toReal_mono ht h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hf,hf⟩) hg, ENNReal.toReal_add hf hf] at H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le,ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofReal hd] at H
  rw [← ENNReal.toReal_le_toReal hx (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ ha]
  nlinarith only [H,mul_le_mul_of_nonneg_right hsmall (ENNReal.toReal_nonneg (a := X))]

theorem uncut {F : E → E → ℝ} (hm : Measurable (Function.uncurry F))
    {A : ℝ≥0∞} (h : ∀ ε : ℝ, 0 < ε → truncated ε F ≤ A) : energy F ≤ A := by
  let a (n : ℕ) := 1 / ((n:ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let R (n : ℕ) (z : E) := ∫⁻ x, cut (a n) F z x
  have mR (n : ℕ) : Measurable (R n) := (meas_cut hm _).lintegral_prod_right
  have hR : Monotone R := by
    intro n m hnm z
    refine lintegral_mono fun x => ?_
    have le : a m ≤ a n := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hnm 1)
    by_cases hz : a n ≤ ‖z‖
    · simp [cut, hz,le.trans hz]
    simp [cut,hz]
  refine le_trans (b := ∫⁻ z, ⨆ n, R n z) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [Measure.ae_ne _ (0:E)] with z hz
    obtain ⟨n,hn⟩ := (ha.eventually (gt_mem_nhds (norm_pos_iff.mpr hz))).exists
    refine le_trans ?_ (le_iSup (fun n => R n z) n)
    have h' : a n ≤ ‖z‖ := hn.le
    simp only [R, cut, ite_eq_left h',le_refl]
  rw [lintegral_iSup mR hR]
  exact iSup_le (fun n => h (a n) (by unfold a; positivity))

theorem core (hΛ : Cone Λ) (hs : 0 < s) (h1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : E → E) (k : E → ℝ), Measurable u →
      Integrable (fun x => ‖u x‖^2) → Measurable k → (∀ z, 0 ≤ k z) →
      (∀ z ∈ Λ, radial s z ≤ k z) →
        energy (full s u) ≤ ENNReal.ofReal C * energy (coneCost k u) := by
  obtain ⟨w,ρ,hw⟩ := sector hΛ
  obtain ⟨δ,hd,hd',hsmall⟩ := choose_delta (E := E) h1 hw.pos
  have hv := ENNReal.toReal_pos (measure_ball_pos volume (0:E) one_pos).ne'
    measure_ball_lt_top.ne
  have hp : 0 < V := hv
  have hA := mul_pos (Real.rpow_pos_of_pos hd (power E s)) (pos (E := E) hw.pos)
  have hB := mul_pos (by norm_num : (0:ℝ)<108) (factor_pos (E := E) s)
  have hC := mul_pos (pow_pos hd d) hp
  refine ⟨4*(108*factor E s)*(δ^d*V)/(δ^power E s * coeff E ρ),by positivity,
    fun u k hu hi hk hn hl => ?_⟩
  refine uncut (full_meas s hu) fun ε he => ?_
  refine (absorb hA hB hC (sq_nonneg δ) hsmall (finite hs h1 he hu hi)
    (integrate hw hs hd hd' he hu hk hn hl)).trans ?_
  refine mul_le_mul_right (lintegral_mono fun z => lintegral_mono fun x => ?_) _
  by_cases hz : ε ≤ ‖z‖ <;> simp [cut,hz]

end NonLocalLib.Application.C7Absorption

/-!
# C7 · fractional Korn estimate on a double cone

The proof is in physical space. We use the whole-space Gagliardo
definition of the Sobolev seminorm, with Lebesgue measure in the base
point x and the displacement h. At radius zero our notation denotes
the cone without any upper cutoff.
-/

namespace NonLocalLib.Application.C7Korn
open MeasureTheory Set Filter Topology Metric NonLocalLib.Application.C7 NonLocalLib.Application.C7Tripods
open NonLocalLib.Application.C7Weighted NonLocalLib.Application.C7Integrate NonLocalLib.Application.C7Fubini NonLocalLib.Application.C7Tails
open NonLocalLib.Application.C7Absorption
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {s r a b : ℝ} {Λ : Set E} {k : E → ℝ} {u : E → E}

def remainder (s r : ℝ) (h : E) := if r = 0 then 0 else tail s r h

def decay (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s r : ℝ) :=
  if r = 0 then 0 else beta E s r

omit [FiniteDimensional ℝ E] [Nontrivial E] in
theorem remainder_meas (s r : ℝ) : Measurable (remainder s r : E → ℝ) := by
  unfold remainder
  by_cases hr : r = 0
  · simp [hr,measurable_const]
  simpa only [ite_eq_right hr] using tail_meas (E := E) s r

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem remainder_pos (s r : ℝ) (h : E) : 0 ≤ remainder s r h := by
  unfold remainder
  split
  · exact le_rfl
  exact tail_nonneg _ _ _

theorem decay_bound (hs : 0 < s) (h1 : s < 1) (hr : 0 ≤ r)
    (hu : Measurable u) (hi : Integrable (fun x => ‖u x‖^2)) :
    energy (coneCost (remainder s r) u) ≤ ENNReal.ofReal (decay E s r * mass u) := by
  rcases hr.eq_or_lt with he|he
  · simp [energy,coneCost,remainder,decay,← he]
  unfold remainder
  simpa only [decay,ite_eq_right he.ne'] using omitted hs h1 he hu hi

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gain (ha : 0 < a) (hn : ∀ z, 0 ≤ k z)
    (hl : ∀ z ∈ Λ, (r = 0 ∨ ‖z‖ < r) → a * radial s z ≤ k z) :
    ∀ z ∈ Λ, radial s z ≤ a⁻¹ * k z + remainder s r z := by
  intro z hz
  by_cases h : r = 0 ∨ ‖z‖ < r
  · exact le_add_of_le_of_nonneg ((le_inv_mul_iff₀ ha).mpr (hl _ hz h)) (remainder_pos _ _ _)
  rw [remainder, ite_eq_right (fun hr => h (Or.inl hr)), tail, ite_eq_left
    (le_of_not_gt fun h' => h (Or.inr h'))]
  exact le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr ha.le) (hn _))

omit [Nontrivial E] in
theorem decompose (ha : 0 < a) (hn : ∀ z, 0 ≤ k z) (hu : Measurable u) (hk : Measurable k)
    (s r : ℝ) : energy (coneCost (fun h => a⁻¹*k h + remainder s r h) u) =
      ENNReal.ofReal (a⁻¹) * energy (coneCost k u) + energy (coneCost (remainder s r) u) := by
  let F (h x : E) := ENNReal.ofReal (coneCost k u h x)
  let G (h x : E) := ENNReal.ofReal (coneCost (remainder s r) u h x)
  have hF : Measurable (Function.uncurry F) := (cone_meas hu hk).ennreal_ofReal
  have he (h x : E) : ENNReal.ofReal
      (coneCost (fun h => a⁻¹*k h + remainder s r h) u h x) =
      ENNReal.ofReal (a⁻¹) * F h x + G h x := by
    unfold F G coneCost
    rw [add_mul, mul_assoc, ENNReal.ofReal_add (mul_nonneg (by positivity)
      (mul_nonneg (hn _) (sq_nonneg _))) (mul_nonneg (remainder_pos _ _ _) (sq_nonneg _)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ a⁻¹)]
  unfold energy
  simp_rw [he]
  have hm (h : E) : Measurable (F h) := hF.comp (measurable_const.prodMk measurable_id)
  have eq (h : E) : (∫⁻ x, ENNReal.ofReal (a⁻¹) * F h x + G h x) =
      ENNReal.ofReal (a⁻¹) * (∫⁻ x, F h x) + (∫⁻ x, G h x) := by
    have mh : Measurable (fun x => ENNReal.ofReal a⁻¹ * F h x) := measurable_const.mul (hm h)
    rw [lintegral_add_left mh, lintegral_const_mul _ (hm h)]
  simp_rw [eq]
  have mh : Measurable (fun h => ENNReal.ofReal a⁻¹ * ∫⁻ x, F h x) :=
    measurable_const.mul hF.lintegral_prod_right
  rw [lintegral_add_left mh,
    lintegral_const_mul _ hF.lintegral_prod_right]

omit [Nontrivial E] in
theorem projected_le (hb : 0 < b) (hup : ∀ z, k z ≤ b * radial s z)
    (u : E → E) : ENNReal.ofReal (b⁻¹) * energy (coneCost k u) ≤ energy (full s u) := by
  rw [energy, energy,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun h => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun x => ?_
  have h₀ : |projected u h x| ≤ ‖u (x+h)-u x‖ := by
    by_cases hh : h = 0
    · simp [hh, projected]
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh),mul_one]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) h₀ 2
  rw [sq_abs] at h₁
  rw [← ENNReal.ofReal_mul (by positivity), coneCost, full]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hb, ← mul_assoc]
  exact mul_le_mul (hup h) h₁ (sq_nonneg _) (mul_nonneg hb.le (radial_nonneg _ _))

-- claim: C7-result-3@1
/-- Lemma 2.9, (2.15). The same constants work at every positive
radius r. Taking r=0 denotes no cutoff and gives zero remainder.
The two-sided estimate also holds when a seminorm is infinite.
A nonempty open scale-invariant cone is enough for the lower bound.
No assumption of symmetry is needed for this estimate. -/
theorem fractional_korn (hΛ : Cone Λ) (hs : 0 < s) (h1 : s < 1)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ decay E s 0 = 0 ∧
      Tendsto (decay E s) atTop (𝓝 0) ∧
      ∀ r : ℝ, 0 ≤ r → ∀ k : E → ℝ, Measurable k → (∀ z, 0 ≤ k z) →
        (∀ z, k z ≤ b * radial s z) →
        (∀ z ∈ Λ, (r = 0 ∨ ‖z‖ < r) → a * radial s z ≤ k z) →
        ∀ u : E → E, Measurable u → Integrable (fun x => ‖u x‖^2) →
          ENNReal.ofReal C₁ * energy (coneCost k u) ≤ energy (full s u) ∧
          energy (full s u) ≤ ENNReal.ofReal C₂ * energy (coneCost k u) +
            ENNReal.ofReal C₂ * ENNReal.ofReal (decay E s r * mass u) ∧
          (energy (coneCost k u) ≠ ∞ ↔ energy (full s u) ≠ ∞) := by
  obtain ⟨C,hC,H⟩ := core hΛ hs h1
  let B := C * max a⁻¹ 1
  have bp : 0 < B := by unfold B; positivity
  have h₁ : C*a⁻¹ ≤ B := mul_le_mul_of_nonneg_left (le_max_left _ _) hC.le
  have h₂ : C ≤ B := le_mul_of_one_le_right hC.le (le_max_right _ _)
  refine ⟨b⁻¹,B,inv_pos.mpr hb,bp,by simp [decay],?_,fun r hr k hk hn hup hl u hu hi => ?_⟩
  · apply (beta_zero (E := E) hs h1).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [decay,ite_eq_right hr.ne']
  have low := projected_le hb hup u
  have hi' : energy (full s u) ≤ ENNReal.ofReal B * energy (coneCost k u) +
      ENNReal.ofReal B * ENNReal.ofReal (decay E s r * mass u) := by
    have hm : Measurable (fun z => a⁻¹*k z + remainder s r z) :=
      (measurable_const.mul hk).add (remainder_meas s r)
    have h₀ (z : E) : 0 ≤ a⁻¹*k z + remainder s r z :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr ha.le) (hn z)) (remainder_pos _ _ _)
    refine (H u _ hu hi hm h₀ (gain ha hn hl)).trans ?_
    rw [decompose ha hn hu hk, mul_add, ← mul_assoc, ← ENNReal.ofReal_mul hC.le]
    exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal h₁) _)
      (mul_le_mul' (ENNReal.ofReal_le_ofReal h₂) (decay_bound hs h1 hr hu hi))
  refine ⟨low,hi',?_⟩
  constructor
  · intro hf
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩) hi'
  intro hf he
  rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hb)).ne'] at low
  exact hf (top_unique low)

#print axioms fractional_korn

end NonLocalLib.Application.C7Korn
