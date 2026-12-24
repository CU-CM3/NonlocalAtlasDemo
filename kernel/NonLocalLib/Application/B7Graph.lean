module

public import NonLocalLib.Application.F7Critical
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import NonLocalLib.Application.B7Cancellation

@[expose] public section
noncomputable section

/-!
# B7 · Small supports have expensive fractional energy

Integrate only against the part of a ball outside the support. This
elementary estimate works without requiring the order α to be strictly
less than the dimension.
-/

namespace NonLocalLib.Application.B7Levels
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {r α t : ℝ} {u v : E → ℝ} {A : Set E}

def clip (u : E → ℝ) (t : ℝ) (x : E) := max (u x-t) 0

def level (u : E → ℝ) (t : ℝ) := {x | t < u x}

def density (α : ℝ) (v : E → ℝ) (x y : E) :=
  (v x - v y)^2 / dist x y^((Module.finrank ℝ E:ℝ)+α)

variable [MeasurableSpace E]

def fractional (α : ℝ) (v : E → ℝ) (μ : Measure E) :=
  ∫⁻ x, ∫⁻ y, ENNReal.ofReal (density α v x y) ∂μ ∂μ

def mass (v : E → ℝ) (μ : Measure E) := ∫ x, v x^2 ∂μ

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_clip (hu : Measurable u) (t : ℝ) : Measurable (clip u t) := by
  unfold clip
  fun_prop

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem measurable_level (hu : Measurable u) (t : ℝ) : MeasurableSet (level u t) :=
  measurableSet_lt measurable_const hu

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem monotone_level (u : E → ℝ) : Antitone (level u) :=
  fun _ _ h _ hx => h.trans_lt hx

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem clip_zero {x : E} (hx : x ∉ level u t) : clip u t x = 0 :=
  max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem clip_diff (u : E → ℝ) (t : ℝ) (x y : E) :
    |clip u t x - clip u t y| ≤ |u x-u y| := by
  unfold clip
  simp only [max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (u x-u y),neg_abs_le (u x-u y),abs_nonneg (u x-u y)]

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def half (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  volume.real (ball (0:E) 1)/2

omit [Nontrivial E] in
theorem half_pos : 0 < half E :=
  div_pos (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne) (by norm_num)

theorem shell (hr : 0 < r) (hA : MeasurableSet A)
    (h : volume.real A ≤ r^Module.finrank ℝ E * half E) (hA' : volume A ≠ ∞) (x : E) :
    ENNReal.ofReal (r^Module.finrank ℝ E * half E) ≤ volume (ball x r \ A) := by
  have h₁ : volume.real (ball x r) = r^Module.finrank ℝ E * half E * 2 := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball,
      Measure.addHaar_real_closedBall volume x hr.le, half]
    ring
  have h₂ := measureReal_sdiff_add_inter (μ := volume) (s := ball x r) hA
    (measure_ball_lt_top.ne)
  have h₃ := measureReal_mono (μ := volume) (inter_subset_right (s := ball x r)) hA'
  have hf : volume (ball x r \ A) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono sdiff_subset) measure_ball_lt_top).ne
  rw [← ofReal_measureReal hf]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private theorem row_bound (hα : 0 < α) (hr : 0 < r)
    (hA : MeasurableSet A) (hA' : volume A ≠ ∞)
    (h : volume.real A ≤ r^Module.finrank ℝ E * half E)
    (hv : ∀ x ∉ A, v x = 0) (x : E) :
    ENNReal.ofReal (half E * v x^2) ≤
      ENNReal.ofReal (r^α) * ∫⁻ y, ENNReal.ofReal (density α v x y) := by
  by_cases hx : x ∈ A
  · have H := shell hr hA h hA' x
    let a := r^Module.finrank ℝ E
    have ha : 0 < a := by unfold a; positivity
    let B := a * r^α
    have hB : 0 < B := by unfold B; positivity
    apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ha).ne'
      ENNReal.ofReal_ne_top).mp
    rw [← mul_assoc, ← ENNReal.ofReal_mul ha.le, ← ENNReal.ofReal_mul ha.le]
    rw [show a * (half E * v x^2) = v x^2 * (a * half E) by ring,
      ENNReal.ofReal_mul (sq_nonneg _)]
    refine (mul_le_mul_right H _).trans ?_
    rw [← setLIntegral_const, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral (ball x r \ A) _)
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff hA)] with y hy
    have hd := dist_pos.mpr (show x ≠ y from fun he => hy.2 (he ▸ hx))
    have hp : 0 < (Module.finrank ℝ E:ℝ)+α := by positivity
    have hdist : dist x y ^ ((Module.finrank ℝ E:ℝ)+α) ≤ B := by
      unfold B a
      rw [← Real.rpow_natCast, ← Real.rpow_add hr]
      exact Real.rpow_le_rpow hd.le ((dist_comm x y).trans_lt (mem_ball.mp hy.1)).le hp.le
    rw [density,hv y hy.2,sub_zero,← ENNReal.ofReal_mul hB.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm (v x^2)]
    exact mul_le_mul_of_nonneg_right hdist (sq_nonneg _)
  simp [hv x hx]

theorem small_support (hα : 0 < α) (hr : 0 < r)
    (hA : MeasurableSet A) (hA' : volume A ≠ ∞)
    (h : volume.real A ≤ r^Module.finrank ℝ E * half E)
    (hv : ∀ x ∉ A, v x = 0) (hi : Integrable (fun x => v x^2)) :
    ENNReal.ofReal (half E * mass v volume) ≤ ENNReal.ofReal (r^α) * fractional α v volume := by
  have hp := half_pos (E := E)
  rw [ENNReal.ofReal_mul hp.le,mass,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun _ => sq_nonneg _)), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    fractional, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (fun x => (ENNReal.ofReal_mul hp.le).symm.trans_le
    (row_bound hα hr hA hA' h hv x))

end NonLocalLib.Application.B7Levels

/-!
# B7 · A concentration alternative for level sets

A uniform energy estimate on positive truncations prevents nonempty
upper levels of arbitrarily small measure. A refined estimate on
unequal pairs then rules out a positive essential supremum.
-/

namespace NonLocalLib.Application.B7Concentration
open MeasureTheory Set Metric Filter Topology NonLocalLib.Application.B7Levels
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {α c C : ℝ} {u : E → ℝ} {Ω : Set E}

/-- An upper bound from the equation and its refinement near a finite
essential supremum. In the refinement the coefficient tends to zero. -/
structure Estimates (u : E → ℝ) (Ω : Set E) (α c C : ℝ) : Prop where
  measurable : Measurable u
  outside : ∀ᵐ x ∂volume, x ∉ Ω → u x = 0
  finite : volume Ω ≠ ∞
  integrable : ∀ t : ℝ, 0 ≤ t → Integrable (fun x => clip u t x ^ 2)
  coarse : ∀ t : ℝ, 0 ≤ t →
    ENNReal.ofReal c * fractional α (clip u t) volume ≤
      ENNReal.ofReal (C * mass (clip u t) volume)
  fine : ∀ M : ℝ, (∀ᵐ x ∂volume, u x ≤ M) → ∀ t : ℕ → ℝ,
    Tendsto t atTop (𝓝 M) → (∀ n, t n < M) → ∃ B : ℕ → ℝ,
      Tendsto B atTop (𝓝 0) ∧ (∀ n, 0 ≤ B n) ∧ ∀ n, 0 ≤ t n →
        ENNReal.ofReal c * fractional α (clip u (t n)) volume ≤
          ENNReal.ofReal ((M-t n)^2 * B n)

namespace Estimates
variable (h : Estimates u Ω α c C)

include h

omit [Nontrivial E] in
theorem level_bound {t : ℝ} (ht : 0 ≤ t) :
    volume (level u t) ≤ volume Ω := by
  apply measure_mono_ae
  filter_upwards [h.outside] with x hx
  intro ha
  by_contra hb
  exact ((hx hb).trans_le ht).not_gt ha

omit [Nontrivial E] in
theorem level_finite {t : ℝ} (ht : 0 ≤ t) : volume (level u t) ≠ ∞ :=
  ne_top_of_le_ne_top h.finite (h.level_bound ht)

omit [Nontrivial E] in
theorem mass_pos {t : ℝ} (ht : 0 ≤ t) (ha : volume (level u t) ≠ 0) :
    0 < mass (clip u t) volume := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) (h.integrable _ ht)).mpr
  refine lt_of_lt_of_le (pos_iff_ne_zero.mpr ha) (measure_mono ?_)
  intro x hx
  have he := sub_pos.mpr (show t < u x from hx)
  rw [Function.mem_support,clip,max_eq_left he.le]
  positivity

theorem gain {t r B : ℝ} (hα : 0 < α) (hc : 0 < c) (ht : 0 ≤ t) (hr : 0 < r)
    (hA : volume.real (level u t) ≤ r^Module.finrank ℝ E * half E)
    (hB : ENNReal.ofReal c * fractional α (clip u t) volume ≤ ENNReal.ofReal B)
    (hb : 0 ≤ B) :
    c * (half E * mass (clip u t) volume) ≤ r^α * B := by
  have H := small_support hα hr (measurable_level h.measurable _) (h.level_finite ht) hA
    (fun _ hx => clip_zero hx) (h.integrable t ht)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ENNReal.ofReal_mul hc.le,
    ENNReal.ofReal_mul (by positivity : 0 ≤ r^α)]
  refine (mul_le_mul_right H _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_right hB _

theorem lower (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → volume (level u t) ≠ 0 →
      δ ≤ volume.real (level u t) := by
  have hV := half_pos (E := E)
  have ht : Tendsto (fun r : ℝ => r^α * C) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      ((Real.continuousAt_rpow_const (x := (0:ℝ)) (q := α) (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds).mul_const C
  obtain ⟨r,hs,hr⟩ := ((ht.eventually
    (gt_mem_nhds (mul_pos hc hV))).and (eventually_mem_nhdsWithin)).exists
  have hr' : 0 < r := hr
  refine ⟨r^Module.finrank ℝ E * half E,by positivity,fun t ht ha => ?_⟩
  by_contra! hsmall
  have hm := h.mass_pos ht ha
  have h₁ := h.gain hα hc ht hr' hsmall.le (h.coarse _ ht) (mul_nonneg hC hm.le)
  have h₂ : r^α*C < c*half E := hs
  exact (mul_lt_mul_of_pos_right h₂ hm).not_ge (by simpa only [mul_assoc] using h₁)

omit [Nontrivial E] in
theorem bounded (δ : ℝ) (hd : 0 < δ)
    (hδ : ∀ t : ℝ, 0 ≤ t → volume (level u t) ≠ 0 → δ ≤ volume.real (level u t)) :
    BddAbove {t : ℝ | 0 ≤ t ∧ volume (level u t) ≠ 0} := by
  have H : Antitone (fun n : ℕ => level u (n:ℝ)) :=
    fun _ _ hn => monotone_level u (Nat.cast_le.mpr hn)
  have he : (⋂ n : ℕ, level u (n:ℝ)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (u x)
    exact hn.not_ge (show (n:ℝ) < u x from mem_iInter.mp hx n).le
  have hi := tendsto_measure_iInter_atTop
    (μ := volume) (fun n : ℕ => (measurable_level h.measurable (n:ℝ)).nullMeasurableSet)
      H ⟨0,h.level_finite (by norm_num)⟩
  rw [he, measure_empty] at hi
  obtain ⟨n,hn⟩ := (hi.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hd))).exists
  refine ⟨n,fun t ht => ?_⟩
  by_contra! ht'
  have hl := hδ t ht.1 ht.2
  have hu := measureReal_mono (μ := volume) (monotone_level u ht'.le)
    (h.level_finite (by positivity))
  have he' := ENNReal.ofReal_le_ofReal (hl.trans hu)
  rw [ofReal_measureReal (h.level_finite (by positivity))] at he'
  exact hn.not_ge he'

omit h [Nontrivial E] in
theorem weak_upper {M : ℝ}
    (hu : ∀ t : ℝ, M < t → volume (level u t) = 0) :
    ∀ᵐ x ∂volume, u x ≤ M := by
  let a (n : ℕ) := M + 1 / ((n:ℝ)+1)
  have ha (n : ℕ) : ∀ᵐ x ∂volume, u x ≤ a n := by
    rw [ae_iff]
    simpa only [not_le,level] using hu (a n) (by unfold a; exact lt_add_of_pos_right _ (by positivity))
  filter_upwards [ae_all_iff.mpr ha] with x hx
  have ht : Tendsto a atTop (𝓝 M) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := M)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact ge_of_tendsto' ht hx

omit [Nontrivial E] in
theorem floor_bound {t M δ : ℝ} (ht : 0 ≤ t) (ht' : t < M)
    (hδ : δ ≤ volume.real (level u ((M+t)/2))) :
    (M-t)^2 * (δ/4) ≤ mass (clip u t) volume := by
  let a := (M+t)/2
  have ha : 0 ≤ a := by unfold a; linarith
  have hm := measurable_level h.measurable a
  have H : (∫ x, (level u a).indicator (fun _ => ((M-t)/2)^2) x) ≤ mass (clip u t) volume := by
    refine integral_mono ((integrableOn_const (h.level_finite ha)).integrable_indicator hm)
      (h.integrable t ht) (fun x => ?_)
    by_cases hx : x ∈ level u a
    · rw [indicator_of_mem hx]
      have hv : (M+t)/2 < u x := hx
      rw [clip,max_eq_left (by linarith : 0 ≤ u x-t)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [indicator_of_notMem hx]
    exact sq_nonneg _
  rw [integral_indicator hm, setIntegral_const, smul_eq_mul] at H
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right hδ (sq_nonneg ((M-t)/2))]) H

theorem maximum (hα : 0 < α) (hc : 0 < c) (hC : 0 ≤ C) : ∀ᵐ x ∂volume, u x ≤ 0 := by
  obtain ⟨δ,hd,hδ⟩ := h.lower hα hc hC
  by_cases hzero : ∀ t : ℝ, 0 < t → volume (level u t) = 0
  · exact weak_upper hzero
  push Not at hzero
  obtain ⟨a,ha,hne⟩ := hzero
  let S := {t : ℝ | 0 ≤ t ∧ volume (level u t) ≠ 0}
  let M := sSup S
  have ma : a ∈ S := ⟨ha.le,hne⟩
  have hS : BddAbove S := h.bounded δ hd hδ
  have hm : 0 < M := ha.trans_le (le_csSup hS ma)
  have hu : ∀ᵐ x ∂volume, u x ≤ M := by
    refine weak_upper (fun t ht => ?_)
    by_contra H
    exact ht.not_ge (le_csSup hS (show t ∈ S from ⟨hm.le.trans ht.le,H⟩))
  have hsub (b : ℝ) (hb : 0 ≤ b) (hb' : b < M) : δ ≤ volume.real (level u b) := by
    obtain ⟨a',ha',ha''⟩ := exists_lt_of_lt_csSup (s := S) ⟨a,ma⟩ hb'
    exact hδ b hb (fun h0 => ha'.2 (measure_mono_null (monotone_level u ha''.le) h0))
  let t (n : ℕ) := M - 1 / ((n:ℝ)+1)
  have ht (n : ℕ) : t n < M := sub_lt_self _ (by positivity)
  have ht' : Tendsto t atTop (𝓝 M) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := M)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨B,hB,hp,hf⟩ := h.fine M hu t ht' ht
  have hV := half_pos (E := E)
  let R := volume.real Ω / half E + 1
  have hR : 1 ≤ R := le_add_of_nonneg_left (div_nonneg measureReal_nonneg hV.le)
  have hr := zero_lt_one.trans_le hR
  have hbig : volume.real Ω ≤ R^Module.finrank ℝ E * half E := by
    have hn : 1 ≤ Module.finrank ℝ E := Module.finrank_pos
    rw [← div_le_iff₀ hV]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ hR (Nat.ne_of_gt hn))
  have hv (n : ℕ) (hn : 0 ≤ t n) :
      c * half E * (δ/4) ≤ R^α * B n := by
    have hA := (ENNReal.toReal_mono h.finite (h.level_bound hn)).trans hbig
    have hb := h.floor_bound hn (ht n) (hsub ((M+t n)/2) (by linarith) (by linarith [ht n]))
    have h₁ := h.gain hα hc hn hr hA
      (hf n hn) (mul_nonneg (sq_nonneg _) (hp n))
    have h₂ := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hV.le) hc.le).trans h₁
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (sub_pos.mpr (ht n)))
    linarith only [h₂]
  have hlim := ge_of_tendsto (hB.const_mul (R^α))
    ((ht'.eventually (lt_mem_nhds hm)).mono fun n hn => hv n hn.le)
  rw [mul_zero] at hlim
  exact False.elim ((show 0 < c * half E * (δ/4) by positivity).not_ge hlim)

end Estimates

end NonLocalLib.Application.B7Concentration

/-!
# B7 · Level tests on a single bond

Keep the error term only on unequal pairs whose endpoints both
exceed the truncation. This removes all pairs on a top plateau.
-/

namespace NonLocalLib.Application.B7Pair
open NonLocalLib.Application.B7Levels

variable {a k q : ℝ}

private theorem young (hq : 0 < q) (hk : 0 ≤ k) (ha : |a| ≤ (1-4*q)*k) (w v : ℝ) :
    0 ≤ q*k*w^2 + a*w*v + (1/(4*q))*(a/Real.sqrt k)^2*v^2 := by
  have he : a / Real.sqrt k * Real.sqrt k = a := by
    rcases hk.eq_or_lt with he|he
    · have h₀ : a = 0 := abs_nonpos_iff.mp (by simpa [← he] using ha)
      simp [h₀]
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr he).ne'
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*q by positivity)
  calc
    _ ≤ (2*q*Real.sqrt k*w + (a/Real.sqrt k)*v)^2 := sq_nonneg _
    _ = _ := by
      have h₀ : 4*q ≠ 0 := by positivity
      rw [add_mul, mul_right_comm _ (v^2), mul_right_comm _ ((a/Real.sqrt k)^2), one_div_mul_cancel h₀]
      linear_combination 4*q^2*w^2 * Real.sq_sqrt hk + 4*q*w*v * he

def error (a k q t x y : ℝ) := if x = y then 0 else
  (1/(4*q)) * (a/Real.sqrt k)^2 * min (max (x-t) 0) (max (y-t) 0) ^ 2

private theorem ordered (hq : 0 < q) (hk : 0 ≤ k) (ha : |a| ≤ (1-4*q)*k)
    (t : ℝ) {x y : ℝ} (hxy : y ≤ x) :
    let v := max (x-t) 0
    let w := max (y-t) 0
    q*k*(v-w)^2 ≤ (1/2:ℝ)*(k*(x-y)*(v-w)+a*(x-y)*(v+w)) + error a k q t x y := by
  intro v w
  have hk' : 4*q*k ≤ k+a := by linarith only [(abs_le.mp ha).1]
  have hw : 0 ≤ w := le_max_right _ _
  have hv : w ≤ v := max_le_max (sub_le_sub_right hxy _) le_rfl
  have hm : v-w ≤ x-y := by
    unfold v w
    simp only [max_def]
    split_ifs <;> linarith
  have he : error a k q t x y = if x = y then 0 else (1/(4*q))*(a/Real.sqrt k)^2*w^2 := by
    unfold error
    rw [min_eq_right hv]
  rcases hxy.eq_or_lt with h|h
  · subst y
    simp [v,w,error]
  rw [he,ite_eq_right h.ne']
  have h₁ := mul_le_mul_of_nonneg_right hk' (mul_nonneg
    (sub_nonneg.mpr hxy) (sub_nonneg.mpr hv))
  have h₂ := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (mul_nonneg hq.le hk) (sub_nonneg.mpr hv))
  by_cases hwt : t ≤ y
  · have h₃ : v-w = x-y := by
      unfold v w
      rw [max_eq_left (sub_nonneg.mpr (hwt.trans hxy)),max_eq_left (sub_nonneg.mpr hwt)]
      ring
    have H := young hq hk ha (x-y) w
    rw [← h₃] at H h₁ ⊢
    nlinarith only [h₁,H]
  have hz : w = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hwt))
  rw [hz] at h₁ h₂ ⊢
  nlinarith only [h₁,h₂,mul_nonneg (mul_nonneg hq.le hk) (sq_nonneg v)]

theorem estimate (hq : 0 < q) (hk : 0 ≤ k) (ha : |a| ≤ (1-4*q)*k)
    (t x y : ℝ) :
    let v := max (x-t) 0
    let w := max (y-t) 0
    q*k*(v-w)^2 ≤ (1/2:ℝ)*(k*(x-y)*(v-w)+a*(x-y)*(v+w)) + error a k q t x y := by
  rcases le_total y x with h|h
  · exact ordered hq hk ha t h
  have h' := ordered hq hk (a := -a) (by rwa [abs_neg]) t h
  have he : error (-a) k q t y x = error a k q t x y := by
    simp only [error,eq_comm (a := y),min_comm (max (y-t) 0), neg_div,neg_sq]
  dsimp only at h' ⊢
  rw [he] at h'
  linarith only [h']

theorem nonneg (hq : 0 < q) (a k t x y : ℝ) : 0 ≤ error a k q t x y := by
  unfold error
  split <;> positivity

theorem rough (hq : 0 < q) (a k t x y : ℝ) :
    error a k q t x y ≤ (1/(4*q)) * ((a/Real.sqrt k)^2 * max (x-t) 0 ^ 2) := by
  unfold error
  split
  · positivity
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (le_min (le_max_right _ _) (le_max_right _ _)) (min_le_left _ _) _) (by positivity)

end NonLocalLib.Application.B7Pair

/-!
# B7 · The scalar energy space and its admissible truncations

Specialize the closed projected-bond graph to the scalar increment.
The comparison kernel is the symmetric part itself.
-/

namespace NonLocalLib.Application.B7Graph
open MeasureTheory Set Filter Topology NonLocalLib.Application.B7Levels NonLocalLib.Application.B7Cancellation
open NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison NonLocalLib.Application.C7Forms
open scoped ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k a : E × E → ℝ} {α c D q : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

abbrev model (Ω : Set E) (k a : E × E → ℝ) := scalar Ω k a k

/-- Here c absorbs the positive multiplier λα(2−α), D² bounds the
row ratio in (K), and 1−4q is the strict relative bound in (4.1). -/
structure Bounds (Ω : Set E) (k a : E × E → ℝ) (α c D q : ℝ) : Prop where
  finite : volume Ω ≠ ∞
  meas_k : Measurable k
  ma : Measurable a
  nonneg : ∀ z, 0 ≤ k z
  sym : ∀ z, k z.swap = k z
  skew : ∀ z, a z.swap = -a z
  order : 0 < α
  pos : 0 < c
  strict : 0 < q
  bound : ∀ᵐ z ∂ν, |a z| ≤ (1-4*q)*k z
  square : 0 ≤ D
  row : ∀ᵐ x ∂volume, (∫⁻ y, ENNReal.ofReal ((a (x,y) / Real.sqrt (k (x,y)))^2)) ≤
    ENNReal.ofReal (D^2)
  fractional_bound : ∀ v : (model Ω k a).space,
    ENNReal.ofReal c * fractional α ((model Ω k a).state v) volume ≤
      ENNReal.ofReal (‖(model Ω k a).field v‖^2)

theorem norm_mass {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    ‖f‖^2 = mass f μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,mass]
  simp only [Real.inner_apply,sq]

theorem integrable_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    Integrable (fun x => f x^2) μ :=
  (memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)

omit [Nontrivial E] in
theorem state_le (u : (model Ω k a).space) : ‖(model Ω k a).state u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [(model Ω k a).norm_eq u]
  exact le_add_of_nonneg_right (sq_nonneg _)

omit [Nontrivial E] in
theorem field_le (u : (model Ω k a).space) : ‖(model Ω k a).field u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [(model Ω k a).norm_eq u]
  exact le_add_of_nonneg_left (sq_nonneg _)

namespace Bounds

variable (h : Bounds Ω k a α c D q)

omit [Nontrivial E] in
theorem comparison (h : Bounds Ω k a α c D q) : Comparison (model Ω k a) 1 D := by
  refine ⟨zero_le_one,h.square,h.meas_k,h.ma,measurable_const,fun z => ?_,h.nonneg,
    ?_,?_,h.row⟩
  · simp [model,scalar]
  · filter_upwards [h.bound] with z hz
    intro hk
    change k z = 0 at hk
    change a z = 0
    exact abs_nonpos_iff.mp (by simpa [hk] using hz)
  intro u
  let d := model Ω k a
  refine le_trans (b := ENNReal.ofReal (‖d.field u‖^2)) ?_
    (ENNReal.ofReal_le_ofReal (by rw [one_mul]; exact pow_le_pow_left₀ (norm_nonneg _) (field_le u) _))
  rw [norm_mass,mass,ofReal_integral_eq_lintegral_ofReal (integrable_sq _)
    (Eventually.of_forall fun _ => sq_nonneg _)]
  refine le_of_eq (lintegral_congr_ae ?_)
  filter_upwards [d.field_eq u] with z hz
  rw [hz]
  rfl

omit [Nontrivial E] in
theorem truncation (h : Bounds Ω k a α c D q) (u : (model Ω k a).space)
    {t : ℝ} (ht : 0 ≤ t) : ∃ v : (model Ω k a).space,
      ⇑((model Ω k a).state v) =ᵐ[volume] clip ((model Ω k a).state u) t := by
  let d := model Ω k a
  let f := clip (d.state u) t
  have hm : Measurable f := measurable_clip (Lp.stronglyMeasurable _).measurable _
  have hi : MemLp f 2 volume := by
    refine MemLp.of_le (Lp.memLp (d.state u)) hm.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_trans (sub_le_self _ ht) (le_abs_self _)) (abs_nonneg _)
  have hb : Measurable (d.grad k f) := by
    have hk := h.meas_k
    unfold Data.grad Data.inc d model scalar
    fun_prop
  have hg : MemLp (d.grad k f) 2 ν := by
    refine MemLp.of_le (Lp.memLp (d.field u)) hb.aestronglyMeasurable ?_
    filter_upwards [d.field_eq u] with z hz
    rw [hz]
    simp only [d,model,scalar,Data.grad,Data.inc,Real.inner_apply,mul_one,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (clip_diff (d.state u) t z.1 z.2) (abs_nonneg _)
  let v : d.space := ⟨WithLp.toLp 2 (hi.toLp f, hg.toLp (d.grad k f)), by
    constructor
    · change ∀ᵐ x ∂volume, x ∉ Ω → hi.toLp f x = 0
      filter_upwards [hi.coeFn_toLp,d.outside u] with x hx ho
      intro hΩ
      rw [hx]
      exact clip_zero (by simp [level,ho hΩ,ht.not_gt])
    exact hg.coeFn_toLp.trans (d.grad_congr k hi.coeFn_toLp).symm⟩
  exact ⟨v,hi.coeFn_toLp⟩

end Bounds

end NonLocalLib.Application.B7Graph
