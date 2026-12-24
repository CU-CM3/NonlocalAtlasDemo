module

public import NonLocalLib.Application.F7RoundTwoEmbedding
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# F7 · The subcritical fractional Sobolev inequality

Di Nezza, Palatucci and Valdinoci, arXiv:1104.4345v3 (2011), Theorem 6.5.
Use a ball whose volume varies like the critical moment divided by the
pointwise critical power. The resulting bound integrates directly.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F7Critical
open MeasureTheory Filter Topology Set Metric NonLocalLib.Application.F7
open scoped ENNReal

variable {p q n s : ℝ}

private theorem split_power (hp : 0 < p) (hpq : p < q) (a b : ℝ) :
    |a| ^ q ≤ (2:ℝ)^q * (|a| ^ (q-p) * |a-b| ^ p + |b| ^ q) := by
  have hq := hp.trans hpq
  by_cases h : |a| ≤ 2 * |b|
  · have h1 := Real.rpow_le_rpow (abs_nonneg _) h hq.le
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity))
      (by positivity))
  have h2 : |a| ≤ 2 * |a-b| := by
    linarith only [h, show |a| ≤ |a-b| + |b| by simpa using abs_add_le (a-b) b]
  have h3 := Real.rpow_le_rpow (abs_nonneg _) h2 hp.le
  rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at h3
  have h4 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hpq.le
  calc
    |a| ^ q = |a| ^ (q-p) * |a| ^ p := by
      rw [← Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hpq.le) hp.le, sub_add_cancel]
    _ ≤ |a| ^ (q-p) * ((2:ℝ)^q * |a-b| ^ p) :=
      mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h4 (by positivity)))
        (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact (show |a| ^ (q-p) * ((2:ℝ)^q * |a-b| ^ p) =
        (2:ℝ)^q * (|a| ^ (q-p) * |a-b| ^ p) by ring).trans_le
          (le_add_of_nonneg_right (by positivity))

private theorem local_power {d R : ℝ} {a b : ℝ}
    (hp : 0 < p) (hpq : p < q) (he : 0 < n + s*p)
    (hd : 0 ≤ d) (hr : d < R) (hz : d = 0 → a = b) :
    |a|^q ≤ (2:ℝ)^q * ((|a|^(q-p) * R^(n+s*p)) *
      (|a-b|^p / d^(n+s*p)) + |b|^q) := by
  refine (split_power hp hpq a b).trans ?_
  rw [mul_assoc (|a|^(q-p))]
  gcongr
  rcases hd.eq_or_lt with hd|hd
  · simp [hz hd.symm, Real.zero_rpow hp.ne']
  have hd' := Real.rpow_pos_of_pos hd (n+s*p)
  rw [mul_div_assoc', le_div_iff₀ hd', mul_comm (|a-b|^p)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hr.le he.le) (by positivity)

/-- Choose the radius so that the critical value times the ball volume
is twice the profile-independent moment loss. -/
private theorem absorb {a M V B : ℝ}
    (ha : 0 < a) (hm : 0 < M) (hv : 0 < V)
    (hn : 0 < n) (hp : 0 < p) (hs : 0 < s) (hsp : s*p < n)
    (hq : q = n*p/(n-s*p)) (bound : ∀ R : ℝ, 0 < R →
      a^q * (R^n * V) ≤ (2:ℝ)^q * ((a^(q-p) * R^(n+s*p)) * B + M)) :
    a^q ≤ ((2 * 2^q / V)^(1+s*p/n) * M^(s*p/n)) * B := by
  let K := 2 * (2:ℝ)^q / V
  have hk : 0 < K := by unfold K; positivity
  have hq' : q * (s*p/n) = q-p := by
    rw [← mul_div_assoc, div_eq_iff hn.ne']
    linarith only [(eq_div_iff (sub_pos.mpr hsp).ne').mp hq]
  let R := (K*M/a^q)^(1/n)
  have hr : 0 < R := by unfold R; positivity
  have hrn : R^n = K*M / a^q := by
    unfold R
    rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hn.ne', Real.rpow_one]
  have he1 : a^q * (R^n * V) = (2:ℝ)^q * M * 2 := by
    rw [hrn]
    unfold K
    field_simp
  have he2 : a^(q-p) * R^(n+s*p) = (K^(1+s*p/n) * M^(s*p/n)) * M / a^q := by
    rw [Real.rpow_add hr, show s*p = n * (s*p/n) by field_simp, Real.rpow_mul hr.le,
      hrn, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hk.le hm.le,
      ← Real.rpow_mul ha.le, hq', Real.rpow_add hk, Real.rpow_one]
    field_simp
  have h := bound R hr
  rw [he1, he2] at h
  have h2 : 0 < (2:ℝ)^q := by positivity
  have h3 : 2 * M ≤ (K^(1+s*p/n) * M^(s*p/n)) * M / a^q * B + M := by
    apply le_of_mul_le_mul_left _ h2
    linarith only [h]
  change a^q ≤ (K^(1+s*p/n) * M^(s*p/n)) * B
  have h4 : M ≤ (K^(1+s*p/n) * M^(s*p/n)) * M / a^q * B := by linarith only [h3]
  field_simp at h4 ⊢
  exact h4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ}

def dim (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ :=
  Module.finrank ℝ E

def row (f : E → ℝ) (s p : ℝ) (x y : E) :=
  ENNReal.ofReal (|f x - f y| ^ p / dist x y ^ (dim E + s * p))

/-- The p-th power of the whole-space Gagliardo seminorm.
On the diagonal the integrand is assigned zero. -/
def energy (μ : Measure E) (f : E → ℝ) (s p : ℝ) :=
  ∫⁻ x, ∫⁻ y, row f s p x y ∂μ ∂μ

def constant (μ : Measure E) (s p q : ℝ) :=
  (2 * (2:ℝ)^q / μ.real (ball 0 1))^(1+s*p/dim E)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem dim_pos : 0 < dim E := by
  unfold dim
  exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)

omit [Nontrivial E] [BorelSpace E] in
private theorem vol_pos : 0 < μ.real (ball (0 : E) 1) := by
  let _ := FiniteDimensional.proper ℝ E
  exact ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne

private theorem point (hs : 0 < s) (hp : 0 < p) (hsp : s*p < dim E)
    (hq : q = dim E * p / (dim E - s*p)) (hpq : p < q)
    (hf : Measurable f) (hM : lpMoment μ f q ≠ ∞) (hM' : lpMoment μ f q ≠ 0)
    (x : E) :
    ENNReal.ofReal |f x| ^ q ≤
      ENNReal.ofReal (constant μ s p q * (lpMoment μ f q).toReal^(s*p/dim E)) *
        ∫⁻ y, row f s p x y ∂μ := by
  have hq' := hp.trans hpq
  rcases (abs_nonneg (f x)).eq_or_lt with hx|hx
  · simp [← hx, ENNReal.zero_rpow_of_pos hq']
  have hv : 0 < μ.real (ball (0 : E) 1) := vol_pos
  have hm := ENNReal.toReal_pos hM' hM
  have hc : 0 < constant μ s p q := by unfold constant; positivity
  let B := ∫⁻ y, row f s p x y ∂μ
  change ENNReal.ofReal |f x| ^ q ≤ _ * B
  by_cases ht : B = ∞
  · have hne : ENNReal.ofReal (constant μ s p q * (lpMoment μ f q).toReal^(s*p/dim E)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [ht, ENNReal.mul_top hne]
    exact le_top
  rw [ENNReal.ofReal_rpow_of_pos hx, ← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_mul
    (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)]
  refine absorb hx hm hv dim_pos hp hs hsp hq fun R hR => ?_
  let c := |f x| ^ (q-p) * R ^ (dim E+s*p)
  have hdim : 0 < dim E := dim_pos
  let _ := FiniteDimensional.proper ℝ E
  have he : ENNReal.ofReal (|f x| ^ q * (R ^ dim E * μ.real (ball 0 1))) ≤
      ENNReal.ofReal ((2:ℝ)^q * (c * B.toReal + (lpMoment μ f q).toReal)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne, dim, Real.rpow_natCast,
      ← μ.addHaar_ball x hR.le, ← setLIntegral_const, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (by unfold c; positivity) ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (by unfold c; positivity), ENNReal.ofReal_toReal ht, ENNReal.ofReal_toReal hM]
    let u := fun y => ENNReal.ofReal |f y| ^ q
    have hu : Measurable u := by unfold u; fun_prop
    have hle : (∫⁻ y in ball x R, ENNReal.ofReal ((2:ℝ)^q) *
        (ENNReal.ofReal c * row f s p x y + u y) ∂μ) ≤
        ENNReal.ofReal ((2:ℝ)^q) * (ENNReal.ofReal c * B + lpMoment μ f q) := by
      refine (setLIntegral_le_lintegral _ _).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ hu,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact le_rfl
    refine le_trans (setLIntegral_mono' measurableSet_ball ?_) hle
    intro y hy
    have hxy : dist x y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have ha := local_power hp hpq (show 0 < dim E + s*p by positivity)
      dist_nonneg hxy (a := f x) (b := f y) (fun h => congrArg f (dist_eq_zero.mp h))
    unfold row u c
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ha
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he

private theorem finite_bound (hs : 0 < s) (hp : 0 < p) (hsp : s*p < dim E)
    (hq : q = dim E * p / (dim E - s*p)) (hpq : p < q)
    (hf : Measurable f) (hM : lpMoment μ f q ≠ ∞) :
    lpMoment μ f q ^ (p/q) ≤ ENNReal.ofReal (constant μ s p q) * energy μ f s p := by
  have hdim : 0 < dim E := dim_pos
  have hp' := hp.trans hpq
  have hv : 0 < μ.real (ball (0 : E) 1) := vol_pos
  have hc : 0 < constant μ s p q := by unfold constant; positivity
  by_cases hz : lpMoment μ f q = 0
  · rw [hz, ENNReal.zero_rpow_of_pos (by positivity)]
    exact bot_le
  have he := lintegral_mono (μ := μ) (point hs hp hsp hq hpq hf hM hz)
  have hσ : 0 < s*p/dim E := by positivity
  have hfin := ENNReal.rpow_ne_top_of_nonneg hσ.le hM
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc.le,
    ENNReal.toReal_rpow, ENNReal.ofReal_toReal hfin] at he
  have hsum : p/q + s*p/dim E = 1 := by
    rw [hq, div_div_eq_mul_div]
    field_simp
    ring
  apply (ENNReal.mul_le_mul_iff_left
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hz) hσ.le).ne' hfin).mp
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) hσ.le, hsum, ENNReal.rpow_one, mul_right_comm]
  exact he

def cut (f : E → ℝ) (N : ℕ) (x : E) := min |f x| (N : ℝ)

omit [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem cut_difference (N : ℕ) (x y : E) :
    |cut f N x - cut f N y| ≤ |f x - f y| := by
  refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub _ _)
  unfold cut
  have h₁ := le_abs_self (|f x| - |f y|)
  have h₂ := neg_le_abs (|f x| - |f y|)
  rw [abs_le]
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

omit [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem cut_abs (N : ℕ) (x : E) :
    |cut f N x| = min |f x| (N : ℝ) :=
  abs_of_nonneg (le_min (abs_nonneg _) (Nat.cast_nonneg _))

omit [FiniteDimensional ℝ E] [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem cut_energy (hp : 0 < p) (N : ℕ) : energy μ (cut f N) s p ≤ energy μ f s p := by
  refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (cut_difference N x y) hp.le) (by positivity)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem cut_finite (hp : 0 < p) (hpq : p < q)
    (hf : HasCompactSupport f ∨ lpMoment μ f p ≠ ∞) (N : ℕ) :
    lpMoment μ (cut f N) q ≠ ∞ := by
  have hq := hp.trans hpq
  rcases hf with hc|hu
  · let K := ENNReal.ofReal (N : ℝ) ^ q
    have hle : lpMoment μ (cut f N) q ≤
        ∫⁻ x, (tsupport f).indicator (fun _ => K) x ∂μ := by
      refine lintegral_mono fun x => ?_
      rw [cut_abs]
      by_cases hx : x ∈ tsupport f
      · rw [indicator_of_mem hx]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_right _ _)) hq.le
      have hfx : f x = 0 := by
        by_contra hn
        exact hx (subset_tsupport f hn)
      simp [hfx, ENNReal.zero_rpow_of_pos hq]
    rw [lintegral_indicator_const hc.isCompact.measurableSet] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hq.le ENNReal.ofReal_ne_top) hc.isCompact.measure_lt_top.ne) hle
  let K := ENNReal.ofReal (N : ℝ) ^ (q-p)
  have hk : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hk hu)
  rw [lpMoment, lpMoment, ← lintegral_const_mul' _ _ hk]
  refine lintegral_mono fun x => ?_
  rw [cut_abs, show q = q-p+p by ring, ENNReal.rpow_add_of_nonneg _ _ (by linarith) hp.le]
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_right _ _)) (by linarith))
    (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (min_le_left _ _)) hp.le)

/-- Truncation gives the endpoint without any initial critical moment bound.
The estimate also holds directly for arbitrary Lp inputs on the entire space. -/
theorem critical (hs : 0 < s) (hp : 0 < p) (hsp : s*p < dim E)
    (hq : q = dim E * p / (dim E - s*p)) (hf : Measurable f)
    (hf' : HasCompactSupport f ∨ lpMoment μ f p ≠ ∞) :
    lpMoment μ f q ^ (p/q) ≤ ENNReal.ofReal (constant μ s p q) * energy μ f s p := by
  have hpq : p < q := by
    rw [hq, lt_div_iff₀ (sub_pos.mpr hsp)]
    nlinarith only [mul_pos hp (mul_pos hs hp)]
  have hq' := hp.trans hpq
  let u := fun N x => ENNReal.ofReal |cut f N x| ^ q
  have hu (N : ℕ) : Measurable (u N) := by unfold u cut; fun_prop
  have hm : Monotone u := by
    intro i j hij x
    simp only [u, cut_abs]
    exact ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hij))) hq'.le
  have he : lpMoment μ f q ≤ ⨆ N, lpMoment μ (cut f N) q := by
    unfold lpMoment
    rw [← lintegral_iSup hu hm]
    refine lintegral_mono fun x => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt |f x|
    refine le_iSup_of_le N ?_
    simp only [u, cut_abs, min_eq_left hN.le, le_refl]
  let A := ENNReal.ofReal (constant μ s p q) * energy μ f s p
  have ht : 0 < p/q := by positivity
  have hb : lpMoment μ f q ≤ A^(p/q)⁻¹ := by
    apply he.trans
    refine iSup_le fun N => ?_
    apply (ENNReal.rpow_le_rpow_iff ht).mp
    rw [ENNReal.rpow_inv_rpow ht.ne']
    have hc : Measurable (cut f N) := by unfold cut; fun_prop
    exact (finite_bound hs hp hsp hq hpq hc (cut_finite hp hpq hf' N)).trans
      (mul_le_mul_right (cut_energy hp N) _)
  simpa only [ENNReal.rpow_inv_rpow ht.ne', A] using ENNReal.rpow_le_rpow hb ht.le

-- claim: F7-result-5@1
/-- Theorem 6.5. A positive constant in (6.21) controls compactly
supported measurable inputs, even with infinite energy. The second
bound is the q-th moment formulation of the continuous embedding,
for every exponent from p through the critical endpoint r. -/
theorem embedding (μ : Measure E) [μ.IsAddHaarMeasure]
    (hs : 0 < s) (hp : 1 ≤ p) (hsp : s*p < dim E)
    {r : ℝ} (hr : r = dim E * p / (dim E - s*p)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → ℝ, Measurable f →
      (HasCompactSupport f → lpMoment μ f r ^ (p/r) ≤ ENNReal.ofReal C * energy μ f s p) ∧
      (lpMoment μ f p ≠ ∞ → ∀ q : ℝ, p ≤ q → q ≤ r →
        lpMoment μ f q ≤ ((1 + ENNReal.ofReal C) * (lpMoment μ f p + energy μ f s p))^(q/p)) := by
  have hp' := zero_lt_one.trans_le hp
  have hv : 0 < μ.real (ball (0 : E) 1) := vol_pos
  let C := constant μ s p r
  have hc : 0 < C := by unfold C constant; positivity
  refine ⟨C, hc, fun f hf => ⟨fun h => critical hs hp' hsp hr hf (.inl h), ?_⟩⟩
  intro h q hpq hqr
  let M := (1 + ENNReal.ofReal C) * (lpMoment μ f p + energy μ f s p)
  have hb : lpMoment μ f p ≤ M := by
    unfold M
    simpa only [one_mul] using mul_le_mul' (show (1:ℝ≥0∞) ≤ 1 + ENNReal.ofReal C from
      le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right (show 0 ≤ energy μ f s p from bot_le)
        (a := lpMoment μ f p))
  have hc' : lpMoment μ f r ^ (p/r) ≤ M := by
    refine (critical hs hp' hsp hr hf (.inr h)).trans ?_
    exact mul_le_mul' (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_left bot_le)
  have he (t : ℝ) : (M^(p⁻¹))^t = M^(t/p) := by rw [← ENNReal.rpow_mul, div_eq_inv_mul]
  change lpMoment μ f q ≤ M^(q/p)
  rw [← he q]
  refine subcriticalEmbedding μ hf hp hpq hqr _ ?_ ?_
  · simpa only [he, div_self hp'.ne', ENNReal.rpow_one] using hb
  have hr' := hp'.trans_le (hpq.trans hqr)
  apply (ENNReal.rpow_le_rpow_iff (show 0 < p/r by positivity)).mp
  rw [he, ← ENNReal.rpow_mul, div_mul_div_cancel₀ hp'.ne', div_self hr'.ne', ENNReal.rpow_one]
  exact hc'

#print axioms embedding

end NonLocalLib.Application.F7Critical
