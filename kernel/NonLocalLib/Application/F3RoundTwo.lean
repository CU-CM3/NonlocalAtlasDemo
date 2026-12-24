module

public import NonLocalLib.Application.F3
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Topology Set Metric NonLocalLib.Kernel.Frequency
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Application.F3

-- claim: F3-t5-7@1
/-- Theorem 5.7, thick-cone branch in Proposition 5.4, p. 17.
Homogeneity carries nonpositivity near e to the far end of every parallel
ray. Convexity along the ray then forces u to decrease in direction e.
Obtaining this neighborhood from the weighted normal derivative, the
eigenvalue comparison and the polynomial alternative remain separate. -/
theorem coneMonotonicity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) {e : E} {k : ℝ}
    (hu : ∀ c : ℝ, 0 < c → ∀ x, u (c • x) = c^k * u x)
    (he : ∀ᶠ x in 𝓝 e, u x ≤ 0)
    (hc : ∀ x, ConvexOn ℝ univ (fun t : ℝ => u (x + t • e))) (x : E)
    {t : ℝ} (ht : 0 ≤ t) : u (x + t • e) ≤ u x := by
  have hlim : Tendsto (fun a : ℝ => a⁻¹ • x + e) atTop (𝓝 e) := by
    have ht : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (ht.smul_const x).add_const e
  have htop : Tendsto (fun a : ℝ => (1-t/a)*u x) atTop (𝓝 (u x)) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_const_nhds (x:=t) |>.div_atTop tendsto_id)).mul_const (u x)
  apply ge_of_tendsto htop
  filter_upwards [hlim.eventually he,eventually_gt_atTop t] with a ha hat
  have ha' := ht.trans_lt hat
  have hfar : u (x+a • e) ≤ 0 := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg ha'.le k) ha
    rw [← hu a ha',smul_add,smul_inv_smul₀ ha'.ne'] at hh
    exact hh
  have hw : 0 ≤ 1-t/a := sub_nonneg.mpr ((div_le_one ha').mpr hat.le)
  have hw' := div_nonneg ht ha'.le
  have h := (hc x).2 (mem_univ (0:ℝ)) (mem_univ a) hw hw' (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,zero_smul,add_zero,div_mul_cancel₀ t ha'.ne'] at h
  exact h.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hw' hfar))

-- claim: F3-t6-7@1
/-- Theorem 6.7 via the frequency integration of Lemma 6.6, p. 25.
With d = n+a and μ the lower frequency d + 2(1+s), obtain the sharp
surface power by subtracting an exact primitive from the logarithm of the
floored surface mass. This version assumes differentiability of that
logarithm, including contacts. The frequency dichotomy and conversion of
the surface bound to pointwise growth are separate obligations. -/
theorem surfaceGrowth {H : ℝ → ℝ} {d C μ : ℝ} (hc : 0 ≤ C) (hm : 0 ≤ μ)
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, ∃ w, HasDerivAt
      (fun r => Real.log (envelope d 4 H r)) w t ∧ μ ≤ (t + C*t^2)*w)
    {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) :
    H r ≤ max (H 1) 1 * (1+C)^μ * r^μ := by
  let A := envelope d 4 H
  let G := fun x => Real.log (A x) - μ*(Real.log x - Real.log (1+C*x))
  have hmono : MonotoneOn G (Ioc 0 1) := by
    apply increasing (convex_Ioc _ _)
    intro t ht
    obtain ⟨w,hw,hw'⟩ := hd t ht
    have ht' := ht.1
    have h1 : 0 < 1+C*t := by positivity
    have h2 := (((hasDerivAt_id' t).const_mul C).const_add 1).log h1.ne'
    refine ⟨_,hw.sub ((((hasDerivAt_id' t).log ht'.ne').sub h2).const_mul μ),?_⟩
    have hp : 0 < t + C*t^2 := by positivity
    apply sub_nonneg.mpr
    rw [show μ * (1/t - C*1/(1+C*t)) = μ/(t+C*t^2) by field_simp; ring]
    exact (div_le_iff₀ hp).mpr (by linarith)
  have hp : ∀ t : ℝ, 0 < t → 0 < A t :=
    fun t ht => lt_of_lt_of_le (Real.rpow_pos_of_pos ht _) (le_max_right _ _)
  have h := hmono hr (right_mem_Ioc.mpr zero_lt_one) hr.2
  have h1 : 0 < 1+C := by positivity
  have hr' := hr.1
  have hlog : 0 ≤ Real.log (1+C*r) := Real.log_nonneg (by nlinarith)
  have h0 := mul_nonneg hm hlog
  have ha : A 1 = max (H 1) 1 := by simp [A,envelope]
  apply (le_max_left (H r) (r^(d+4))).trans
  change A r ≤ _
  rw [← ha,← Real.log_le_log_iff (hp r hr') (by have := hp 1 zero_lt_one; positivity),
    Real.log_mul (by have := hp 1 zero_lt_one; positivity) (by positivity),
    Real.log_mul (hp 1 zero_lt_one).ne' (by positivity),Real.log_rpow h1,
    Real.log_rpow hr']
  unfold G at h
  rw [Real.log_one,mul_one] at h
  linarith

#print axioms coneMonotonicity
#print axioms surfaceGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {R L C α : ℝ}

-- claim: F3-t7-1@1
/-- Theorem 7.1, p. 27. On a cylinder, nonnegative tangential cone
derivatives along segments imply that the positive set lies exactly above
a Lipschitz graph. The cylinder has contact on its bottom and positivity
on its top. Obtaining the cone inequalities from the blowup and Lemma 7.2
remains the PDE part of the argument. -/
theorem coneGraph (u : E → ℝ → ℝ) (hr : 0 < R) (hl : 0 ≤ L)
    (hc : ∀ x ∈ D, Continuous (u x))
    (hbottom : ∀ x ∈ D, u x (-R) ≤ 0) (htop : ∀ x ∈ D, 0 < u x R)
    (hder : ∀ x ∈ D, ∀ y ∈ D, ∀ a ∈ Icc (-R) R, ∀ b ∈ Icc (-R) R,
      L * dist x y ≤ b - a → ∀ t ∈ Icc (0:ℝ) 1, ∃ w,
      HasDerivAt (fun q : ℝ => u (x + q • (y-x)) (a + q*(b-a))) w t ∧ 0 ≤ w) :
    ∃ g : E → ℝ, (∀ x ∈ D, g x ∈ Ico (-R) R ∧
      ∀ z ∈ Icc (-R) R, 0 < u x z ↔ g x < z) ∧
      ∀ x ∈ D, ∀ y ∈ D, |g x - g y| ≤ L * dist x y := by
  have move (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D)
      (a : ℝ) (ha : a ∈ Icc (-R) R) (b : ℝ) (hb : b ∈ Icc (-R) R)
      (hab : L*dist x y ≤ b-a) : u x a ≤ u y b := by
    have hh := increasing (convex_Icc _ _) (hder x hx y hy a ha b hb hab)
    simpa using hh (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  let S := fun x => Icc (-R) R ∩ {z | u x z ≤ 0}
  let g := fun x => sSup (S x)
  have hne (x : E) (hx : x ∈ D) : (S x).Nonempty :=
    ⟨-R,left_mem_Icc.mpr (by linarith),hbottom x hx⟩
  have hb (x : E) : BddAbove (S x) := ⟨R,fun _ hz => hz.1.2⟩
  have hm (x : E) (hx : x ∈ D) : g x ∈ Icc (-R) R ∧ u x (g x) ≤ 0 :=
    (isClosed_Icc.inter (isClosed_le (hc x hx) continuous_const)).csSup_mem
      (hne x hx) (hb x)
  have hLip (x : E) (hx : x ∈ D) (y : E) (hy : y ∈ D) :
      g x - g y ≤ L * dist x y := by
    have hx' := hm x hx
    by_contra! h
    have hd : 0 ≤ L*dist x y := mul_nonneg hl dist_nonneg
    have ha : g x - L * dist x y ∈ Icc (-R) R :=
      ⟨by linarith [(hm y hy).1.1],by linarith [hx'.1.2]⟩
    have hmove := move y hy x hx _ ha _ hx'.1 (by rw [dist_comm]; linarith)
    have : g x - L * dist x y ≤ g y := le_csSup (hb y) ⟨ha,hmove.trans hx'.2⟩
    linarith
  refine ⟨g,?_,?_⟩
  · intro x hx
    obtain ⟨hg,hg'⟩ := hm x hx
    have hlt : g x < R := hg.2.lt_of_ne (by
      intro h
      rw [h] at hg'
      exact (htop x hx).not_ge hg')
    refine ⟨⟨hg.1,hlt⟩,?_⟩
    intro z hz
    constructor
    · intro hp
      by_contra! he
      have hn := move x hx x hx z hz (g x) hg (by simp [he])
      exact hp.not_ge (hn.trans hg')
    · intro h
      exact lt_of_not_ge fun hu => h.not_ge (le_csSup (hb x) ⟨hz,hu⟩)
  · intro x hx y hy
    exact abs_sub_le_iff.mpr ⟨hLip x hx y hy,by rw [dist_comm];exact hLip y hy x hx⟩

#print axioms coneGraph

-- claim: F3-t7-7@1
/-- Theorem 7.7, p. 32. The derivatives of positive level graphs are
given by a common Hölder field P (the signed derivative quotient).
Uniform convergence of the graphs then gives uniform convergence of the
derivatives, differentiability of the free boundary and a quantitative
Hölder bound on its derivative. Construction of the level graphs and the
boundary Harnack estimate for the quotient are additional inputs. -/
theorem graphRegularity (hD : IsOpen D) (ha : 0 < α) (hL : 0 ≤ L)
    (f : ℕ → E → ℝ) (g : E → ℝ) (P : E → ℝ → (E →L[ℝ] ℝ))
    (hlim : TendstoUniformlyOn f g atTop D)
    (hlip : ∀ x ∈ D, ∀ y ∈ D, dist (g x) (g y) ≤ L * dist x y)
    (hgrad : ∀ n, ∀ x ∈ D, HasFDerivAt (f n) (P x (f n x)) x)
    (hC : 0 ≤ C)
    (hP : ∀ x ∈ D, ∀ y ∈ D, ∀ a b,
      dist (P x a) (P y b) ≤ C * (dist x y + dist a b)^α) :
    (∀ x ∈ D, HasFDerivAt g (P x (g x)) x) ∧
    ∀ x ∈ D, ∀ y ∈ D,
      dist (fderiv ℝ g x) (fderiv ℝ g y) ≤ C*(1+L)^α * dist x y^α := by
  have hu : TendstoUniformlyOn (fun n x => P x (f n x)) (fun x => P x (g x)) atTop D := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h : Continuous (fun t : ℝ => C*t^α) :=
      continuous_const.mul (Real.continuous_rpow_const ha.le)
    have hv : Tendsto (fun t : ℝ => C*t^α) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using (h.continuousAt (x:=0)).tendsto
    obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (hv.eventually (gt_mem_nhds hε))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with n hn
    intro x hx
    apply lt_of_le_of_lt (hP x hx x hx (g x) (f n x))
    rw [dist_self,zero_add]
    exact hd (by simpa using hn x hx)
  have h := fun x (hx : x ∈ D) => hasFDerivAt_of_tendstoUniformlyOn hD hu hgrad
    (fun _ hy => hlim.tendsto_at hy) hx
  refine ⟨h,?_⟩
  intro x hx y hy
  rw [(h x hx).fderiv,(h y hy).fderiv,mul_assoc,
    ← Real.mul_rpow (by positivity) dist_nonneg,add_mul,one_mul]
  exact (hP x hx y hy _ _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_right (hlip x hx y hy) _) ha.le) hC)

#print axioms graphRegularity

end NonLocalLib.Application.F3
