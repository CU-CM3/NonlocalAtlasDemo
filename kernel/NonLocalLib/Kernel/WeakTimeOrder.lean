module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-!
# From a distributional time inequality to pointwise order

A smooth nonnegative test is built by accumulating one nonnegative
unit bump and then subtracting a later unit bump. Its derivative
compares the two local averages. This works for any continuous
real observation, including an integral norm of an entropy error.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff
namespace NonLocalLib.Kernel.WeakTimeOrder

/-- The continuous function may be extended arbitrarily outside
the interval. The test and its derivative vanish there. -/
def Dissipative (T : ℝ) (E : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    tsupport φ ⊆ Ioo 0 T → (∀ x, 0 ≤ φ x) →
    0 ≤ ∫ x, deriv φ x * E x

def past (f : ℝ → ℝ) (x : ℝ) := ∫ y in Iic x, f y

theorem past_deriv {f : ℝ → ℝ} (hc : Continuous f) (hi : Integrable f) (x : ℝ) :
    HasDerivAt (past f) (f x) x := by
  have eq : past f = fun t => (∫ y in (0:ℝ)..t, f y) + past f 0 := by
    funext t
    exact (sub_eq_iff_eq_add.mp
      (intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn))
  rw [eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter volume _) hc.continuousAt).add_const _

theorem past_smooth {f : ℝ → ℝ} (hc : ContDiff ℝ ∞ f) (hi : Integrable f) :
    ContDiff ℝ ∞ (past f) ∧ deriv (past f) = f := by
  have h := past_deriv hc.continuous hi
  have e : deriv (past f) = f := funext fun t => (h t).deriv
  exact ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun x => (h x).differentiableAt, by rw [e]; exact hc⟩,e⟩

structure Pulse (a b : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  support : Function.support f ⊆ Ioo a b
  pos : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1

namespace Pulse
variable {a b c d T x : ℝ}

def make (h : a < b) : Pulse a b := by
  let g : ContDiffBump ((a+b)/2) := ⟨(b-a)/4,(b-a)/2,by linarith,by linarith⟩
  refine ⟨g.normed volume,g.contDiff_normed,?_,g.nonneg_normed,g.integral_normed⟩
  rw [g.support_normed_eq,Real.ball_eq_Ioo]
  dsimp [g]
  exact Ioo_subset_Ioo (by linarith) (by linarith)

variable (p : Pulse a b) (q : Pulse c d)

theorem compact : HasCompactSupport p.f :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (p.support.trans Ioo_subset_Icc_self)

theorem integrable : Integrable p.f :=
  p.smooth.continuous.integrable_of_hasCompactSupport p.compact

theorem below (hx : x ≤ a) : past p.f x = 0 := by
  unfold past
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  by_contra hn
  exact not_lt.mpr (le_trans hy hx) (p.support hn).1

theorem above (hx : b ≤ x) : past p.f x = 1 := by
  unfold past
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,p.mass]
  intro y hy
  by_contra hn
  exact hy ((p.support hn).2.le.trans hx)

theorem between (x : ℝ) : past p.f x ∈ Icc (0:ℝ) 1 :=
  ⟨setIntegral_nonneg measurableSet_Iic (fun y _ => p.pos y),
    (setIntegral_le_integral p.integrable (Eventually.of_forall p.pos)).trans_eq p.mass⟩

theorem against {E : ℝ → ℝ} (hc : Continuous E) :
    Integrable (fun t => p.f t * E t) :=
  (p.smooth.continuous.mul hc).integrable_of_hasCompactSupport p.compact.mul_right

theorem compare {E : ℝ → ℝ} (hc : Continuous E) (he : Dissipative T E)
    (ha : 0 < a) (hab : a < b) (gap : b ≤ c) (hcd : c < d) (hd : d < T) :
    (∫ x, q.f x * E x) ≤ ∫ x, p.f x * E x := by
  let φ : ℝ → ℝ := fun t => past p.f t - past q.f t
  have sub : Function.support φ ⊆ Icc a d := by
    intro x hx
    change φ x ≠ 0 at hx
    constructor
    · by_contra! h
      exact hx (sub_eq_zero.mpr ((p.below h.le).trans (q.below (by linarith)).symm))
    · by_contra! h
      exact hx (sub_eq_zero.mpr ((p.above (by linarith)).trans (q.above h.le).symm))
  have nonneg : ∀ x, 0 ≤ φ x := by
    intro x
    apply sub_nonneg.mpr
    rcases le_total x c with h|h
    · rw [q.below h]
      exact (p.between x).1
    · rw [p.above (gap.trans h)]
      exact (q.between x).2
  obtain ⟨hp,_⟩ := past_smooth p.smooth p.integrable
  obtain ⟨hq,_⟩ := past_smooth q.smooth q.integrable
  have z := he φ (hp.sub hq)
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc sub)
    ((closure_minimal sub isClosed_Icc).trans (Icc_subset_Ioo ha hd)) nonneg
  have der : ∀ t, deriv φ t = p.f t - q.f t := fun t =>
    ((past_deriv p.smooth.continuous p.integrable t).sub
      (past_deriv q.smooth.continuous q.integrable t)).deriv
  simp_rw [der,sub_mul] at z
  rw [integral_sub (p.against hc) (q.against hc)] at z
  exact sub_nonneg.mp z

theorem average_le {E : ℝ → ℝ} (hc : Continuous E)
    (m : ℝ) (hm : ∀ x ∈ Ioo a b, E x ≤ m) :
    (∫ x, p.f x * E x) ≤ m := by
  have h : ∀ x, p.f x * E x ≤ p.f x * m := by
    intro x
    by_cases hx : p.f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hm x (p.support hx)) (p.pos x)
  exact (integral_mono (p.against hc) (p.integrable.mul_const _) h).trans_eq
    (by rw [integral_mul_const,p.mass,one_mul])

theorem le_average {E : ℝ → ℝ} (hc : Continuous E)
    (m : ℝ) (hm : ∀ x ∈ Ioo a b, m ≤ E x) :
    m ≤ ∫ x, p.f x * E x := by
  have h : ∀ x, p.f x * m ≤ p.f x * E x := by
    intro x
    by_cases hx : p.f x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hm x (p.support hx)) (p.pos x)
  exact le_trans (le_of_eq (by rw [integral_mul_const,p.mass,one_mul] :
      m = ∫ x, p.f x * m)) (integral_mono (p.integrable.mul_const _) (p.against hc) h)

end Pulse

/-- The inequality for smooth interior tests controls any two times,
including the initial and terminal traces by continuity. -/
theorem antitone {E : ℝ → ℝ} {T : ℝ} (hc : Continuous E) (he : Dissipative T E) :
    AntitoneOn E (Icc 0 T) := by
  intro s hs t ht st
  by_contra! h
  have hst : s < t := st.lt_of_ne (by rintro rfl; exact (lt_irrefl _ h))
  obtain ⟨m,hm,hm'⟩ := exists_between h
  obtain ⟨n,hn,hn'⟩ := exists_between hm'
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hc (continuous_const (y := m))) s hm
  obtain ⟨z,hz,hz'⟩ := Metric.isOpen_iff.mp
    (isOpen_lt (continuous_const (y := n)) hc) t hn'
  rw [Real.ball_eq_Ioo] at hr' hz'
  obtain ⟨b,hb,hb'⟩ := exists_between
    (lt_min (show s < s+r by linarith) hst)
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨c,hc₁,hc₂⟩ := exists_between
    (max_lt (show b < t from (lt_min_iff.mp hb').2) (show t-z < t by linarith))
  obtain ⟨d,hd,hd'⟩ := exists_between hc₂
  have p := Pulse.make ha'
  have q := Pulse.make hd
  have hp := p.average_le hc m (fun x hx =>
    (show E x < m from hr' (show x ∈ Ioo (s-r) (s+r) from
      ⟨by linarith [hx.1],hx.2.trans (lt_min_iff.mp hb').1⟩)).le)
  have hq := q.le_average hc n (fun x hx =>
    (show n < E x from hz' (show x ∈ Ioo (t-z) (t+z) from
      ⟨(max_lt_iff.mp hc₁).2.trans hx.1,by linarith [hx.2]⟩)).le)
  have hcomp := p.compare q hc he (hs.1.trans_lt ha) ha'
    (max_lt_iff.mp hc₁).1.le hd (hd'.trans_le ht.2)
  exact hn.not_ge (hq.trans (hcomp.trans hp))

#print axioms antitone
end NonLocalLib.Kernel.WeakTimeOrder
