module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E6 · Strict positivity from the time-integrated jump equation

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1,
Theorem 9.1, PDF p. 30. This version assumes spatial continuity,
continuity of the powered time slices, the scaling comparison (9.1)
and a pointwise integrated regularization of the jump equation.
The latter is a separate hypothesis on the representative. The
proof needs no pointwise time derivative or conservation of mass.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Persistent
open MeasureTheory Filter Set Real
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {u : ℝ → X → ℝ} {K : ℕ → X → X → ℝ} {m a b t : ℝ}

def average (u : ℝ → X → ℝ) (m a b : ℝ) (x : X) :=
  ∫ s in a..b, u s x ^ m

def flux (u : ℝ → X → ℝ) (m a b : ℝ) (K : ℕ → X → X → ℝ) (n : ℕ) (x y : X) :=
  K n x y * (average u m a b y - average u m a b x)

structure Solution (μ : Measure X) (u : ℝ → X → ℝ) (m : ℝ) (K : ℕ → X → X → ℝ) : Prop where
  exponent : 0 < m
  positive : ∀ s > 0, ∀ x, 0 ≤ u s x
  space : ∀ s > 0, Continuous (u s)
  time : ∀ a b, 0 < a → a < b → ∀ x, ContinuousOn (fun s => u s x ^ m) (Icc a b)
  continuous : ∀ a b, 0 < a → a < b → Continuous (average u m a b)
  scale : ∀ k : ℝ, 1 ≤ k → ∀ s > 0, ∀ x, u s x ≤ k * u (k^(m-1)*s) x
  lower : ∀ x, Continuous (K 0 x)
  strict : ∀ x y, 0 < K 0 x y
  growth : ∀ n x y, K 0 x y ≤ K n x y
  finite : ∀ a b, 0 < a → a < b → ∀ n x, Integrable (flux u m a b K n x) μ
  equation : ∀ a b, 0 < a → a < b → ∀ x,
    Tendsto (fun n => ∫ y, flux u m a b K n x y ∂μ) atTop (𝓝 (u b x - u a x))

variable (h : Solution μ u m K)
include h

theorem propagation {s : ℝ} (hs : 0 < s) (ht : 0 < t) (hm : m ≠ 1)
    (hk : 1 ≤ (t / s) ^ (m - 1)⁻¹) (x : X) (hz : u t x = 0) : u s x = 0 := by
  have hu := h.scale _ hk s hs x
  rw [rpow_inv_rpow (div_pos ht hs).le (sub_ne_zero.mpr hm),div_mul_cancel₀ _ hs.ne',
    hz,mul_zero] at hu
  exact le_antisymm hu (h.positive _ hs x)

theorem interval (ht : 0 < t) (hm : m ≠ 1) (x : X) (hz : u t x = 0) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ t ∈ Icc a b ∧ ∀ s ∈ Icc a b, u s x = 0 := by
  rcases lt_or_gt_of_ne hm with hr|hr
  · have hh := lt_add_of_pos_right t zero_lt_one
    refine ⟨t,t+1,ht,hh,left_mem_Icc.mpr hh.le,?_⟩
    intro s hs
    have hp := ht.trans_le hs.1
    exact propagation h hp ht hm (one_le_rpow_of_pos_of_le_one_of_nonpos (div_pos ht hp)
      ((div_le_one hp).mpr hs.1) (inv_nonpos.mpr (sub_nonpos.mpr hr.le))) x hz
  · have ha := half_pos ht
    have hh := half_lt_self ht
    refine ⟨t/2,t,ha,hh,right_mem_Icc.mpr hh.le,?_⟩
    intro s hs
    have hp := ha.trans_le hs.1
    exact propagation h hp ht hm (one_le_rpow ((one_le_div hp).mpr hs.2)
      (inv_nonneg.mpr (sub_nonneg.mpr hr.le))) x hz

theorem positive [μ.IsOpenPosMeasure] (hm : m ≠ 1) (ht : 0 < t)
    (z : X) (hz : 0 < u t z) (x : X) : 0 < u t x := by
  refine lt_of_le_of_ne (h.positive _ ht x) ?_
  intro hx
  obtain ⟨a,b,ha,hab,ht',h₀⟩ := interval h ht hm x hx.symm
  have hv (y : X) : 0 ≤ average u m a b y := by
    rw [average,intervalIntegral.integral_of_le hab.le]
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact rpow_nonneg (h.positive _ (ha.trans hs.1) _) _
  have hp : 0 < average u m a b z := by
    refine intervalIntegral.integral_pos hab (h.time _ _ ha hab z)
      (fun s hs => rpow_nonneg (h.positive _ (ha.trans hs.1) _) _) ?_
    exact ⟨t,ht',rpow_pos_of_pos hz _⟩
  have he : average u m a b x = 0 := by
    rw [average,intervalIntegral.integral_of_le hab.le]
    calc
      _ = ∫ _s in Ioc a b, (0:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro s hs
        dsimp
        rw [h₀ s ⟨hs.1.le,hs.2⟩,zero_rpow h.exponent.ne']
      _ = 0 := by simp
  have hc : Continuous (flux u m a b K 0 x) :=
    (h.lower x).mul ((h.continuous _ _ ha hab).sub continuous_const)
  have hn (y : X) : 0 ≤ flux u m a b K 0 x y := by
    rw [flux,he,sub_zero]
    exact mul_nonneg (h.strict x y).le (hv y)
  have hnz : flux u m a b K 0 x z ≠ 0 := by
    rw [flux,he,sub_zero]
    exact (mul_pos (h.strict x z) hp).ne'
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hc (h.finite _ _ ha hab 0 x) hn hnz
  have htend := h.equation _ _ ha hab x
  rw [h₀ _ (right_mem_Icc.mpr hab.le),h₀ _ (left_mem_Icc.mpr hab.le),sub_zero] at htend
  apply hpos.not_ge
  apply ge_of_tendsto htend
  filter_upwards with n
  apply integral_mono (h.finite _ _ ha hab 0 x) (h.finite _ _ ha hab n x)
  intro y
  rw [flux,flux,he,sub_zero]
  exact mul_le_mul_of_nonneg_right (h.growth n x y) (hv y)

-- claim: E6-t9-1@2
/-- For each time separately, including times after extinction.
The nonlinear branch uses only comparisons with scaled data. -/
theorem dichotomy [μ.IsOpenPosMeasure] (hm : m ≠ 1) (ht : 0 < t) :
    (∀ x, u t x = 0) ∨
      ∀ S : Set X, IsCompact S → ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c ≤ u t x := by
  by_cases he : ∀ x, u t x = 0
  · exact Or.inl he
  obtain ⟨z,hz⟩ := not_forall.mp he
  have hh := positive h hm ht z (lt_of_le_of_ne (h.positive t ht z) (Ne.symm hz))
  right
  intro S hS
  rcases S.eq_empty_or_nonempty with hs|hs
  · exact ⟨1,one_pos,by simp [hs]⟩
  obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hs (h.space t ht).continuousOn
  exact ⟨u t x,hh x,fun _ hy => hmin hy⟩

#print axioms dichotomy

end NonLocalLib.Application.E6Persistent
