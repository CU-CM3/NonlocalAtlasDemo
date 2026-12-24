module

public import NonLocalLib.Application.T2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T2 · The exact quadrature of a one-sided kernel

Du, Huang and LeFloch, arXiv:1611.08726v1 (2016), equations (2.1)
and (3.2)–(3.7), PDF pp. 4 and 8.
https://arxiv.org/pdf/1611.08726v1

The final bin includes the remaining kernel mass only when the floor
of the horizon-to-spacing ratio is positive. For a smaller horizon
the first bin is integrated over its full length using zero extension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Quadrature
open MeasureTheory Set NonLocalLib.Kernel.ConservativeStep
open scoped ENNReal

/-- Input (2.1) and positive grid increments. -/
structure Mesh where
  h : ℝ
  δ : ℝ
  τ : ℝ
  spacing : 0 < h
  horizon : 0 < δ
  time : 0 < τ
  ω : ℝ → ℝ
  nonneg : 0 ≤ ω
  support : Function.support ω ⊆ Icc 0 δ
  unit : (∫ x in (0:ℝ)..δ, ω x) = 1

namespace Mesh
variable (m : Mesh)

lemma integrable : Integrable m.ω volume := by
  apply (integrableOn_iff_integrable_of_support_subset m.support).mp
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le m.horizon.le).mp
  by_contra hn
  exact one_ne_zero (m.unit.symm.trans (intervalIntegral.integral_undef hn))

def measure : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (m.ω x))

lemma measure_mass {a b : ℝ} (hab : a ≤ b) :
    m.measure.real (Ioc a b) = ∫ x in a..b, m.ω x := by
  have hi : Integrable m.ω (volume.restrict (Ioc a b)) := m.integrable.integrableOn
  rw [intervalIntegral.integral_of_le hab, Measure.real, measure,
    withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall m.nonneg),
    ENNReal.toReal_ofReal (integral_nonneg m.nonneg)]

def grid : Grid where
  h := m.h
  δ := m.δ
  τ := m.τ
  spacing := m.spacing
  horizon := m.horizon
  time := m.time.le
  ω := m.measure
  finite := isFiniteMeasure_withDensity_ofReal m.integrable.2
  unit := (m.measure_mass m.horizon.le).trans m.unit

def r := ⌊m.δ / m.h⌋₊
def count := max m.r 1

/-- Formula (3.2) with k = j + 1. -/
def weight (j : ℕ) : ℝ :=
  (∫ x in ((j:ℝ) * m.h)..(((j:ℝ)+1)*m.h), m.ω x) / (((j:ℝ)+1)*m.h) +
  if j + 1 = m.r then
    (∫ x in ((m.r:ℝ)*m.h)..m.δ, m.ω x) / ((m.count:ℝ)*m.h)
  else 0

lemma cumulative (j : ℕ) : m.grid.cumulative j =
    ∫ x in (0:ℝ)..(if j < m.count then (j:ℝ) * m.h else m.δ), m.ω x := by
  apply m.measure_mass
  split
  · exact mul_nonneg (Nat.cast_nonneg _) m.spacing.le
  · exact m.horizon.le

lemma no_mass_after {b : ℝ} (hb : m.δ ≤ b) :
    (∫ x in m.δ..b, m.ω x) = 0 := by
  rw [← intervalIntegral.integral_zero (a := m.δ) (b := b) (μ := volume)]
  apply intervalIntegral.integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x hx
  rw [uIoc_of_le hb] at hx
  by_contra hn
  exact (m.support (show x ∈ Function.support m.ω from hn)).2.not_gt hx.1

lemma cumulative_sub {j : ℕ} (hj : j < m.count) :
    m.grid.cumulative (j+1) - m.grid.cumulative j =
      ∫ x in ((j:ℝ)*m.h)..(if j+1 < m.count then ((j:ℝ)+1)*m.h else m.δ), m.ω x := by
  rw [m.cumulative, m.cumulative, ite_eq_left hj, Nat.cast_add, Nat.cast_one,
    sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals
      m.integrable.intervalIntegrable m.integrable.intervalIntegrable]

/-- Reconcile (3.2) with the positive measure stencil, including r = 0,
the last partial cell and the case of an exact multiple of h. -/
theorem weight_eq {j : ℕ} (hj : j < m.count) : m.grid.weight j = m.weight j := by
  rw [Grid.weight, m.cumulative_sub hj, show m.grid.h = m.h from rfl, weight]
  by_cases hr : m.r = 0
  · have hc : m.count = 1 := by simp [count, hr]
    have hz : j = 0 := Nat.lt_one_iff.mp (hc ▸ hj)
    have hs : m.δ < m.h := (div_lt_one m.spacing).mp (Nat.floor_eq_zero.mp hr)
    have he := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := m.δ) (c := m.h) m.integrable.intervalIntegrable
      m.integrable.intervalIntegrable
    rw [m.no_mass_after hs.le, add_zero] at he
    simp [hc, hr, hz, he]
  · have hc : m.count = m.r := max_eq_left (Nat.one_le_iff_ne_zero.mpr hr)
    rw [hc] at hj ⊢
    rcases (Nat.succ_le_of_lt hj).eq_or_lt with he | hlt
    · rw [ite_eq_right (not_lt.mpr he.ge), ite_eq_left he, ← he, Nat.cast_succ,
        ← add_div, intervalIntegral.integral_add_adjacent_intervals
          m.integrable.intervalIntegrable m.integrable.intervalIntegrable]
    · rw [ite_eq_left hlt, ite_eq_right hlt.ne, add_zero]

def forward (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i - m.τ * ∑ j ∈ Finset.range m.count, m.weight j *
    (g (u i) (u (i + ((j:ℤ)+1))) - g (u (i - ((j:ℤ)+1))) (u i))

lemma forward_eq (g : ℝ → ℝ → ℝ) :
    m.forward g = m.grid.stencil.step g := by
  funext u i
  rw [forward, Stencil.step, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  dsimp only [Grid.stencil]
  rw [m.weight_eq (Finset.mem_range.mp hj), mul_assoc]
  rfl

theorem normalized : m.h * (∑ j ∈ Finset.range m.count,
    ((j:ℝ)+1) * m.weight j) = 1 := by
  refine Eq.trans ?_ m.grid.normalized
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [m.weight_eq (Finset.mem_range.mp hj)]

-- claim: T2-result-3@1
/-- Equations (3.2)–(3.7) on the full integer grid. The formula and the
nearest-neighbor reduction hold for every flux and every current state. -/
theorem discreteScheme (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) :
    (∀ j < m.count, 0 ≤ m.weight j) ∧
    m.h * (∑ j ∈ Finset.range m.count, ((j:ℝ)+1) * m.weight j) = 1 ∧
    (m.forward g u i - u i) / m.τ +
      (∑ j ∈ Finset.range m.count, m.weight j *
        (g (u i) (u (i + ((j:ℤ)+1))) - g (u (i - ((j:ℤ)+1))) (u i))) = 0 ∧
    (m.δ < m.h → m.forward g u i =
      u i - m.τ / m.h * (g (u i) (u (i+1)) - g (u (i-1)) (u i))) := by
  refine ⟨fun j hj => ?_,m.normalized,?_,?_⟩
  · rw [← m.weight_eq hj]
    exact m.grid.weight_nonneg j (Finset.mem_range.mpr hj)
  · have ht := m.time
    rw [forward]
    field_simp
    ring
  · rw [m.forward_eq]
    exact (reduction m.grid g u i).2

#print axioms weight_eq
#print axioms discreteScheme

end Mesh
end NonLocalLib.Application.T2.Quadrature
