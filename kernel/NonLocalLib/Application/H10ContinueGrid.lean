module

public import NonLocalLib.Application.H10ContinueCells
public import NonLocalLib.Application.H10Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H10 · Comparison with a complementary row on an arbitrary finite mesh

Liao, McLean and Zhang, arXiv:1803.09879v3, pp. 4–9.
In row n+1 the coefficient indexed by k acts on the increment from
time k to k+1. This reverses the lag indexing of A and P in the paper.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10Continue
open MeasureTheory Real Finset
open NonLocalLib.Kernel MemoryStep ComplementaryWeights L1Formula CaputoCell

/-- The nonuniform time mesh and assumptions A1–A3. The lower bound
uses the L1 cell weight of (2.3). The identity with the integral in A2
is proved by `normalized_mass` with unit increment. -/
structure Grid (α πA ρ : ℝ) (t : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (N : ℕ) : Prop where
  order : 0 < α
  subunit : α < 1
  factor : 0 < πA
  initial : t 0 = 0
  increasing : ∀ i j, i < j → j ≤ N → t i < t j
  pos : ∀ n < N, ∀ k ≤ n, 0 < A (n+1) k
  mono : ∀ n < N, ∀ k ≤ n, ∀ i < k, A (n+1) i ≤ A (n+1) k
  lower : ∀ n < N, ∀ k ≤ n, weight α t (n+1) k ≤ πA * A (n+1) k
  ratio : ∀ k, k+1 < N → t (k+1)-t k ≤ ρ * (t (k+2)-t (k+1))

variable {α β πA ρ Λ : ℝ} {t p : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {N n j k : ℕ}

/-- The displayed lower bound in A2 is equivalent to the closed
weight bound in the Grid record, including the terminal interval. -/
theorem lower_iff (ha : α < 1) (hπ : 0 < πA) (ht : t k < t (k+1)) :
    weight α t j k ≤ πA * A j k ↔
      1 / (πA * (t (k+1)-t k)) *
        (∫ s in t k..t (k+1), density (1-α) (t j - s)) ≤ A j k := by
  have he : (∫ s in t k..t (k+1), density (1-α) (t j - s)) =
      (∫ s in t k..t (k+1), kernel α (t j) s) / Gamma (1-α) := by
    unfold density kernel
    rw [show (1:ℝ)-α-1 = -α by ring, intervalIntegral.integral_div]
  have hw := normalized_mass (j := j) ha ht 1
  rw [mul_one] at hw
  have hlen := sub_pos.mpr ht
  have hG := Gamma_pos_of_pos (sub_pos.mpr ha)
  have hx : 1 / (πA * (t (k+1)-t k)) *
      (∫ s in t k..t (k+1), density (1-α) (t j - s)) = weight α t j k / πA := by
    rw [he, ← hw]
    field_simp
  rw [hx, div_le_iff₀ hπ, mul_comm (A j k)]

theorem Grid.node_mono (h : Grid α πA ρ t A N) (hkj : k ≤ j) (hj : j ≤ N) :
    t k ≤ t j := by
  rcases hkj.eq_or_lt with heq | hlt
  · rw [heq]
  · exact (h.increasing k j hlt hj).le

theorem Grid.node_nonneg (h : Grid α πA ρ t A N) (hj : j ≤ N) : 0 ≤ t j := by
  rw [← h.initial]
  exact h.node_mono (Nat.zero_le _) hj

theorem Grid.complements (h : Grid α πA ρ t A N) :
    ∃ P : ℕ → ℕ → ℝ, ∀ n ≤ N, Row A n (P n) := by
  have one (n : ℕ) : ∃ p, n ≤ N → Row A n p := by
    by_cases hn : n ≤ N
    · obtain ⟨p,hp⟩ := exists_row A n (fun i hi => h.pos _ (hi.trans_le hn) i le_rfl)
        (fun i hi j hj => h.mono _ (hi.trans_le hn) (j+1) hj j (Nat.lt_succ_self _))
      exact ⟨p, fun _ => hp⟩
    · exact ⟨fun _ => 0, fun ha => (hn ha).elim⟩
  choose P hP using one
  exact ⟨P,hP⟩

/-- The time-step condition of Theorem 3.1 controls the diagonal
entry of every complementary row. -/
theorem Grid.small (h : Grid α πA ρ t A N) (hn : n < N) (hp : Row A (n+1) p)
    (hs : (t (n+1)-t n)^α * 2 * πA * Gamma (2-α) * Λ ≤ 1) :
    Λ * p n ≤ 1/2 := by
  have ht := sub_pos.mpr (h.increasing n (n+1) (Nat.lt_succ_self _) hn)
  have hG := Gamma_pos_of_pos (show 0 < 2-α by linarith [h.subunit])
  have htα := rpow_pos_of_pos ht α
  have hw : weight α t (n+1) n = 1 / ((t (n+1)-t n)^α * Gamma (2-α)) := by
    rw [weight, sub_self, zero_rpow (sub_pos.mpr h.subunit).ne', sub_zero, rpow_sub ht, rpow_one]
    field_simp
  have ha := h.lower n hn n le_rfl
  rw [hw, div_le_iff₀ (mul_pos htα hG)] at ha
  have hb : 2 * Λ ≤ A (n+1) n := by
    apply (mul_le_mul_iff_left₀ (mul_pos h.factor (mul_pos htα hG))).mp
    linarith only [ha, hs]
  have hc := hp.column n (Nat.lt_succ_self _)
  rw [sum_range_succ, sum_eq_zero (fun i hi => by
    rw [ite_eq_right (not_le.mpr (mem_range.mp hi)), mul_zero]), zero_add, ite_eq_left le_rfl] at hc
  linarith only [hc, mul_le_mul_of_nonneg_right hb (hp.nonneg n)]

/-- Use the original grid values for decreasing derivatives and the
next node for increasing ones. The latter sequence stops at n. -/
def sample (β : ℝ) (t : ℕ → ℝ) (n i : ℕ) :=
  if β ≤ 1 then power β (t i) else power β (t (min (i+1) n))

theorem Grid.sample_mono (h : Grid α πA ρ t A N) (hn : n ≤ N) (hβ : 0 < β)
    (hkj : k ≤ j) (hj : j ≤ n) :
    sample β t n k ≤ sample β t n j := by
  unfold sample
  split
  · exact power_mono hβ.le (h.node_nonneg (hkj.trans (hj.trans hn)))
      (h.node_mono hkj (hj.trans hn))
  · exact power_mono hβ.le (h.node_nonneg (le_trans (min_le_right _ _) hn))
      (h.node_mono (min_le_min_right _ (Nat.succ_le_succ hkj)) (le_trans (min_le_right _ _) hn))

/-- The continuous derivative of a power at node j+1 is bounded by
the discrete derivative of its sampled values. Only j < n is needed. -/
theorem Grid.row_compare (h : Grid α πA ρ t A N) (hn : n < N) (hj : j < n) (hβ : 0 < β) :
    power (β-α) (t (j+1)) ≤ max 1 ρ * πA *
      difference (A (j+1)) (sample β t (n+1)) (j+1) := by
  have ht : 0 < t (j+1) := by
    rw [← h.initial]
    exact h.increasing 0 _ (Nat.succ_pos j) (by omega)
  have hi (i : ℕ) (hi : i < j+1) :
      IntervalIntegrable (fun s => kernel α (t (j+1)) s * density β s) volume (t i) (t (i+1)) :=
    cell_integrable h.subunit hβ ht (h.node_nonneg (by omega))
      (h.node_mono (Nat.le_succ _) (by omega)) (h.node_mono (by omega) (by omega))
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [h.initial] at he
  rw [← caputo_power h.subunit hβ ht, caputo, ← he, sum_div, difference, mul_sum]
  apply sum_le_sum
  intro i his
  have haj := hj.trans hn
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp his)
  have ha := h.node_nonneg (show i ≤ N by omega)
  have hab := h.increasing i (i+1) (Nat.lt_succ_self _) (by omega)
  have hb := h.node_mono (Nat.succ_le_succ hij) (show j+1 ≤ N by omega)
  have hw := h.lower j haj i hij
  have hc := (Gamma_pos_of_pos (sub_pos.mpr h.subunit)).le
  have hmul := mul_nonneg h.factor.le (h.pos j haj i hij).le
  by_cases hdec : β ≤ 1
  · have hδ := sub_nonneg.mpr (power_mono hβ.le ha hab.le)
    have he₁ := div_le_div_of_nonneg_right (cell_decreasing h.order h.subunit hβ hdec ha hab hb) hc
    rw [normalized_mass h.subunit hab] at he₁
    simp only [sample, hdec, ite_true]
    exact he₁.trans ((mul_le_mul_of_nonneg_right hw hδ).trans (by
      linarith only [le_mul_of_one_le_left (mul_nonneg hmul hδ) (le_max_left (1:ℝ) ρ)]))
  · have hbc := h.increasing (i+1) (i+2) (Nat.lt_succ_self _) (by omega)
    have hr := h.ratio i (by omega)
    have hρ := pos_of_mul_pos_left ((sub_pos.mpr hab).trans_le hr) (sub_pos.mpr hbc).le
    have hδ := sub_nonneg.mpr (power_mono hβ.le (ha.trans hab.le) hbc.le)
    have he₁ := div_le_div_of_nonneg_right
      (cell_increasing h.subunit (le_of_not_ge hdec) ha hab hb hbc hr) hc
    rw [← mul_div_assoc, normalized_mass h.subunit hab] at he₁
    simp only [sample, hdec, ite_false, min_eq_left (show i+1 ≤ n+1 by omega),
      min_eq_left (show i+1+1 ≤ n+1 by omega)]
    exact he₁.trans ((mul_le_mul_of_nonneg_right hw (mul_nonneg hρ.le hδ)).trans (by
      linarith only [mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) ρ) (mul_nonneg hmul hδ)]))

/-- Lemma 2.2 for the unbounded family of positive real powers used
in the proof of Lemma 2.3. No derivative at the initial node is needed. -/
theorem Grid.power_estimate (h : Grid α πA ρ t A N) (hn : n < N)
    (hp : Row A (n+1) p) (hβ : 0 < β) :
    (∑ j ∈ range n, p j * power (β-α) (t (j+1))) ≤ max 1 ρ * πA * power β (t (n+1)) := by
  let u := sample β t (n+1)
  let C := max 1 ρ * πA
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_left _ _)) h.factor.le
  have hlast : 0 ≤ p n * difference (A (n+1)) u (n+1) := by
    refine mul_nonneg (hp.nonneg _) (sum_nonneg (fun i hi => ?_))
    have hle := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_nonneg (h.pos _ hn _ hle).le (sub_nonneg.mpr
      (h.sample_mono hn hβ (Nat.le_succ _) (Nat.succ_le_succ hle)))
  have he := hp.recover u
  rw [sum_range_succ] at he
  have h₀ : 0 ≤ u 0 := by
    unfold u sample
    split
    · exact power_nonneg hβ.le (h.node_nonneg (Nat.zero_le _))
    · exact power_nonneg hβ.le (h.node_nonneg ((min_le_right _ _).trans hn))
  have hend : u (n+1) = power β (t (n+1)) := by
    simp [u, sample]
  calc
    _ ≤ ∑ j ∈ range n, p j * (C * difference (A (j+1)) u (j+1)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (h.row_compare hn (mem_range.mp hj) hβ) (hp.nonneg _)
    _ = C * ∑ j ∈ range n, p j * difference (A (j+1)) u (j+1) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ C * power β (t (n+1)) := mul_le_mul_of_nonneg_left (by
      rw [hend] at he
      linarith only [he, hlast, h₀]) hC

#print axioms Grid.power_estimate

end NonLocalLib.Application.H10Continue
