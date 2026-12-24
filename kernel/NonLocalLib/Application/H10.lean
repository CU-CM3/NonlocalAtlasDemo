module

public import NonLocalLib.Kernel.ComplementaryWeights
public import NonLocalLib.Kernel.L1Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H10: independent model of the nonpositive-coefficient estimate

Source of the modeled conclusion: the Atlas statement for Theorem 3.2,
nonpositive branch of (3.13), with locator PDF p. 12.
The requested arXiv:1803.09879v3 (2018) is indexed by SHA-256
f0290be49fbf7331822580a339fb6ead4e76adf0b290ab313962ce0136bf7ede.
The PDF currently served at https://arxiv.org/pdf/1803.09879v3 has SHA-256
4b410c968831038bd61e9cc3ca7c802b00df3ba8022c2d52b753fd89606a8afe.
It was consulted only as a separate comparison copy. This file does not
certify any statement against the unavailable archived bytes.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H10
open NonLocalLib.Kernel NonLocalLib.Kernel.MemoryStep NonLocalLib.Kernel.L1Formula
open NonLocalLib.Kernel.ComplementaryWeights Finset Real

variable {n : ℕ} {α θ πA : ℝ} {t v g lam : ℕ → ℝ} {A : ℕ → ℕ → ℝ}

def blend (θ : ℝ) (v : ℕ → ℝ) (k : ℕ) := (1-θ) * v (k+1) + θ * v k

def largest (α : ℝ) (t g : ℕ → ℝ) (hn : 0 < n) : ℝ :=
  (range n).sup' ⟨0, mem_range.mpr hn⟩ (fun j => (t (j+1)) ^ α * g (j+1))

theorem gain_eq (ha : α < 1) : gain α = Gamma (1-α) := by
  rw [gain, show 2-α = 1-α+1 by ring, Gamma_add_one (sub_pos.mpr ha).ne']
  exact mul_div_cancel_left₀ _ (sub_pos.mpr ha).ne'

theorem column_estimate {p : ℕ → ℝ}
    (ha : 0 < α) (ha' : α < 1) (hπ : 0 < πA) (hn : 0 < n)
    (ht : ∀ i j, i < j → j ≤ n → t i < t j) (ht0 : t 0 = 0) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ j < n, weight α t (j+1) 0 ≤ πA * A (j+1) 0)
    (hp : Row A n p) :
    (∑ j ∈ range n, p j * g (j+1)) ≤ πA * Gamma (1-α) * largest α t g hn := by
  let G := largest α t g hn
  have hm (j : ℕ) (hj : j ∈ range n) : (t (j+1)) ^ α * g (j+1) ≤ G :=
    le_sup' (f := fun i => (t (i+1)) ^ α * g (i+1)) hj
  have hb (j : ℕ) (hj : j ∈ range n) : g (j+1) ≤
      (πA * gain α * G) * A (j+1) 0 := by
    have hj' := mem_range.mp hj
    have htj : 0 < t (j+1) := ht0 ▸ ht 0 _ (Nat.succ_pos j) hj'
    have hL := (oldest ha ha' (fun i k h h' => ht i k h (h'.trans hj')) ht0
      (Nat.succ_pos j)).trans (hA j hj')
    have hga := gain_pos ha'
    have htp := rpow_pos_of_pos htj α
    have hgp := mul_nonneg htp.le (hg (j+1))
    have hl := (div_pos (rpow_pos_of_pos htj (-α)) hga).trans_le hL
    have hA0 := pos_of_mul_pos_right hl hπ.le
    calc
      _ = ((t (j+1)) ^ (-α) / gain α) * gain α * ((t (j+1)) ^ α * g (j+1)) := by
        rw [rpow_neg htj.le]
        field_simp
      _ ≤ (πA * A (j+1) 0) * gain α * G :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL hga.le) (hm j hj) hgp
          (mul_nonneg (mul_nonneg hπ.le hA0.le) hga.le)
      _ = _ := by ring
  have hc := hp.column 0 hn
  simp only [Nat.zero_le, ite_true] at hc
  rw [← gain_eq ha']
  calc
    _ ≤ ∑ j ∈ range n, p j * ((πA * gain α * G) * A (j+1) 0) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hb j hj) (hp.nonneg j)
    _ = (πA * gain α * G) * ∑ j ∈ range n, p j * A (j+1) 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hc, mul_one]

-- claim: H10-t3-2@1
/-- Independent model of the Atlas-recorded nonpositive branch only.
The archived PDF hash could not be matched. For nonnegative values
and forcing, nonpositive coefficients, a convex interpolation and
monotone time rows with a positive leading weight and an L1 lower bound
at the oldest interval, the linear inequality yields both inequalities
in the recorded (3.13). The complementary row is constructed in Lean.
No growing-coefficient or Mittag-Leffler estimate is claimed. -/
theorem nonpositive (ha : 0 < α) (ha' : α < 1) (hπ : 0 < πA) (hn : 0 < n)
    (ht : ∀ i j, i < j → j ≤ n → t i < t j) (ht0 : t 0 = 0)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hv : ∀ j, 0 ≤ v j) (hg : ∀ j, 0 ≤ g j)
    (hl : ∀ j, lam j ≤ 0)
    (hd : ∀ i < n, 0 < A (i+1) i)
    (hm : ∀ i < n, ∀ j < i, A (i+1) j ≤ A (i+1) (j+1))
    (hA : ∀ j < n, weight α t (j+1) 0 ≤ πA * A (j+1) 0)
    (he : ∀ j < n, difference (A (j+1)) v (j+1) ≤
      (∑ k ∈ range (j+1), lam (j-k) * blend θ v k) + g (j+1)) :
    ∃ p, Row A n p ∧ v n ≤ v 0 + (∑ j ∈ range n, p j * g (j+1)) ∧
      v 0 + (∑ j ∈ range n, p j * g (j+1)) ≤ v 0 + πA * Gamma (1-α) * largest α t g hn := by
  obtain ⟨p, hp⟩ := exists_row A n hd hm
  refine ⟨p, hp, hp.compare v g ?_, add_le_add le_rfl
    (column_estimate ha ha' hπ hn ht ht0 hg hA hp)⟩
  intro j hj
  refine (he j hj).trans (add_le_of_nonpos_left (sum_nonpos fun k _ => ?_))
  exact mul_nonpos_of_nonpos_of_nonneg (hl _)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ') (hv _)) (mul_nonneg hθ (hv _)))

#print axioms nonpositive

end NonLocalLib.Application.H10
