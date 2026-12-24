module

public import NonLocalLib.Application.T2Quadrature
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# T2 · Conservative and consistent flux

Du, Huang and LeFloch, arXiv:1611.08726v1 (2016), (3.2)–(3.6)
and Lemma 3.1(i), PDF pp. 8–9.
https://arxiv.org/pdf/1611.08726v1

For each pair interaction, distribute the flux to all crossed interfaces.
The discrete divergence then telescopes on any finite cell interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Quadrature.Mesh

variable (m : Mesh) (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ)

def crossed (k : ℕ) (i : ℤ) :=
  ∑ l ∈ Finset.range k, g (u (i - l)) (u (i - l + k))

def interface (i : ℤ) :=
  m.h * ∑ j ∈ Finset.range m.count, m.weight j * crossed g u (j+1) i

lemma crossed_sub (k : ℕ) (i : ℤ) :
    crossed g u k i - crossed g u k (i-1) =
      g (u i) (u (i+k)) - g (u (i-k)) (u i) := by
  let f := fun l : ℕ => g (u (i-l)) (u (i-l+k))
  have back : crossed g u k (i-1) = ∑ l ∈ Finset.range k, f (l+1) := by
    apply Finset.sum_congr rfl
    intro l _
    simp only [f, Nat.cast_add, Nat.cast_one]
    rw [show i - 1 - (l:ℤ) = i - (l + (1:ℤ)) by ring]
  have front : crossed g u k i = ∑ l ∈ Finset.range k, f l := rfl
  rw [front, back, ← Finset.sum_sub_distrib, Finset.sum_range_sub']
  simp [f]

theorem conservative (i : ℤ) :
    m.forward g u i = u i - m.τ / m.h *
      (m.interface g u i - m.interface g u (i-1)) := by
  rw [forward, interface, interface, ← mul_sub, ← Finset.sum_sub_distrib,
    ← mul_assoc, div_mul_cancel₀ _ m.spacing.ne']
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_sub, crossed_sub, Nat.cast_add, Nat.cast_one]

theorem consistent (f : ℝ → ℝ) (h : ∀ c, g c c = f c) (c : ℝ) (i : ℤ) :
    m.interface g (fun _ => c) i = f c := by
  calc
    _ = m.h * (∑ j ∈ Finset.range m.count, ((j:ℝ)+1) * m.weight j) * f c := by
      rw [interface, mul_assoc, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [crossed, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := by rw [m.normalized, one_mul]

/-- Exact mass balance for the cells b + 1 through b + n, including
their two boundary interfaces, without a decay hypothesis at infinity. -/
theorem balance (b : ℤ) (n : ℕ) :
    m.h * (∑ j ∈ Finset.range n,
      (m.forward g u (b+j+1) - u (b+j+1))) =
    m.τ * (m.interface g u b - m.interface g u (b+n)) := by
  let F := fun j : ℕ => m.interface g u (b+j)
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ Finset.range n, m.τ * (F j - F (j+1)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [m.conservative, F, Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right]
      have hh := m.spacing
      field_simp
      ring
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      simp [F]

#print axioms conservative
#print axioms consistent
#print axioms balance

end NonLocalLib.Application.T2.Quadrature.Mesh
