module

public import NonLocalLib.Application.H8CompleteProblem
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Spatial comparison independent of final time

Stynes, O'Riordan and Gracia (2017), Notation on printed p. 1059,
(3.1)–(3.5) on pp. 1063–1064. A stationary quadratic barrier
handles the spatial residual without a factor of T^α. A separate
allowance covers residuals controlled by the oldest memory weight.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep
open NonLocalLib.Application.H8 Real

variable {M N : ℕ} {α L p R Q : ℝ} {c : ℝ → ℝ} {t : ℕ → ℝ}
  {u v : ℕ → Sites M → ℝ}

/-- Steady Dirichlet profile scaled by the forcing bound R. -/
def barrier (R p L : ℝ) (_ : ℕ) (i : Sites M) : ℝ :=
  R * (point (L/M) i * (L - point (L/M) i)) / (2*p)

theorem barrier_nonneg (hR : 0 ≤ R) (hp : 0 < p) (hL : 0 < L) (hM : 0 < M)
    (n : ℕ) (i : Sites M) : 0 ≤ barrier R p L n i := by
  obtain ⟨hx, hx'⟩ := position hM hL i
  have := sub_nonneg.mpr hx'
  unfold barrier
  positivity

theorem barrier_le (hR : 0 ≤ R) (hp : 0 < p) (n : ℕ) (i : Sites M) :
    barrier R p L n i ≤ R * (L^2 / (8*p)) := by
  unfold barrier
  have e : R * (L^2 / (8*p)) = R*(L^2/4)/(2*p) := by ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ hR
  linarith [sq_nonneg (point (L/M) i - L/2)]

/-- The time term vanishes exactly and the discrete Laplacian of
the quadratic profile contributes precisely R. -/
theorem barrier_forcing (hR : 0 ≤ R) (hp : 0 < p) (hL : 0 < L) (hM : 0 < M)
    (hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i))
    (n : ℕ) {i : Sites M} (hi : i ∈ inside M) :
    R ≤ lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j))
        (barrier R p L) n i := by
  have hz : difference (weight α t n) (fun k => barrier R p L k i) n = 0 := by
    simp [difference, barrier]
  have hd : -(p/(L/M)^2) * (barrier R p L n (left i) -
      2*barrier R p L n i + barrier R p L n (right i)) = R := by
    unfold barrier
    rw [(neighbors hi).1, (neighbors hi).2]
    field_simp
    ring
  rw [lineOp, hz, zero_sub, ← neg_mul, hd]
  exact le_add_of_nonneg_right
    (mul_nonneg (hc i) (barrier_nonneg hR hp hL hM n i))

/-- One-sided comparison. The residual may be the sum of a
uniform forcing R and Q times the oldest L1 weight. -/
theorem upper_with_barrier (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : StrictMono t) (hp : 0 < p) (hL : 0 < L) (hM : 0 < M)
    (hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i)) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (h0 : ∀ i, u 0 i = v 0 i)
    (hb : ∀ n ≤ N, ∀ i ∉ inside M, u n i = v n i)
    (hf : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j)) u n i -
      lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j)) v n i ≤
        R + weight α t n 0 * Q) :
    ∀ n ≤ N, ∀ i, u n i - v n i ≤ R * (L^2/(8*p)) + Q := by
  let z := fun n i => u n i - v n i - barrier R p L n i
  let w := fun (_ : ℕ) (i j : Sites M) =>
    (if left i = j then p / (L/M)^2 else 0) + (if right i = j then p / (L/M)^2 else 0)
  let d := fun (_ : ℕ) (i : Sites M) => c (point (L/M) i)
  have hw : ∀ n i j, 0 ≤ w n i j := by
    intro n i j
    unfold w
    split_ifs <;> positivity
  have hw₀ (n : ℕ) (hn : 0 < n) (_ : n ≤ N) : 0 < weight α t n 0 := by
    have ht' : 0 < t n := ht0.symm.le.trans_lt (ht hn)
    exact (div_pos (rpow_pos_of_pos ht' _) (gain_pos ha')).trans_le
      (oldest ha ha' (fun _ _ hij _ => ht hij) ht0 hn)
  have hz (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) (i : Sites M) (hi : i ∈ inside M) :
      MemoryStep.residual (weight α t) w d z n i ≤ weight α t n 0 * Q := by
    have he : MemoryStep.residual (weight α t) w d z n i =
        lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j)) z n i := by
      simp [MemoryStep.residual, lineOp, FiniteDiffusion.diffusion, w, d, add_mul, ite_mul,
        Finset.sum_add_distrib]
      ring
    rw [he]
    unfold z
    rw [lineOp_sub, lineOp_sub]
    linarith only [hf n hn hnN i hi, barrier_forcing (α := α) (t := t) hR hp hL hM hc n hi]
  have hinit : ∀ i, z 0 i ≤ 0 := by
    intro i
    unfold z
    rw [h0, sub_self, zero_sub]
    exact neg_nonpos.mpr (barrier_nonneg hR hp hL hM 0 i)
  have hedge : ∀ n ≤ N, ∀ i ∉ inside M, z n i ≤ 0 + Q := by
    intro n hn i hi
    unfold z
    rw [hb n hn i hi, sub_self, zero_sub, zero_add]
    exact (neg_nonpos.mpr (barrier_nonneg hR hp hL hM n i)).trans hQ
  have h := MemoryStep.upper (A := weight α t) (c := d) hw (fun _ => hc) hw₀
    (fun _ _ _ _ hk => increasing ha ha' (fun _ _ hij _ => ht hij) hk)
    le_rfl hQ hinit hedge hz
  intro n hn i
  have hz' := h n hn i
  unfold z at hz'
  linarith only [hz', barrier_le (L := L) hR hp n i]

/-- Uniform in N, T and the choice of increasing time grid.
The spatial contribution does not use any power of T. -/
theorem comparison (ha : 0 < α) (ha' : α < 1) (ht0 : t 0 = 0)
    (ht : StrictMono t) (hp : 0 < p) (hL : 0 < L) (hM : 0 < M)
    (hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i)) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (h0 : ∀ i, u 0 i = v 0 i)
    (hb : ∀ n ≤ N, ∀ i ∉ inside M, u n i = v n i)
    (hf : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      |lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j)) u n i -
       lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j)) v n i| ≤
        R + weight α t n 0 * Q) :
    ∀ n ≤ N, ∀ i, |u n i - v n i| ≤ R * (L^2/(8*p)) + Q := by
  have plus := upper_with_barrier ha ha' ht0 ht hp hL hM hc hR hQ h0 hb
    (fun n hn hnN i hi => (le_abs_self _).trans (hf n hn hnN i hi))
  have minus := upper_with_barrier ha ha' ht0 ht hp hL hM hc hR hQ
    (fun i => (h0 i).symm) (fun n hn i hi => (hb n hn i hi).symm)
    (fun n hn hnN i hi => by
      refine (le_abs_self _).trans ?_
      rw [abs_sub_comm]
      exact hf n hn hnN i hi)
  intro n hn i
  exact abs_le.mpr ⟨by linarith only [minus n hn i], plus n hn i⟩

#print axioms comparison

end NonLocalLib.Application.H8Complete
