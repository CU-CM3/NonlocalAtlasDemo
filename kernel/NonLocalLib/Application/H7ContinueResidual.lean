module

public import NonLocalLib.Application.H7ContinueMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Residual of a scalar solution in the uniform L1 recurrence

The error at level n+1 is a nonnegative sum of interpolation errors
with weakly integrable endpoint behavior. Its majorant is a discrete
convolution of two nonnegative summable sequences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open MeasureTheory Real Finset

variable {α q t : ℝ} {N n i : ℕ} {u : ℝ → ℝ}

/-- The scaled L1 difference at positive level n+1. -/
def L1 (α : ℝ) (v : ℕ → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), W α (n-k) * (v (k+1) - v k)

def nodes (u : ℝ → ℝ) (i : ℕ) := u i

def residual (α q : ℝ) (u : ℝ → ℝ) (n : ℕ) :=
  -(q * nodes u (n+1)) - L1 α (nodes u) n

def defect (α : ℝ) (u : ℝ → ℝ) (t : ℝ) (i : ℕ) :=
  α * ∫ s in (i:ℝ)..i+1, memory α u t s - cellMemory α u t i s

theorem Mode.integrable (h : Mode α q N u) (hn : n < N) (hi : i ≤ n) :
    IntervalIntegrable (memory α u (n+1)) volume (i:ℝ) (i+1) := by
  have ht : (n:ℝ)+1 ≤ N := by exact_mod_cast hn
  apply (h.finite _ ⟨by positivity,ht⟩).mono_set
  rw [Set.uIcc_of_le (by linarith : (i:ℝ) ≤ i+1),
    Set.uIcc_of_le (by positivity : (0:ℝ) ≤ n+1)]
  exact Set.Icc_subset_Icc (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)

theorem lag_eq (hi : i ≤ n) : (n:ℝ)+1 - (i+1) = (↑(n-i:ℕ):ℝ) := by
  rw [Nat.cast_sub hi]
  ring

theorem Mode.defect_bounds (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hn : n < N) (hi : i ≤ n) :
    0 ≤ defect α u (n+1) i ∧ defect α u (n+1) i ≤ D α (n-i) * cost u i := by
  have hs := h.shape ha ha' hq h₀ (by positivity)
  have hat : (i:ℝ)+1 ≤ N := by exact_mod_cast (hi.trans_lt hn)
  have hle : (i:ℝ) ≤ i+1 := by linarith
  have hb : (i:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.succ_le_succ hi
  have hh (s : ℝ) : memory α u (n+1) s - cellMemory α u (n+1) i s =
      (line u i s - u s) * pole α (n+1) s := by
    unfold memory cellMemory pole
    ring
  have hp (s : ℝ) (hsi : s ∈ Set.Icc (i:ℝ) (i+1)) : 0 ≤ pole α (n+1) s :=
    rpow_nonneg (sub_nonneg.mpr (hsi.2.trans hb)) _
  unfold defect
  constructor
  · apply mul_nonneg ha.le
    refine intervalIntegral.integral_nonneg hle fun s hsi => ?_
    rw [hh]
    exact mul_nonneg (hs.cell h.cont hat hsi).1 (hp s hsi)
  · obtain ⟨hi₁,he₁⟩ := ramp_mass ha ha' (lag_eq hi)
    have hi₂ := (h.integrable hn hi).sub (cell_mass ha ha' (lag_eq hi) u).1
    have he := intervalIntegral.integral_mono_on hle hi₂ (hi₁.mul_const (cost u i))
      (fun s hsi => by
        rw [hh,ramp]
        exact (mul_le_mul_of_nonneg_right (hs.cell h.cont hat hsi).2 (hp s hsi)).trans_eq
          (by ring))
    apply (mul_le_mul_of_nonneg_left he ha.le).trans_eq
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, he₁]

theorem Mode.defect_sum (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hn : n < N) :
    (∑ i ∈ range (n+1), defect α u (n+1) i) = residual α q u n := by
  let t := (n:ℝ)+1
  let e := fun k : ℕ => edge α u t k
  have hcell (i : ℕ) (hi : i ∈ range (n+1)) : defect α u t i =
      α * (∫ s in (i:ℝ)..i+1, memory α u t s) - ((e (i+1)-e i) +
        W α (n-i) * (nodes u (i+1)-nodes u i)) := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    obtain ⟨hi₁,he₁⟩ := cell_mass ha ha' (lag_eq hi') u
    unfold defect t e nodes
    rw [intervalIntegral.integral_sub (h.integrable hn hi') hi₁, mul_sub, he₁, Nat.cast_succ]
  have hsum : (∑ i ∈ range (n+1), ∫ s in (i:ℝ)..i+1, memory α u t s) =
      ∫ s in (0:ℝ)..t, memory α u t s := by
    have hi (i : ℕ) (hi : i < n+1) : IntervalIntegrable (memory α u t) volume
        ((fun k : ℕ => (k:ℝ)) i) ((fun k : ℕ => (k:ℝ)) (i+1)) := by
      simp only [Nat.cast_succ]
      exact h.integrable hn (Nat.le_of_lt_succ hi)
    simpa only [Nat.cast_succ, Nat.cast_zero] using intervalIntegral.sum_integral_adjacent_intervals hi
  have hend : e (n+1) = 0 := by simp [e,t,edge]
  have hstart : e 0 = t^(-α)*(u t-u 0) := by simp [e, edge, mul_comm]
  have he := h.eq t ⟨by unfold t; positivity,by unfold t; exact_mod_cast hn⟩
  rw [marchaud] at he
  change (∑ i ∈ range (n+1), defect α u t i) = residual α q u n
  rw [sum_congr rfl hcell, sum_sub_distrib, ← Finset.mul_sum, hsum, sum_add_distrib,
    sum_range_sub e, hend, hstart, residual]
  change _ = -(q * u (↑(n+1:ℕ))) - _
  rw [Nat.cast_succ]
  change _ = -(q * u t) - L1 α (nodes u) n
  unfold L1
  linarith only [he]

theorem Mode.residual_bounds (h : Mode α q N u) (ha : 0 < α) (ha' : α < 1)
    (hq : 0 ≤ q) (h₀ : 0 ≤ u 0) (hn : n < N) :
    0 ≤ residual α q u n ∧ residual α q u n ≤
      ∑ i ∈ range (n+1), D α (n-i) * cost u i := by
  rw [← h.defect_sum ha ha' hn]
  exact ⟨sum_nonneg fun i hi => (h.defect_bounds ha ha' hq h₀ hn
    (Nat.le_of_lt_succ (mem_range.mp hi))).1,
    sum_le_sum fun i hi => (h.defect_bounds ha ha' hq h₀ hn
      (Nat.le_of_lt_succ (mem_range.mp hi))).2⟩

#print axioms Mode.residual_bounds

end NonLocalLib.Application.H7Continue
