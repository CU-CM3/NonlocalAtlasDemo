module

public import NonLocalLib.Application.N11Refinement
public import NonLocalLib.Application.N11FixedBoundary
public import NonLocalLib.Application.N11CornerLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — spectral estimates with two independent refinement parameters

For fixed m, the bound on the scaled spectrum is independent of the
additional depth n. The number of unknowns can therefore dominate the
bound by an arbitrarily large factor, even for arbitrarily large m.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Refined

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Corner NonLocalLib.Kernel.Corner.Grid Triangulation

variable {s : ℝ} {m : ℕ}

def largest (m : ℕ) : ℝ := √2/m
def smallest (m n : ℕ) : ℝ := √2*scale n/m

def matrix (s : ℝ) (hm : 1 ≤ m) (n : ℕ) :=
  stiffness (2*s) (normalizer 2 s/2) (functionAt (n:=n) hm)

def preconditioned (s : ℝ) (hm : 1 ≤ m) (n : ℕ) :=
  leftMatrix (2*s) (normalizer 2 s/2) (functionAt (n:=n) hm)

/-- Both maps use the exact interior and surface integrals on the fixed triangle. -/
theorem entries (hp : 0 < s) (ht : 2*s < 1) (hm : 1 ≤ m) (n : ℕ)
    (v : Coeff (Label m n)) (i : Label m n) :
    let E := physicalEntry ht (functionAt (n:=n) hm)
    (matrix s hm n v i = ∑ j, E i j * v j) ∧
    (preconditioned s hm n v i = (∑ j, E i j * v j) / E i i) :=
  assembled_rows hp ht (triangulation hm n ht) (fixed_domain hm n ht) v i

def meshBound (s : ℝ) (m : ℕ) := exteriorCost 2 (2*s) 64 ((m:ℝ)+2)

theorem bounds (hp : 0 < s) (ht : 2*s < 1) (hm : 1 ≤ m) (n : ℕ) :
    spectralRatio (matrix s hm n) ≤ meshBound s m * (largest m/smallest m n)^((2:ℝ)-2*s) ∧
    spectralRatio (preconditioned s hm n) ≤ meshBound s m := by
  have hl : s < 1 := by linarith
  have hs : 2*s < ((2:ℕ):ℝ) := by norm_num; linarith
  have h₂ : 2*s < 2 := by linarith
  have hc := half_pos (normalizer_pos (d:=2) hp hl)
  have h₀ : 0 < 2*s := by positivity
  let M := triangulation hm n ht
  have hz := M.exterior_ratios h₀ hs h₂ hc (show 0 < (m:ℝ)+2 by positivity)
    (exterior hm n ht)
  have e : largest m/smallest m n = (2/(m:ℝ))/(2*scale n/m) := by
    have hn := scale_pos n
    have hr := real_pos hm
    unfold largest smallest
    field_simp
  rw [e]
  refine ⟨by simpa only [matrix,meshBound,Nat.cast_ofNat] using hz.1,?_⟩
  unfold spectralRatio preconditioned
  rw [left_spectrum (M.mesh.entries_positive h₀ hs h₂ hc)]
  exact hz.2

def below (s : ℝ) (hm : 1 ≤ m) (n : ℕ) (c : ℝ) :=
  let N := (Fintype.card (Label m n):ℝ)^s
  let H := largest m / smallest m n
  spectralRatio (matrix s hm n) < c*H^((2:ℝ)-2*s)*N ∧
  spectralRatio (preconditioned s hm n) < c*N

theorem eventually_below (hp : 0 < s) (ht : 2*s < 1) (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, below s hm n c := by
  filter_upwards [Graded.count_growth hp (meshBound s m/c)] with n hn
  have hsize : (Fintype.card (Node n):ℝ) ≤ (Fintype.card (Label m n):ℝ) := by
    rw [node_count]
    exact_mod_cast count_bound m n
  have he := (div_lt_iff₀ hc).mp
    (hn.trans_le (Real.rpow_le_rpow (by positivity) hsize hp.le))
  rw [mul_comm _ c] at he
  obtain ⟨hu,hv⟩ := bounds hp ht hm n
  refine ⟨hu.trans_lt ?_,hv.trans_lt he⟩
  have h₁ := real_pos hm
  have h₂ := scale_pos n
  rw [mul_right_comm c]
  exact mul_lt_mul_of_pos_right he (by unfold largest smallest; positivity)

theorem below_mono (s : ℝ) (hm : 1 ≤ m) (n : ℕ) {a b : ℝ}
    (h : below s hm n a) (he : a ≤ b) : below s hm n b := by
  have h₁ := real_pos hm
  have h₂ := scale_pos n
  exact ⟨h.1.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (by unfold largest smallest; positivity)) (by positivity)),
    h.2.trans_le (mul_le_mul_of_nonneg_right he (by positivity))⟩

#print axioms entries
#print axioms bounds
#print axioms eventually_below

end NonLocalLib.Application.N11.Critical.Refined
