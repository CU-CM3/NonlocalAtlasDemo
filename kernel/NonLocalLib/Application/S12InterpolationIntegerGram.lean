module

public import NonLocalLib.Application.S12InterpolationGram
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · A one-coordinate Gram lower bound at the grid sites

The integer samples of the cubic autocorrelation split
into one third of the identity and a positive nearest-
neighbor term. The proof also handles repeated integer
coordinates in a multidimensional grid.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {κ : Type*} [Fintype κ]

variable {P : κ → κ → ℝ}

def kr (n m : ℤ) : ℝ := if n = m then 1 else 0

theorem phi_far {r : ℝ} (h : 1 ≤ r) : phi r = 0 := by
  unfold phi
  split
  · next e => linarith
  split
  · next e => rw [le_antisymm e.2 h];ring
  rfl

theorem integer_phi (n m : ℤ) :
    phi (|(n:ℝ)-m|/2) = 1/3*kr n m +
      1/6*((kr n m + kr (n+1) m) + (kr n (m+1) + kr (n+1) (m+1))) := by
  by_cases h : n = m
  · subst n
    norm_num [phi,kr]
  by_cases a : n+1 = m
  · subst m
    rw [show (n:ℝ)-↑(n+1:ℤ) = -1 by push_cast;ring]
    have p : n ≠ n+1+1 := by omega
    norm_num [phi,kr,p]
  by_cases b : n = m+1
  · subst n
    rw [show (↑(m+1:ℤ):ℝ)-m = 1 by push_cast;ring]
    have p : m+1+1 ≠ m := by omega
    norm_num [phi,kr,p]
  have e : 1 ≤ |(n:ℝ)-m|/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    rcases le_total n m with p|p
    · have k : (n:ℝ)+2 ≤ m := by exact_mod_cast (show n+2 ≤ m by omega)
      linarith [neg_le_abs ((n:ℝ)-m)]
    have k : (m:ℝ)+2 ≤ n := by exact_mod_cast (show m+2 ≤ n by omega)
    linarith [le_abs_self ((n:ℝ)-m)]
  rw [phi_far e]
  simp [kr,h,a,b]

theorem GramNonneg.block {τ : Type*} (p : GramNonneg P) (A : Finset τ) (f : κ → τ → ℝ) :
    GramNonneg (fun i j => P i j * ∑ t ∈ A, f i t*f j t) := by
  intro a
  have e : 0 ≤ ∑ t ∈ A, quad P (fun i => a i*f i t) :=
    Finset.sum_nonneg fun t _ => p _
  apply e.trans_eq
  simp only [quad,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem kr_sum {A : Finset ℤ} {n : ℤ} (a : n ∈ A) (f : ℤ → ℝ) :
    (∑ t ∈ A, f t * kr n t) = f n := by
  simp [kr,mul_ite,a]

theorem GramNonneg.coordinate (p : GramNonneg P) (x : κ → ℤ) :
    GramNonneg (fun i j => P i j * kr (x i) (x j)) := by
  let A := Finset.univ.image x
  have b (i : κ) : x i ∈ A := Finset.mem_image_of_mem x (Finset.mem_univ i)
  have e := p.block A (fun i t => kr (x i) t)
  simpa only [kr_sum (b _)] using e

theorem GramNonneg.neighbor (p : GramNonneg P) (x : κ → ℤ) :
    GramNonneg (fun i j => P i j *
      ((kr (x i) (x j) + kr (x i+1) (x j)) +
        (kr (x i) (x j+1) + kr (x i+1) (x j+1)))) := by
  let A := Finset.univ.image x ∪ Finset.univ.image (fun i => x i+1)
  have b (i : κ) : x i ∈ A := Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have c (i : κ) : x i+1 ∈ A := Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun i => x i+1) (Finset.mem_univ i))
  have e := p.block A (fun i t => kr (x i) t + kr (x i+1) t)
  simp only [mul_add (kr _ _ + kr _ _) (kr _ _),Finset.sum_add_distrib,
    kr_sum (b _),kr_sum (c _)] at e
  exact e

#print axioms GramNonneg.neighbor

end NonLocalLib.Application.S12.Interpolation
