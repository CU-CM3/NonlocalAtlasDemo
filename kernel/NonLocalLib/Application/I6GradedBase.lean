module

public import NonLocalLib.Application.I6Spectral
public import NonLocalLib.Application.I6Discrete
public import NonLocalLib.Application.I6GradedDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dirichlet coordinates in the base energy space

H is the pivot L² space. F carries the Dirichlet form as its scalar product. The basis and the weak eigenvalue equation are the data of the spectral representation in Section 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]


structure Base (H F : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  inc : F →L[ℝ] H
  basis : HilbertBasis ℕ ℝ H
  mode : ℕ → F
  e : ℕ → ℝ
  c : ℝ
  pos : 0 < c
  low : ∀ i, c^2 ≤ e i
  image : ∀ i, inc (mode i) = basis i
  weak : ∀ i v, ⟪mode i,v⟫ = e i * ⟪basis i,inc v⟫

namespace Base

variable (B : Base H F)

theorem e_pos (i : ℕ) : 0 < B.e i := (sq_pos_of_pos B.pos).trans_le (B.low i)

def series (S : Finset ℕ) (d : ℕ → ℝ) := ∑ i ∈ S, d i • B.mode i

def load (S : Finset ℕ) (d : ℕ → ℝ) := ∑ i ∈ S, d i • B.basis i

theorem image_series (S : Finset ℕ) (d : ℕ → ℝ) :
    B.inc (B.series S d) = B.load S d := by
  simp [series,load,map_sum,B.image]

theorem coeff_load (S : Finset ℕ) (d : ℕ → ℝ) (i : ℕ) :
    ⟪B.basis i,B.load S d⟫ = if i ∈ S then d i else 0 := by
  rw [load,inner_sum]
  have eq (j : ℕ) : ⟪B.basis i,B.basis j⟫ = if j = i then (1:ℝ) else 0 := by
    by_cases h : j = i
    · subst j
      simp [B.basis.orthonormal.norm_eq_one]
    rw [ite_eq_right h]
    exact B.basis.orthonormal.inner_eq_zero (Ne.symm h)
  simp [real_inner_smul_right,eq]

theorem load_inner (S : Finset ℕ) (d : ℕ → ℝ) (x : H) :
    ⟪x,B.load S d⟫ = ∑ i ∈ S, d i * ⟪B.basis i,x⟫ := by
  rw [real_inner_comm,load,sum_inner]
  simp_rw [real_inner_smul_left]

theorem norm_load (S : Finset ℕ) (d : ℕ → ℝ) :
    ‖B.load S d‖^2 = ∑ i ∈ S, (d i)^2 := by
  rw [← real_inner_self_eq_norm_sq,B.load_inner]
  exact Finset.sum_congr rfl fun i hi => by rw [B.coeff_load,ite_eq_left hi,sq]

theorem norm_series (S : Finset ℕ) (d : ℕ → ℝ) :
    ‖B.series S d‖^2 = ∑ i ∈ S, B.e i * (d i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; unfold series
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left,B.weak,B.image_series,B.coeff_load,ite_eq_left hi]
  ring

theorem series_solve [CompleteSpace H] [CompleteSpace F] (S : Finset ℕ) (d : ℕ → ℝ) :
    B.inc.adjoint (B.load S (fun i => B.e i * d i)) = B.series S d := by
  apply ext_inner_right ℝ
  intro v
  rw [B.inc.adjoint_inner_left,real_inner_comm,B.load_inner,series,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_smul_left,B.weak]
  ring

end Base

end NonLocalLib.Application.I6.Graded
