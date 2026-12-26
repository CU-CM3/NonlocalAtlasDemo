module

public import NonLocalLib.Application.H7ContinueMeshResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · A first-order gradient estimate on one simplex
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {d : ℕ} {κ h C t r : ℝ}

/-- Local geometry of a shape-regular, quasi-uniform P1 element.
The vectors B are gradients of the barycentric coordinate functions.
The two affine identities are exact reproductions of constants and
linear forms, independent of the interpolated function. -/
structure Element (d : ℕ) (κ h : ℝ) where
  cell : Set (Plane d)
  compact : IsCompact cell
  convex : Convex ℝ cell
  vertex : Fin (d+1) → Plane d
  mem : ∀ i, vertex i ∈ cell
  diameter : ∀ i x, x ∈ cell → ‖x-vertex i‖ ≤ h
  B : Fin (d+1) → Plane d
  shape : ∀ i, h * ‖B i‖ ≤ κ
  partition : ∑ i, B i = 0
  reproduce : ∀ q, ∑ i, ⟪q,vertex i⟫ • B i = q

def Element.slope (e : Element d κ h) (f : Jet d) :=
  ∑ i, f.value (e.vertex i) • e.B i

theorem Element.error (e : Element d κ h) (f : Jet d) (x : Plane d) :
    e.slope f - f.grad x = ∑ i, f.residual (e.vertex i) x • e.B i := by
  simp only [Jet.residual,inner_sub_right,sub_smul,Finset.sum_sub_distrib,
    ← Finset.smul_sum,e.partition,smul_zero,e.reproduce,sub_zero,slope]

theorem finite_error_sq (v : Fin (d+1) → Plane d) :
    ‖∑ i, v i‖^2 ≤ ((d:ℝ)+1) * ∑ i, ‖v i‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin (d+1) => (1:ℝ)) (fun i => ‖v i‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (by simpa using h)

def Element.load (e : Element d κ h) (f : Jet d) :=
  ∫ x in e.cell, hsSquare (f.second x)

theorem Element.load_nonneg (e : Element d κ h) (f : Jet d) : 0 ≤ e.load f :=
  integral_nonneg (fun _ => hsSquare_nonneg _)

theorem Element.term (e : Element d κ h) (f : Jet d) (hd : d ≤ 3)
    (hh : 0 < h) (i : Fin (d+1)) :
    (∫ x in e.cell, ‖f.residual (e.vertex i) x • e.B i‖^2) ≤
      4 * κ^2 * h^2 * e.load f := by
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [integral_mul_const]
  have he := f.residual_sq hd e.compact e.convex (e.mem i) (e.diameter i)
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans ?_
  have hb := pow_le_pow_left₀ (mul_nonneg hh.le (norm_nonneg _)) (e.shape i) 2
  have h₁ := mul_le_mul_of_nonneg_right hb (e.load_nonneg f)
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*h^2 by positivity)
  unfold load at *
  linarith only [h₂]

def shapeCost (d : ℕ) (κ : ℝ) := 2 * ((d:ℝ)+1) * κ

theorem Element.local_estimate (e : Element d κ h) (f : Jet d) (hd : d ≤ 3)
    (hh : 0 < h) :
    (∫ x in e.cell, ‖e.slope f - f.grad x‖^2) ≤
      (shapeCost d κ * h)^2 * e.load f := by
  let g := fun i x => ‖f.residual (e.vertex i) x • e.B i‖^2
  have hi (i : Fin (d+1)) : IntegrableOn (g i) e.cell :=
    ((((f.residual_cont _).smul continuous_const).norm.pow 2).continuousOn.integrableOn_compact
      e.compact)
  have hl : IntegrableOn (fun x => ‖e.slope f - f.grad x‖^2) e.cell :=
    (((continuous_const.sub f.grad_cont).norm.pow 2).continuousOn.integrableOn_compact e.compact)
  have hsum : IntegrableOn (fun x => ∑ i, g i x) e.cell :=
    integrable_finsetSum _ (fun i _ => hi i)
  refine (integral_mono hl (hsum.const_mul ((d:ℝ)+1)) (fun x => ?_)).trans ?_
  · dsimp only
    rw [e.error]
    exact finite_error_sq _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => e.term f hd hh i))
      (by positivity : 0 ≤ (d:ℝ)+1)).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,shapeCost]
  ring

#print axioms Element.local_estimate

end NonLocalLib.Application.H7Continue
