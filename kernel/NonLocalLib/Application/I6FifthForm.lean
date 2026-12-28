module

public import NonLocalLib.Application.I6FifthSummation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Dirichlet form on the bounded horizontal region of I6
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

abbrev PairSpace (T : Board d h C N ι σ) :=
  Lp ℝ 2 (baseVol T) × Lp (Plane d) 2 (baseVol T)

def smoothPair (T : Board d h C N ι σ) (f : Field d) : PairSpace T :=
  (readField T f.cont,readField T f.cgrad)

/-- Zero-boundary H¹ written as the closure of pairs (w, ∇w)
of twice continuously differentiable interior tests. -/
def zeroSpace (T : Board d h C N ι σ) :=
  closure (smoothPair T '' {f : Field d | tsupport f.u ⊆ interior (body T)})

/-- The operator in (1.5), with uniform ellipticity and upper bounds.
The coefficient and term bounds are allowed a common constant A ≥ 1. -/
structure Form (T : Board d h C N ι σ) (B : Base (Lp ℝ 2 (baseVol T)) F) (A : ℝ) where
  grad : F →L[ℝ] Lp (Plane d) 2 (baseVol T)
  diffusion : Plane d → Plane d →L[ℝ] Plane d
  reaction : Plane d → ℝ
  smooth : ContinuousOn diffusion (body T)
  measurable : AEStronglyMeasurable reaction (baseVol T)
  elliptic : ∀ᵐ x ∂baseVol T, ∀ v : Plane d, ‖v‖^2 ≤ A * ⟪v,diffusion x v⟫
  bounded : ∀ᵐ x ∂baseVol T, ∀ v : Plane d, ⟪v,diffusion x v⟫ ≤ A * ‖v‖^2
  nonnegative : ∀ᵐ x ∂baseVol T, reaction x ∈ Icc (0:ℝ) A
  energy : ∀ u, ‖u‖^2 = ∫ x, ⟪grad u x,diffusion x (grad u x)⟫ +
    reaction x * (B.inc u x)^2 ∂baseVol T
  domain : Set.range (fun u => (B.inc u,grad u)) = zeroSpace T

namespace Form
variable (D : Form T B A)

def pair (u : F) : PairSpace T := (B.inc u,D.grad u)

theorem cont_pair : Continuous D.pair := B.inc.continuous.prodMk D.grad.continuous

def integrand (u : F) (x : Plane d) :=
  ⟪D.grad u x,D.diffusion x (D.grad u x)⟫ + D.reaction x * (B.inc u x)^2

theorem pointwise (ha : 1 ≤ A) (u : F) :
    ∀ᵐ x ∂baseVol T, ‖D.grad u x‖^2 ≤ A * D.integrand u x ∧
      D.integrand u x ∈ Icc 0 (A * (‖D.grad u x‖^2 + ‖B.inc u x‖^2)) := by
  have hp : 0 < A := zero_lt_one.trans_le ha
  filter_upwards [D.elliptic,D.bounded,D.nonnegative] with x he hb hn
  have hq := he (D.grad u x)
  have hz := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hq) hp
  have ht := mul_nonneg hn.1 (sq_nonneg (B.inc u x))
  rw [integrand,mem_Icc,Real.norm_eq_abs,sq_abs,mul_add A (‖D.grad u x‖^2)]
  exact ⟨hq.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ht) hp.le),
    add_nonneg hz ht,add_le_add (hb _) (mul_le_mul_of_nonneg_right hn.2 (sq_nonneg _))⟩

#print axioms pointwise

end Form

end NonLocalLib.Application.I6.Graded.Fifth
