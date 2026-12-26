module

public import NonLocalLib.Application.E6ColumnDual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Projecting the boundary functional onto the weighted energy completion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Column

open E5Harmonic
open scoped ContDiff ComplexConjugate

variable {σ τ a b : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2} {hτ : τ ∈ Ioo (0:ℝ) 2}
    {u v : ℝ → ℝ} {p q : Height}

def core (hσ : σ ∈ Ioo (0:ℝ) 2) := Submodule.span ℝ (range (column hσ))

def profile (hσ : σ ∈ Ioo (0:ℝ) 2) := (core hσ).topologicalClosure

instance (hσ : σ ∈ Ioo (0:ℝ) 2) : CompleteSpace (profile hσ) := by
  unfold profile
  infer_instance

theorem ray_real (x y : Ray) : ⟪x,y⟫ = (inner ℂ x y).re := by
  rw [L2.inner_def,L2.inner_def]
  change _ = RCLike.re (∫ z, inner ℂ (x z) (y z) ∂vertical)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) x y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => real_inner_eq_re_inner ℂ _ _

theorem re_inner (x y : Fiber) : ⟪x,y⟫ = (inner ℂ x y).re := by
  simp only [WithLp.prod_inner_apply,Complex.add_re,ray_real]

theorem scalar (c : ℝ) (x : Fiber) : c • x = (c:ℂ) • x :=
  (Complex.coe_smul c x).symm

theorem profile_mem (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) :
    column hσ p ∈ profile hσ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))

theorem core_real (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) {x : Fiber} (hx : x ∈ core hσ) :
    (inner ℂ x (column hσ p)).im = 0 := by
  unfold core at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,rfl⟩ := hx
    simp only [column,WithLp.prod_inner_apply,same,Complex.add_im,Complex.ofReal_im,zero_add]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left,Complex.add_im,hx,hy,zero_add]
  | smul c x _ hx =>
    rw [scalar,inner_smul_left,Complex.conj_ofReal,Complex.mul_im,hx,
      Complex.ofReal_im,mul_zero,zero_mul,zero_add]

theorem profile_real (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) {x : Fiber} (hx : x ∈ profile hσ) :
    (inner ℂ x (column hσ p)).im = 0 := by
  have hc : IsClosed {z : Fiber | (inner ℂ z (column hσ p)).im = 0} :=
    isClosed_eq (continuous_id.inner (𝕜 := ℂ) continuous_const).im continuous_const
  exact closure_minimal (fun _ hz => core_real hσ p hz) hc hx

def seed := Height.sample 1 0

def dualVector (hσ : σ ∈ Ioo (0:ℝ) 2) :=
  (profile hσ).starProjection (boundary hσ seed)

theorem dual_mem (hσ : σ ∈ Ioo (0:ℝ) 2) : dualVector hσ ∈ profile hσ :=
  ((profile hσ).orthogonalProjectionOnto (boundary hσ seed)).property

theorem dual_pair (hσ : σ ∈ Ioo (0:ℝ) 2) (p : Height) :
    inner ℂ (dualVector hσ) (column hσ p) = ((-p.val 0 : ℝ) : ℂ) := by
  have hz : ⟪boundary hσ seed - dualVector hσ,column hσ p⟫ = 0 :=
    (Submodule.mem_orthogonal' _ _).mp (Submodule.sub_starProjection_mem_orthogonal
      (K := profile hσ) (boundary hσ seed)) _ (profile_mem hσ p)
  rw [inner_sub_left,re_inner,re_inner,evaluation,
    seed,Height.sample_zero,one_mul] at hz
  apply Complex.ext
  · exact (sub_eq_zero.mp hz).symm
  exact profile_real hσ p (dual_mem hσ)

#print axioms dual_pair

end Column

end NonLocalLib.Application.E6Continue
