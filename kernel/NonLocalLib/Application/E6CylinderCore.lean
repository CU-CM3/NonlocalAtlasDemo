module

public import NonLocalLib.Application.E6ColumnWeight
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth test functions and weighted gradients on the half-cylinder

For arXiv:1104.0306v1, pp. 12 and 18–20. The weight is absorbed
into the gradient. We keep the positive normalization outside the norm.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

abbrev Space (E : Type*) := WithLp 2 (E × ℝ)

def base (x : E) : Space E := WithLp.toLp 2 (x,0)

def foot (u : Space E → ℝ) (x : E) := u (base x)

def field (σ : ℝ) (u : Space E → ℝ) (z : E × ℝ) : Space E :=
  weight σ z.2 • ∇ u (WithLp.toLp 2 z)

/-- Smooth functions compactly supported away from the lateral wall.
The lower face is free, so the trace need not vanish. -/
structure Core (Ω : Set E) (u : Space E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ u
  compact : HasCompactSupport u
  lateral : ∀ z ∈ tsupport u, z.ofLp.1 ∈ Ω

variable {u v : Space E → ℝ}

omit [FiniteDimensional ℝ E] in
theorem Core.zero : Core Ω (fun _ => 0) := by
  refine ⟨contDiff_const,?_,?_⟩ <;> simp [HasCompactSupport]

omit [FiniteDimensional ℝ E] in
theorem Core.add (hu : Core Ω u) (hv : Core Ω v) : Core Ω (u + v) := by
  refine ⟨hu.smooth.add hv.smooth,hu.compact.add hv.compact,?_⟩
  intro z hz
  rcases tsupport_add u v hz with h|h
  · exact hu.lateral z h
  · exact hv.lateral z h

omit [FiniteDimensional ℝ E] in
theorem Core.compose (hu : Core Ω u) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : g 0 = 0) :
    Core Ω (g ∘ u) := by
  have sub : tsupport (g ∘ u) ⊆ tsupport u := by
    apply closure_mono
    exact fun x hx h => hx (by simp [h,hz])
  refine ⟨hg.comp hu.smooth,hu.compact.isCompact.of_isClosed_subset
    (isClosed_tsupport _) sub,fun z h => hu.lateral z (sub h)⟩

omit [FiniteDimensional ℝ E] in
theorem Core.scale (hu : Core Ω u) (t : ℝ) : Core Ω (t • u) :=
  hu.compose (g := fun s => t*s) (contDiff_const.mul contDiff_id) (mul_zero t)

omit [FiniteDimensional ℝ E] in
theorem Core.diff (hu : Core Ω u) (z : Space E) : DifferentiableAt ℝ u z :=
  hu.smooth.differentiable (by simp) z

omit [FiniteDimensional ℝ E] in
theorem Core.foot_cont (hu : Core Ω u) : Continuous (foot u) :=
  hu.smooth.continuous.comp ((WithLp.prod_continuous_toLp 2 E ℝ).comp
    (continuous_id.prodMk continuous_const))

theorem Core.grad_cont (hu : Core Ω u) : Continuous (∇ u) :=
  (InnerProductSpace.toDual ℝ (Space E)).symm.continuous.comp
    (hu.smooth.continuous_fderiv (by simp))

theorem Core.grad_compact (hu : Core Ω u) : HasCompactSupport (∇ u) :=
  (hu.compact.fderiv ℝ).comp_left (show (InnerProductSpace.toDual ℝ (Space E)).symm 0 = 0 from map_zero _)

theorem Core.field_add (hu : Core Ω u) (hv : Core Ω v) (z : E × ℝ) :
    field σ (u + v) z = field σ u z + field σ v z := by
  unfold field _root_.gradient
  rw [fderiv_add (hu.diff _) (hv.diff _),map_add,smul_add]

theorem Core.field_compose (hu : Core Ω u) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (z : E × ℝ) :
    field σ (g ∘ u) z = deriv g (u (WithLp.toLp 2 z)) • field σ u z := by
  let w := WithLp.toLp 2 z
  have h := ((hg.differentiable (by simp) (u w)).hasDerivAt.comp_hasFDerivAt w
      (hu.diff w).hasFDerivAt).fderiv
  unfold field _root_.gradient
  rw [h,map_smul,smul_comm]

theorem Core.field_scale (hu : Core Ω u) (t : ℝ) (z : E × ℝ) :
    field σ (t • u) z = t • field σ u z := by
  simpa only [Pi.smul_def,Function.comp_def,smul_eq_mul,(hasDerivAt_id' _).const_mul t |>.deriv,mul_one] using
    hu.field_compose (σ := σ) (g := fun s => t*s) (contDiff_const.mul contDiff_id) z

end NonLocalLib.Application.E6Cylinder
