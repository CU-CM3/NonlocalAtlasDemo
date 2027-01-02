module

public import NonLocalLib.Application.P4NavierEntries
public import NonLocalLib.Kernel.LongitudinalPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · Identification with the longitudinal bond form

For z = y - x the physical extension is the projection of the vector
increment on z/|z|. The complex pairing is conjugate-linear in the test
argument. This is the first term of (18), with the sign of L reversed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Navier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Longitudinal
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Application.P4.Body
open MeasureTheory FourierTransform TemperedDistribution Module
open scoped SchwartzMap LineDeriv

def directionCos (e z : V) : ℝ := ⟪e,z⟫ / ‖z‖

def projectedStep (b : Basis) (u : Field) (z : V) : Data V :=
  ∑ i, (directionCos (b i) z : ℂ) • step z (u i)

def extension (b : Basis) (u : Field) (z x : V) : ℂ :=
  ∑ i, (directionCos (b i) z : ℂ) * (physical (u i) (x+z) - physical (u i) x)

theorem projected_ae (b : Basis) (u : Field) (z : V) :
    ⇑(projectedStep b u z) =ᵐ[volume] extension b u z := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul (directionCos (b i) z : ℂ)
    (step z (u i)), ae_all_iff.mpr fun i => step_ae z (u i)] with x hx hy
  rw [Finset.sum_apply,extension]
  exact Finset.sum_congr rfl fun i _ => by rw [hx i,Pi.smul_apply,hy i]; rfl

def bondDensity (b : Basis) (η : ℝ) (w : ℝ → ℝ) (u v : Field) (z : V) : ℂ :=
  ((η * w ‖z‖ : ℝ) : ℂ) * ∫ x, inner ℂ (extension b v z x) (extension b u z x)

theorem extension_inner (b : Basis) (u v : Field) (z : V) :
    Integrable (fun x => inner ℂ (extension b v z x) (extension b u z x)) ∧
    (∫ x, inner ℂ (extension b v z x) (extension b u z x)) =
      inner ℂ (projectedStep b v z) (projectedStep b u z) := by
  have he : (fun x => inner ℂ (projectedStep b v z x) (projectedStep b u z x)) =ᵐ[volume]
      fun x => inner ℂ (extension b v z x) (extension b u z x) := by
    filter_upwards [projected_ae b v z,projected_ae b u z] with x hv hu
    rw [hv,hu]
  exact ⟨(L2.integrable_inner ..).congr he, (integral_congr_ae he).symm⟩

variable {w : ℝ → ℝ} {δ : ℝ}

theorem scale_coefficient (h : Good δ w) (η : ℝ) (e g z : V) :
    η * w ‖z‖ * (directionCos e z * directionCos g z) =
      shear η w * (5 * coefficient (kernel w) e g z) := by
  by_cases hz : z = 0
  · simp [hz,directionCos,coefficient]
  have hm := h.positive
  unfold shear coefficient kernel phi directionCos
  field_simp
  ring

def bondEntry (b : Basis) (η : ℝ) (w : ℝ → ℝ) (u v : Field) (i j : Index) (z : V) :=
  (shear η w : ℂ) * (5 * bondPair (kernel w) (b i) (b j) (u j) (v i) z)

theorem expand_extension (h : Good δ w) (b : Basis) (η : ℝ) (u v : Field) (z : V) :
    bondDensity b η w u v z = ∑ i, ∑ j, bondEntry b η w u v i j z := by
  rw [bondDensity,(extension_inner b u v z).2,projectedStep,projectedStep,sum_inner,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,bondEntry,bondPair]
  have he := congrArg Complex.ofReal (scale_coefficient h η (b i) (b j) z)
  push_cast at he ⊢
  linear_combination inner ℂ (step z (v i)) (step z (u j)) * he

theorem entry_integrable (h : Good δ w) (b : Basis) (η : ℝ) (u v : Field) (i j : Index) :
    Integrable (bondEntry b η w u v i j) :=
  (((weak_entry h.normalized (b.orthonormal.1 i) (b.orthonormal.1 j) (u j) (v i)).1.const_mul
    (5:ℂ)).const_mul _)

theorem stretch_action (h : Good δ w) (b : Basis) (η : ℝ) (u v : Field) :
    Integrable (bondDensity b η w u v) ∧
    (∑ i, inner ℂ (v i) (stretch b η w u i)) = -(∫ z, bondDensity b η w u v z) := by
  have hi (i) : Integrable (fun z => ∑ j, bondEntry b η w u v i j z) :=
    integrable_finsetSum _ fun j _ => entry_integrable h b η u v i j
  have he : bondDensity b η w u v = fun z => ∑ i, ∑ j, bondEntry b η w u v i j z :=
    funext (expand_extension h b η u v)
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => entry_integrable h b η u v i j),
    ← Finset.sum_neg_distrib,stretch,inner_smul_right,inner_smul_right,inner_sum,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold bondEntry
  rw [integral_const_mul,integral_const_mul,
    (weak_entry h.normalized (b.orthonormal.1 i) (b.orthonormal.1 j) (u j) (v i)).2]
  ring

end NonLocalLib.Application.P4.Navier
