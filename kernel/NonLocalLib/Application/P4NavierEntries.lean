module

public import NonLocalLib.Application.P4HorizonLimit
public import NonLocalLib.Kernel.LongitudinalTrace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · Two separate H⁻¹ limits with the published splitting

The negative operator is the stiffness. We give the signed terms of L
itself. Each occurrence of a derivative lowers Sobolev order by one.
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

def stretch (b : Basis) (η : ℝ) (w : ℝ → ℝ) (u : Field) (i : Index) : Data V :=
  (shear η w : ℂ) • ((-5 : ℂ) • ∑ j, entry (kernel w) (b i) (b j) (u j))

def dilation (b : Basis) (w : ℝ → ℝ) (u : Field) : Data V :=
  NonLocalLib.Kernel.RadialDerivative.div (axes b (kernel w)) u

def bulk (b : Basis) (κ η : ℝ) (w : ℝ → ℝ) (u : Field) (i : Index) : Data V :=
  (pressure κ η w : ℂ) • component (kernel w) (b i) (dilation b w u)

def gradDiv (b : Basis) (u : Field) (i : Index) : Data V :=
  localComponent (b i) (NonLocalLib.Kernel.RadialDerivative.div (tangent b) u)

def firstLimit (b : Basis) (μ : ℝ) (u : Field) (i : Index) : Data V :=
  (μ : ℂ) • (lap b (u i) + (2:ℂ) • gradDiv b u i)

def secondLimit (b : Basis) (κ μ : ℝ) (u : Field) (i : Index) : Data V :=
  ((lame κ μ - μ : ℝ) : ℂ) • gradDiv b u i

def localOperator (b : Basis) (κ μ : ℝ) (u : Field) (i : Index) : Data V :=
  (μ : ℂ) • lap b (u i) + ((μ + lame κ μ : ℝ) : ℂ) • gradDiv b u i

def operator (b : Basis) (κ η : ℝ) (w : ℝ → ℝ) (u : Field) : Field :=
  stretch b η w u + bulk b κ η w u

variable {W : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {κ η μ : ℝ} {u : Field} {U : ℝ → Field}

theorem matrix_sum (hp : Profile V w) (b : Basis) (u : Field) (i : Index) :
    (-5 : ℂ) • (∑ j, localEntry (b i) (b j) (u j)) =
      lap b (u i) + (2:ℂ) • gradDiv b u i := by
  have he (j : Index) :
      (-5:ℂ) • localEntry (b i) (b j) (u j) =
        (if i = j then lap b (u j) else 0) +
        (2 : ℂ) • localComponent (b i) (localComponent (b j) (u j)) := by
    have h := matrix_entry hp (b.orthonormal.1 i) (b.orthonormal.1 j) b (u j)
    by_cases hij : i = j <;> norm_num [b.inner_eq_ite,hij,V] at h ⊢ <;> exact h
  rw [Finset.smul_sum]
  simp_rw [he]
  simp [Finset.sum_add_distrib,gradDiv,NonLocalLib.Kernel.RadialDerivative.div,tangent,map_sum,Finset.smul_sum]

theorem add_limits (b : Basis) (κ μ : ℝ) (u : Field) :
    firstLimit b μ u + secondLimit b κ μ u = localOperator b κ μ u := by
  funext i
  rw [Pi.add_apply,firstLimit,secondLimit,localOperator,smul_add,add_assoc,
    smul_smul,← add_smul]
  push_cast
  ring_nf

theorem stretch_limit (h : Horizons W η μ) (b : Basis)
    (hu : Tendsto U (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun δ => stretch b η (W δ) (U δ)) (𝓝[>] 0) (𝓝 (firstLimit b μ u)) := by
  obtain ⟨_,hk⟩ := h.good.exists
  refine tendsto_pi_nhds.mpr fun i => ?_
  rw [firstLimit,← matrix_sum hk.normalized]
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h.shear_limit).smul
    (tendsto_const_nhds.smul ?_)
  exact tendsto_finsetSum _ fun j _ =>
    entry_limit h.shrinks (b.orthonormal.1 i) (b.orthonormal.1 j) (tendsto_pi_nhds.mp hu j)

theorem bulk_limit (h : Horizons W η μ) (b : Basis) (κ : ℝ)
    (hu : Tendsto U (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun δ => bulk b κ η (W δ) (U δ)) (𝓝[>] 0) (𝓝 (secondLimit b κ μ u)) := by
  have hd := div_limit h.shrinks b hu
  exact tendsto_pi_nhds.mpr fun i =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (h.pressure_limit κ)).smul
      (moving_limit h.shrinks (b.orthonormal.1 i) hd)

theorem operator_limit (h : Horizons W η μ) (b : Basis) (κ : ℝ)
    (hu : Tendsto U (𝓝[>] 0) (𝓝 u)) :
    Tendsto (fun δ => operator b κ η (W δ) (U δ)) (𝓝[>] 0) (𝓝 (localOperator b κ μ u)) := by
  rw [← add_limits]
  exact (stretch_limit h b hu).add (bulk_limit h b κ hu)

end NonLocalLib.Application.P4.Navier
