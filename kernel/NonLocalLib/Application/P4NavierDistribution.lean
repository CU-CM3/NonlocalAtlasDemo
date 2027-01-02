module

public import NonLocalLib.Application.P4NavierEntries
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · The limit in the Bessel norm and the classical derivatives

A vector is a finite list of components. Sobolev convergence below
is convergence of the full L² fields of Bessel potentials. This also
identifies the distributional derivatives in the classical equation.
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

abbrev VectorDist := Index → 𝓢'(V, ℂ)

def represent (s : ℝ) (u : Field) : VectorDist := fun i => realize s (u i)

def Strong (s : ℝ) (F : ℝ → VectorDist) (f : VectorDist) : Prop :=
  (∀ i, MemSobolev s 2 (f i)) ∧ (∀ δ i, MemSobolev s 2 (F δ i)) ∧
  ∃ G : ℝ → Field, (∀ δ i, besselPotential V ℂ s (F δ i - f i) =
    (G δ i : 𝓢'(V, ℂ))) ∧ Tendsto G (𝓝[>] 0) (𝓝 0)

def laplacian (b : Basis) (f : 𝓢'(V, ℂ)) := ∑ i, ∂_{b i} (∂_{b i} f)

def gradientDiv (b : Basis) (f : VectorDist) (i : Index) :=
  ∂_{b i} (∑ j, ∂_{b j} (f j))

def classicalOperator (b : Basis) (κ μ : ℝ) (f : VectorDist) (i : Index) :=
  (μ : ℂ) • laplacian b (f i) + ((μ + lame κ μ : ℝ) : ℂ) • gradientDiv b f i

def bondLimit (b : Basis) (μ : ℝ) (f : VectorDist) (i : Index) :=
  (μ : ℂ) • (laplacian b (f i) + (2 : ℂ) • gradientDiv b f i)

def pressureLimit (b : Basis) (κ μ : ℝ) (f : VectorDist) (i : Index) :=
  ((lame κ μ - μ : ℝ) : ℂ) • gradientDiv b f i

theorem coordinates {f : VectorDist} (hf : ∀ i, MemSobolev 1 2 (f i)) :
    ∃! u : Field, represent 1 u = f := by
  choose u hu using fun i => exists_data (hf i)
  refine ⟨u,funext hu,?_⟩
  intro v hv
  exact funext fun i => realize_injective 1 ((congrFun hv i).trans (hu i).symm)

theorem norm_limit (s : ℝ) {U : ℝ → Field} {u : Field} (hu : Tendsto U (𝓝[>] 0) (𝓝 u)) :
    Strong s (fun δ => represent s (U δ)) (represent s u) := by
  refine ⟨fun _ => mem_realize _ _,fun _ _ => mem_realize _ _,
    fun δ i => 𝓕⁻ (U δ i) - 𝓕⁻ (u i),fun δ i => (bessel_difference s _ _).1,?_⟩
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Tendsto (fun δ => 𝓕⁻ (U δ i) - 𝓕⁻ (u i)) _ (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pi_nhds.mp hu i)).congr
    (fun δ => (bessel_difference s (U δ i) (u i)).2.symm)

theorem lap_identity (b : Basis) (u : Data V) :
    realize (-1) (lap b u) = laplacian b (realize 1 u) := by
  rw [← realizeL_apply,lap,map_sum,laplacian]
  apply Finset.sum_congr rfl
  intro i _
  have h := b.orthonormal.1 i
  rw [realizeL_apply,← realize_local 1 h]
  simpa only [sub_self,zero_sub] using realize_local 0 h (localComponent (b i) u)

theorem gradDiv_identity (b : Basis) (u : Field) (i : Index) :
    realize (-1) (gradDiv b u i) = gradientDiv b (represent 1 u) i := by
  have hd : realize 0 (NonLocalLib.Kernel.RadialDerivative.div (tangent b) u) =
      ∑ j, ∂_{b j} (represent 1 u j) := by
    rw [← realizeL_apply,NonLocalLib.Kernel.RadialDerivative.div,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [realizeL_apply,tangent,sub_self,represent] using
      realize_local 1 (b.orthonormal.1 j) (u j)
  rw [gradientDiv,← hd]
  simpa only [zero_sub,gradDiv] using realize_local 0 (b.orthonormal.1 i)
    (NonLocalLib.Kernel.RadialDerivative.div (tangent b) u)

theorem identify (b : Basis) (κ μ : ℝ) (u : Field) :
    represent (-1) (firstLimit b μ u) = bondLimit b μ (represent 1 u) ∧
    represent (-1) (secondLimit b κ μ u) = pressureLimit b κ μ (represent 1 u) ∧
    represent (-1) (localOperator b κ μ u) = classicalOperator b κ μ (represent 1 u) := by
  refine ⟨?_,?_,?_⟩ <;> funext i
  · rw [represent,firstLimit,← realizeL_apply,map_smul,map_add,map_smul,
      realizeL_apply,realizeL_apply,lap_identity,gradDiv_identity]
    rfl
  · rw [represent,secondLimit,← realizeL_apply,map_smul,realizeL_apply,gradDiv_identity]
    rfl
  · rw [represent,localOperator,← realizeL_apply,map_add,map_smul,map_smul,
      realizeL_apply,realizeL_apply,lap_identity,gradDiv_identity]
    rfl

end NonLocalLib.Application.P4.Navier
