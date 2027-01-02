module

public import NonLocalLib.Kernel.PhaseBondLaw
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A constant interaction away from the diagonal

On zero-mean fields the operator is scalar multiplication. The proof
uses only square integrability and includes both domain conditions,
the pointwise integral and all form tests. The value on the diagonal
is irrelevant even in the presence of atoms.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ViscousPhase

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase DissipativePrimitive

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable [IsFiniteMeasure μ] {K : X → X → ℝ} {c : ℝ} {S : Set X}

structure UniformKernel (μ : Measure X) (K : X → X → ℝ) (c : ℝ) (S : Set X) : Prop where
  full : ∀ᵐ x ∂μ, x ∈ S
  away : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K x y = c

def part (u v : H μ) (z : X × X) := u z.1 * v z.1 - v z.1 * u z.2

theorem split_pair (u v : H μ) (hu : ∫ x, u x ∂μ = 0) :
    Integrable (part u v) (μ.prod μ) ∧
      (∫ z, part u v z ∂μ.prod μ) = μ.real univ * ⟪u,v⟫ := by
  have hi := ((Lp.memLp u).integrable_mul (Lp.memLp v)).comp_fst μ
  have hj := ((Lp.memLp v).integrable (by norm_num)).mul_prod
    ((Lp.memLp u).integrable (by norm_num))
  refine ⟨hi.sub' hj,?_⟩
  change (∫ z, (⇑u * ⇑v) z.1 - v z.1 * u z.2 ∂μ.prod μ) = _
  rw [integral_sub hi hj,integral_fun_fst,integral_prod_mul,hu,mul_zero,sub_zero,smul_eq_mul,
    L2.inner_def]
  simp only [Pi.mul_apply,Real.inner_apply]

theorem UniformKernel.formula (h : UniformKernel μ K c S) (u v : H μ)
    (hu : ∫ x, u x ∂μ = 0) :
    Integrable (increments K u v) (μ.prod μ) ∧
    ⟪(c*μ.real univ) • u,v⟫ = form K u v := by
  have he : increments K u v =ᵐ[μ.prod μ] fun z =>
      c / 2 * (part u v z + part u v z.swap) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.full,
      Measure.quasiMeasurePreserving_snd.ae h.full] with z hx hy
    by_cases hz : z.1 = z.2
    · simp [increments,part,hz,mul_comm]
    rw [increments,h.away z.1 hx z.2 hy hz]
    simp only [part,Prod.fst_swap,Prod.snd_swap]
    ring
  obtain ⟨hi,hp⟩ := split_pair u v hu
  have hs : Integrable (fun z => part u v z.swap) (μ.prod μ) :=
    Measure.measurePreserving_swap.integrable_comp_of_integrable hi
  refine ⟨Integrable.congr (Integrable.const_mul (hi.add hs) (c / 2)) he.symm,?_⟩
  rw [form,integral_congr_ae he,integral_const_mul,integral_add hi hs,integral_prod_swap,hp,
    real_inner_smul_left]
  ring

theorem UniformKernel.bonds (h : UniformKernel μ K c S) (u : H μ) (hu : ∫ x, u x ∂μ = 0) :
    Bonds K u ((c*μ.real univ) • u) := by
  refine ⟨(h.formula u u hu).1,?_,fun v _ => h.formula u v hu⟩
  filter_upwards [h.full,Lp.coeFn_smul (c*μ.real univ) u] with x hx he
  have ha : (fun y => K x y * (u x-u y)) =ᵐ[μ] fun y => c * (u x-u y) := by
    filter_upwards [h.full] with y hy
    by_cases hxy : x = y
    · simp [hxy]
    rw [h.away x hx y hy hxy]
  have hi := (Lp.memLp u).integrable (by norm_num)
  refine ⟨(((integrable_const (u x)).sub' hi).const_mul c).congr ha.symm,?_⟩
  rw [he,Pi.smul_apply,smul_eq_mul,integral_congr_ae ha,integral_const_mul,
    integral_sub (integrable_const _) hi,hu,integral_const,smul_eq_mul]
  ring

end NonLocalLib.Kernel.ViscousPhase
