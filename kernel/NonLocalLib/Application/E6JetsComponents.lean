module

public import NonLocalLib.Application.E6JetsWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Physical components of the weighted gradient of a tensor
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Jets

open E5Harmonic E5Physical Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {F : E × ℝ → ℝ} {r R σ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}

abbrev Label (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Option (Fin (finrank ℝ E))

def basis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Label E → E × ℝ
  | none => (0,1)
  | some i => (stdOrthonormalBasis ℝ E i,0)

def read (i : Label E) (A : E5Physical.Field E) : Scalar E :=
  match i with
  | none => A.ofLp.1
  | some j => A.ofLp.2 j

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem derivative (a : Atom E) (z d : E × ℝ) :
    fderiv ℝ (tensor a) z d = fderiv ℝ a.2.val z.1 d.1 * a.1.val z.2 +
      a.2.val z.1 * (d.2 * deriv a.1.val z.2) := by
  have h₁ := ((a.2.property.1.differentiable (by simp)) z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ))
  have h₂ := (a.1.diff z.2).hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ))
  have he := (h₁.mul h₂).fderiv
  change fderiv ℝ ((a.2.val ∘ Prod.fst) * (a.1.val ∘ Prod.snd)) z d = _
  rw [he]
  simp [mul_comm,add_comm]

omit [Nontrivial E] in
theorem part_rep {u : ℝ → ℝ} {v : E → ℝ} (hu : MemLp u 2 vertical) (hv : MemLp v 2 volume) :
    ⇑(part hu hv) =ᵐ[cylinder E] factor u v := (factor_mem hu hv).coeFn_toLp

omit [Nontrivial E] in
theorem single_gradient (hσ : σ ∈ Ioo (0:ℝ) 2) (a : Atom E) (i : Label E) :
    ⇑(read i (Layer.gradient hσ a.1 a.2)) =ᵐ[cylinder E]
      fun z => Column.weight σ z.2 * (jet (tensor a) z).2 (basis E i) := by
  cases i with
  | none =>
    apply (part_rep (Layer.weighted_mem hσ (a.1.smooth.continuous_deriv le_rfl) a.1.compact.deriv)
      (a.2.property.1.continuous.memLp_of_hasCompactSupport a.2.property.2)).trans
    exact Eventually.of_forall fun z => by
      simp only [factor,jet,Layer.weightedPart,basis,derivative,map_zero,zero_mul,zero_add,one_mul]
      ring
  | some i =>
    apply (part_rep (Layer.weighted_mem hσ a.1.smooth.continuous a.1.compact)
      (axis_mem a.2 i)).trans
    exact Eventually.of_forall fun z => by
      simp only [factor,jet,Layer.weightedPart,basis,derivative,zero_mul,mul_zero,add_zero,axis]
      ring

#print axioms single_gradient

end Jets

end NonLocalLib.Application.E6Continue
