module

public import NonLocalLib.Application.E5CompanionLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Compact C¹ tests in the unweighted Dirichlet space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

namespace Companion
open E5Physical E5Harmonic Spectral Module E6TimePairing
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b τ : ℝ} {p : powers E} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder} {Φ : ℝ × (E × ℝ) → ℝ}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

def Derivatives (F : E × ℝ → ℝ) (Z : Dir E) :=
  ∀ i : Jets.Label E, ⇑(Jets.read i Z.val) =ᵐ[cylinder E]
    fun z => fderiv ℝ F z (Jets.basis E i)

theorem full_tests {F : E × ℝ → ℝ} (hd : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ Z : Dir E, Derivatives F Z ∧ HasTrace Z (fun x => F (x,0)) := by
  obtain ⟨Z,_,hg,Q,⟨a,ha,hq⟩,hr⟩ := Jets.smooth_field oneOrder hd hk
  have hz : Z.val ∈ Dir E := by
    unfold Dir
    rw [← same_sum E]
    exact Z.property
  let W : Dir E := ⟨Z.val,hz⟩
  have ht : Tendsto (fun n => realSum E (a n)) atTop (𝓝 Z.val) := by
    have h : Tendsto (fun n => Layer.realSum E oneOrder (a n)) atTop (𝓝 Z.val) :=
      tendsto_subtype_rng.mp ha
    exact h.congr' (Eventually.of_forall fun _ => DFunLike.congr_fun (same_sum E) _)
  have hw : Tendsto (fun n => intoClosure (realSum E) (a n)) atTop (𝓝 W) :=
    tendsto_subtype_rng.mpr ht
  have he : trace E W = Q := tendsto_nhds_unique (trace_tendsto hw) hq
  refine ⟨W,?_,hasTrace_of_represents (he.symm ▸ hr)⟩
  intro i
  refine (hg i).trans (Eventually.of_forall fun z => ?_)
  simp only [Jets.physical,Column.weight,sub_self,rpow_zero,sqrt_one,one_mul]

omit [Nontrivial E] in
theorem zero_field {F : E × ℝ → ℝ} {Z : Dir E} (h : Derivatives F Z)
    (hz : ∀ z, F z = 0) : Z = 0 := by
  have he : F = fun _ => 0 := funext hz
  subst F
  apply Subtype.ext
  apply Jets.ext_field
  intro i
  have hi : Jets.read i (0 : E5Physical.Field E) = 0 := by cases i <;> rfl
  change _ =ᵐ[cylinder E] ⇑(Jets.read i (0 : E5Physical.Field E))
  rw [hi]
  apply (h i).trans
  refine EventuallyEq.trans (Eventually.of_forall ?_) (Lp.coeFn_zero ℝ 2 (cylinder E)).symm
  intro z
  change fderiv ℝ (fun _ : E × ℝ => (0:ℝ)) z (Jets.basis E i) = 0
  rw [(hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) z).fderiv,zero_apply]

#print axioms full_tests
#print axioms zero_field

end Companion

end NonLocalLib.Application.E6Continue
