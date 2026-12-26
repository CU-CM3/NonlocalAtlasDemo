module

public import NonLocalLib.Application.E6ContinuePlancherel
public import NonLocalLib.Application.E6EulerCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Smooth real tests and the jump completion

The real linear map sends a test to its difference on ordered pairs.
Its range is exactly the smooth subspace used in the weak formulation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

/-- The full smooth compact real test space. -/
def tests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := fun ha hb => ⟨ha.1.add hb.1,ha.2.add hb.2⟩
  smul_mem' := fun r _ h => ⟨h.1.const_smul r,h.2.comp_left (g := (r • ·)) (smul_zero r)⟩

abbrev bond (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Nontrivial E] (σ : ℝ) := jumps (volume : Measure E) σ (coefficient E σ)

def difference (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) : Energy (bond E σ) :=
  Classical.choose (E6EulerCore.smooth (μ := volume) hσ (coefficient_pos hσ)
    f.property.2 f.property.1)

theorem difference_lift (hσ : σ ∈ Ioo (0:ℝ) 2) (f : tests E) :
    Lift (bond E σ) f.val (difference hσ f) :=
  Classical.choose_spec (E6EulerCore.smooth (μ := volume) hσ (coefficient_pos hσ)
    f.property.2 f.property.1)

def spatial (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hσ : σ ∈ Ioo (0:ℝ) 2) : tests E →ₗ[ℝ] Energy (bond E σ) where
  toFun := difference hσ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(difference_lift hσ (f+g)).rep,
      Lp.coeFn_add (difference hσ f) (difference hσ g),
      (difference_lift hσ f).rep,(difference_lift hσ g).rep] with z h h' hf hg
    rw [h,h',Pi.add_apply,hf,hg]
    change inc (f.val+g.val) z = _
    simp only [inc,Pi.add_apply]
    ring
  map_smul' r f := by
    rw [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [(difference_lift hσ (r • f)).rep,Lp.coeFn_smul r (difference hσ f),
      (difference_lift hσ f).rep] with z h h' hf
    rw [h,h',Pi.smul_apply,hf]
    change inc (r • f.val) z = _
    simp only [inc,Pi.smul_apply,smul_sub]

theorem spatial_range (hσ : σ ∈ Ioo (0:ℝ) 2) :
    LinearMap.range (spatial E hσ) = Density.core (bond E σ) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨f,rfl⟩
    exact Submodule.subset_span ⟨f.val,f.property.1,f.property.2,difference_lift hσ f⟩
  · rintro G ⟨w,hd,hk,hw⟩
    exact ⟨⟨w,hd,hk⟩,unique_jump (difference_lift hσ ⟨w,hd,hk⟩) hw⟩

section Completion
variable {D X : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup X]
    [NormedSpace ℝ X] (T : D →ₗ[ℝ] X)

def intoClosure : D →ₗ[ℝ] (LinearMap.range T).topologicalClosure :=
  (Submodule.inclusion (LinearMap.range T).le_topologicalClosure).comp T.rangeRestrict

theorem dense_image : DenseRange (intoClosure T) := by
  have hd : DenseRange (Set.inclusion (show (LinearMap.range T : Set X) ⊆
      ((LinearMap.range T).topologicalClosure : Set X) from subset_closure)) :=
    (denseRange_inclusion_iff _).mpr (by exact subset_rfl)
  have hs : Function.Surjective T.rangeRestrict :=
    LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict T)
  exact hd.comp hs.denseRange (continuous_inclusion _)

end Completion

end Spectral

end NonLocalLib.Application.E6Continue
