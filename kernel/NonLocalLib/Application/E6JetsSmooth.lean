module

public import NonLocalLib.Application.E6JetsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The energy space equals the completion of compact smooth fields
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


omit [Nontrivial E] in
theorem ext_field {A B : E5Physical.Field E}
    (h : ∀ i, ⇑(read i A) =ᵐ[cylinder E] ⇑(read i B)) : A = B := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact Lp.ext (h none)
  apply WithLp.ofLp_injective 2
  exact funext fun i => Lp.ext (h (some i))

variable (E) (hσ : σ ∈ Ioo (0:ℝ) 2)

def smoothSpan (σ : ℝ) : Submodule ℝ (E5Physical.Field E) :=
  Submodule.span ℝ {Z | ∃ F : E × ℝ → ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
    ∀ i, ⇑(read i Z) =ᵐ[cylinder E] physical σ F (basis E i)}

omit [Nontrivial E] in
theorem smooth_image :
    (smoothSpace E).map (Layer.realSum E hσ) ≤ smoothSpan E σ := by
  suffices h : smoothSpace E ≤ (smoothSpan E σ).comap (Layer.realSum E hσ) from
    fun _ hx => by obtain ⟨a,ha,rfl⟩ := hx; exact h ha
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  change Layer.realSum E hσ (Finsupp.single a 1) ∈ smoothSpan E σ
  rw [Layer.real_one]
  refine Submodule.subset_span ⟨tensor a,?_,tensor_compact a,single_gradient hσ a⟩
  exact (a.2.property.1.comp contDiff_fst).mul (ha.comp contDiff_snd)

theorem all_tensors :
    LinearMap.range (Layer.realSum E hσ) ≤ (smoothSpan E σ).topologicalClosure := by
  rintro _ ⟨a,rfl⟩
  let D := (smoothSpan E σ).topologicalClosure
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact D.zero_mem
  | add a b ha hb => rw [map_add]; exact D.add_mem ha hb
  | single x r =>
    have h : Finsupp.single x r = r • Finsupp.single x (1:ℝ) := by simp
    rw [h,map_smul,Layer.real_one]
    apply D.smul_mem
    obtain ⟨Z,hZ,hg,_⟩ := smooth_field hσ (tensor_diff x) (tensor_compact x)
    have he : Layer.gradient hσ x.1 x.2 = Z.val :=
      ext_field (fun i => (single_gradient hσ x i).trans (hg i).symm)
    rw [he]
    exact closure_mono (smooth_image E hσ) hZ

theorem all_smooth : smoothSpan E σ ≤ Layer.Dir E hσ := by
  apply Submodule.span_le.mpr
  rintro B ⟨F,hd,hk,hB⟩
  obtain ⟨Z,_,hg,_⟩ := smooth_field hσ (hd.of_le (by simp)) hk
  have he : B = Z.val := ext_field (fun i => (hB i).trans (hg i).symm)
  rw [he]
  exact Z.property

/-- The completion of the physical weighted gradients of compact smooth
functions up to the boundary, without a tensor restriction. Multiplication
of the norm by the fixed positive square root of μσ has no effect on this
closed subspace. -/
theorem dir_eq_smooth : Layer.Dir E hσ = (smoothSpan E σ).topologicalClosure := by
  apply le_antisymm
  · exact closure_minimal (all_tensors E hσ) (show IsClosed
      ((smoothSpan E σ).topologicalClosure : Set (E5Physical.Field E)) from isClosed_closure)
  exact closure_minimal (all_smooth E hσ) (show IsClosed
    (Layer.Dir E hσ : Set (E5Physical.Field E)) from isClosed_closure)

#print axioms dir_eq_smooth

end Jets

end NonLocalLib.Application.E6Continue
