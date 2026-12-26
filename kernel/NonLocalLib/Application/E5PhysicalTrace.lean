module

public import NonLocalLib.Application.E5PhysicalCoordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Extension of the trace and the height residual by continuity

The transformed physical completion agrees with the closure of
elementary pairs. We also record the pairing with a physical test.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Physical
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


variable (E)

def forget : Pair E ≃L[ℝ] Ambient E :=
  WithLp.prodContinuousLinearEquiv 2 ℝ _ _

def values : Dir E →L[ℝ] Ambient E :=
  (forget E).toContinuousLinearMap.comp
    ((Chart E).subtypeL.comp (coordinates E).toContinuousLinearEquiv.toContinuousLinearMap)

def trace : Dir E →L[ℝ] Sobolev E oneOrder :=
  (ContinuousLinearMap.fst ℝ _ _).comp (values E)

def residual : Dir E →L[ℝ] Modes E :=
  (ContinuousLinearMap.snd ℝ _ _).comp (values E)

variable {E}

theorem pair_values (a : SumTest E) : forget E (pairSum E a) ∈ upper E := by
  induction a using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | single z r =>
    rw [pairSum,Finsupp.linearCombination_single,map_smul]
    exact (upper E).smul_mem _ (elementary_mem z.1 z.2)

theorem image_subset (Z : Chart E) : forget E Z.val ∈ upper E := by
  have hc : IsClosed ((forget E) ⁻¹' (upper E : Set (Ambient E))) :=
    (upper_closed E).preimage (forget E).continuous
  exact closure_minimal (show (LinearMap.range (pairSum E) : Set (Pair E)) ⊆
    (forget E) ⁻¹' (upper E : Set (Ambient E)) from by
      rintro _ ⟨a,rfl⟩
      exact pair_values a) hc Z.property

theorem image_superset {z : Ambient E} (hz : z ∈ upper E) :
    (forget E).symm z ∈ Chart E := by
  let Q := (Chart E).comap (forget E).symm.toLinearEquiv.toLinearMap
  have hc : IsClosed (Q : Set (Ambient E)) :=
    (show IsClosed (Chart E : Set (Pair E)) from isClosed_closure).preimage (forget E).symm.continuous
  have hi : Submodule.span ℝ {z : Ambient E | ∃ p f, z = elementary p f} ≤ Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,f,rfl⟩
    apply Submodule.le_topologicalClosure (LinearMap.range (pairSum E))
    exact ⟨_,pair_one (p,f)⟩
  exact closure_minimal hi hc hz

theorem values_in (W : Dir E) : (trace E W,residual E W) ∈ upper E :=
  image_subset (coordinates E W)

theorem trace_sum (a : SumTest E) :
    trace E (intoClosure (realSum E) a) =
      intoClosure (fourierMap E oneOrder) (traceSum E a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single z r =>
    have h : Finsupp.single z r = r • Finsupp.single z (1:ℝ) := by simp
    rw [h,map_smul,map_smul,map_smul,map_smul,trace_one,map_smul]
    congr 1
    change (forget E (coordinates E (intoClosure (realSum E) (Finsupp.single z 1))).val).1 = _
    rw [coordinates_sum]
    change (forget E (pairSum E (Finsupp.single z 1))).1 = _
    rw [pair_one,← on_test]
    rfl

def field (p : Height) (u : tests E) : Dir E :=
  intoClosure (realSum E) (Finsupp.single (p,u) 1)

omit [Nontrivial E] in
theorem field_val (p : Height) (u : tests E) :
    (field p u).val = gradient p u :=
  real_one (p,u)

theorem coordinates_inner (A B : Dir E) :
    ⟪(coordinates E A).val,(coordinates E B).val⟫ = ⟪A,B⟫ := by
  have h (Z : Dir E) : ‖(coordinates E Z).val‖ = ‖Z‖ := (coordinates E).norm_map Z
  have he : ‖(coordinates E A).val + (coordinates E B).val‖ ^ 2 = ‖A+B‖ ^ 2 := by
    have h' := h (A+B)
    rw [map_add] at h'
    exact congrArg (· ^ 2) h'
  rw [norm_add_sq_real,norm_add_sq_real,h A,h B] at he
  linarith only [he]

theorem field_pair (p : Height) (u : tests E) (W : Dir E) :
    ⟪field p u,W⟫ =
      ⟪p.val 0 • face u,trace E W⟫ + ⟪mode p u,residual E W⟫ := by
  rw [← coordinates_inner,field,coordinates_sum]
  change ⟪pairSum E (Finsupp.single (p,u) 1),(coordinates E W).val⟫ = _
  rw [pair_one]
  rfl

#print axioms trace_sum
#print axioms field_pair

end NonLocalLib.Application.E5Physical
