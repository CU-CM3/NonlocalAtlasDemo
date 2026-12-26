module

public import NonLocalLib.Application.E5HarmonicEnergy
public import NonLocalLib.Application.E5HarmonicVanish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Energy completion of the upper half-space and the harmonic lift

The two coordinates record the weighted boundary trace and the residual
from the Dirichlet energy identity. The inherited product topology gives
the same completion as the sum of squared norms. The zero-residual lift
of every boundary state is proved to belong to this completion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Harmonic
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}

abbrev Ambient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :=
  Sobolev E oneOrder × Modes E

def elementary (p : Height) (f : tests E) : Ambient E :=
  (p.val 0 • face f,mode p f)

def upper (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :=
  (Submodule.span ℝ {z : Ambient E | ∃ p f, z = elementary p f}).topologicalClosure

theorem elementary_mem (p : Height) (f : tests E) : elementary p f ∈ upper E :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p,f,rfl⟩)

theorem upper_closed (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] :
    IsClosed (upper E : Set (Ambient E)) := isClosed_closure

theorem vertical_mode (p : Height) (hp : p.val 0 = 1) (f : tests E) :
    (0,mode p f) ∈ upper E := by
  let B := (upper E).comap (LinearMap.inr ℝ (Sobolev E oneOrder) (Modes E))
  have hclosed : IsClosed (B : Set (Modes E)) :=
    (upper_closed E).preimage (continuous_const.prodMk continuous_id)
  have hb : mode p f ∈ B.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,Submodule.mem_orthogonal]
    intro H hH
    apply annihilate H p _ f
    intro q hq g
    have h : mode p g - mode q g ∈ B := by
      change (0,mode p g - mode q g) ∈ upper E
      have he := (upper E).sub_mem (elementary_mem p g) (elementary_mem q g)
      simpa only [elementary,hp,hq,Prod.mk_sub_mk,sub_self] using he
    exact sub_eq_zero.mp ((inner_sub_right _ _ _).symm.trans
      ((Submodule.mem_orthogonal' B H).mp hH _ h))
  exact closure_minimal (subset_refl _) hclosed hb

theorem lift_test (f : tests E) : (face f,0) ∈ upper E := by
  let p := Height.sample 1 0
  have hp : p.val 0 = 1 := Height.sample_zero _ _
  have h := (upper E).sub_mem (elementary_mem p f) (vertical_mode p hp f)
  simpa only [elementary,hp,one_smul,Prod.mk_sub_mk,sub_zero,sub_self] using h

theorem lift_mem (W : Sobolev E oneOrder) : (W,0) ∈ upper E := by
  have hd : DenseRange (face (E := E)) := by
    have he : face (E := E) = ⇑(intoClosure (fourierMap E oneOrder)) :=
      funext (on_test oneOrder)
    rw [he]
    exact dense_image _
  have hc : IsClosed {z : Sobolev E oneOrder | (z,0) ∈ upper E} :=
    (upper_closed E).preimage (continuous_id.prodMk continuous_const)
  have h : range (face (E := E)) ⊆ {z : Sobolev E oneOrder | (z,0) ∈ upper E} := by
    rintro _ ⟨f,rfl⟩
    exact lift_test f
  exact closure_minimal h hc (hd W)

#print axioms lift_mem

end NonLocalLib.Application.E5Harmonic
