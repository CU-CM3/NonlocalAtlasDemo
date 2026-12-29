module
public import NonLocalLib.Application.AmbientSigned
public import NonLocalLib.Kernel.MeasureDetect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the interior signed derivative from C¹ tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.Slicing
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  {U : Set X} {L K : (X → ℝ) → ℝ} {σ τ : SignedMeasure X}

theorem Represents.ext (ho : IsOpen U) (h : Represents U L σ)
    (g : Represents U K τ) (he : ∀ φ, TestOn U φ → L φ = K φ) : σ = τ := by
  obtain ⟨_,m,rfl,hm⟩ := h
  obtain ⟨_,n,rfl,hn⟩ := g
  let := m.pos_finite
  let := m.neg_finite
  let := n.pos_finite
  let := n.neg_finite
  have hp := m.inside
  have hq := n.inside
  rw [_root_.add_apply,add_eq_zero] at hp hq
  have ha : m.pos + n.neg = n.pos + m.neg := by
    apply finite_test_ext ho
    · rw [_root_.add_apply,hp.1,hq.2,zero_add]
    · rw [_root_.add_apply,hq.1,hp.2,zero_add]
    intro φ hd hc ht
    have hz : TestOn U φ := ⟨hd,hc,ht⟩
    have hi (μ : Measure X) [IsFiniteMeasure μ] : Integrable φ μ :=
      hd.continuous.integrable_of_hasCompactSupport hc
    rw [integral_add_measure (hi _) (hi _), integral_add_measure (hi _) (hi _)]
    have hh := he φ hz
    rw [hm φ hz,hn φ hz] at hh
    linarith
  apply VectorMeasure.ext
  intro A hA
  rw [m.value hA,n.value hA]
  have hb := congrArg (fun s : Measure X => s.real A) ha
  change (m.pos + n.neg).real A = (n.pos + m.neg).real A at hb
  rw [measureReal_add_apply,measureReal_add_apply] at hb
  linarith

theorem Represents.unique (ho : IsOpen U)
    (h : Represents U L σ) (g : Represents U L τ) : σ = τ :=
  Represents.ext ho h g (fun _ _ => rfl)

#print axioms Represents.ext
#print axioms Represents.unique

end NonLocalLib.Application.BoundedTest
