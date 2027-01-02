module

public import NonLocalLib.Application.P2ShearHistory
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · Proposition 7.1 and the distinct rate question
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.SliceIntegral

def Instantaneous : Prop :=
  ∀ {B : Set Vec3} {δ : ℝ} {ρ : Vec3 → ℝ} {a b : Vec3 → Vec3}
    {f : Vec3 → Vec3 → Vec3}, Bornology.IsBounded B →
    IntegrableOn (uncurry f) (incident δ) ((volumeOn B).prod (volumeOn B)) →
    Integrable b (volumeOn B) →
    Motion (volumeOn B) (fun x => ball x δ) (localize δ f) ρ a b →
    (∫ x, ρ x • a x ∂volumeOn B) = ∫ x, b x ∂volumeOn B

def ImpulseLaw (T : ℝ) : Prop :=
  ∀ {μ : Measure Vec3} [IsFiniteMeasure μ] {δ : ℝ} {ρ : Vec3 → ℝ}
    {v a b : ℝ → Vec3 → Vec3} {f : ℝ → Vec3 → Vec3 → Vec3},
    ForceHistory μ T δ ρ v a b f → ∀ t ∈ Icc 0 T,
    let P := resultant μ (weighted ρ v)
    let F := resultant μ b
    Integrable (weighted ρ v t) μ ∧
    resultant μ (weighted ρ a) t = F t ∧
    P t = P 0 + (∫ s in (0:ℝ)..t, F s) ∧
    (HasDerivWithinAt P (F t) (Icc 0 T) t ↔
      Tendsto (Average F t) (𝓝[Icc 0 T \ {t}] t) (𝓝 (F t))) ∧
    (ContinuousWithinAt F (Icc 0 T) t → HasDerivWithinAt P (F t) (Icc 0 T) t) ∧
    (t ∈ Ioo 0 T → ContinuousAt F t → HasDerivAt P (F t) t)

open NonLocalLib.Application.P2.Slab

-- claim: P2-result-2@2
/-- Published (28)–(33). The unqualified assertion is instantaneous.
Time integration uses an integrable force history and the derivative
at a prescribed time has an exact average criterion. The unit shear
separates all three statements even for an elastic law. -/
theorem momentum_law {T : ℝ} (ht : 0 < T) :
    Instantaneous ∧ ImpulseLaw T ∧ PointwiseMotion ∧
    (∀ t ∈ Icc 0 T, resultant Slab.μ velocity t =
      ∫ s in (0:ℝ)..t, resultant Slab.μ loading s) ∧
    resultant Slab.μ loading 0 = 0 ∧
    HasDerivAt (resultant Slab.μ velocity) ((2:ℝ) • axis) 0 ∧
    ¬ HasDerivWithinAt (resultant Slab.μ velocity) (resultant Slab.μ loading 0) (Icc 0 T) 0 := by
  obtain ⟨hm,_,_,_,hi,h₀,hd,hn,_⟩ := exceptional_rate ht
  refine ⟨?_,?_,hm,hi,h₀,hd,hn⟩
  · exact fun hb hf he ha => formula31 hb hf he ha
  · intro μ _ δ ρ v a b f h t hs
    exact ⟨(impulse h hs).1,force_equality h hs,(impulse h hs).2,rate_test h hs⟩

#print axioms momentum_law

end NonLocalLib.Application.P2.Body
