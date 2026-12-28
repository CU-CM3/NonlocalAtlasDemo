module

public import NonLocalLib.Application.I4FifthTesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# One exterior excitation fixes the complete state

The exterior datum is prescribed modulo the interior test closure.
On each observation set the potential term vanishes. Subtract the
known datum before regularizing to avoid a support assumption on it.
-/

@[expose] public section
noncomputable section
open MeasureTheory FourierTransform TemperedDistribution Real Set Filter Topology
open scoped SchwartzMap ComplexConjugate ENNReal
namespace NonLocalLib.Application.I4.Exterior
open NonLocalLib.Kernel RadialDerivative FractionalObservation I3.Moment I3.Exterior Optimality

variable {n : ℕ} {s : ℝ}
local notation "X" => Space n
variable {U W : Set (Space n)}

variable {W₁ W₂ : Set (Space n)} {u v f : Data (Space n)}

def Trace (s : ℝ) (U : Set X) (u f : Data X) := u - f ∈ space s U

theorem nontrivial_state (hs : 0 ≤ s) (hd : Disjoint U W₁) (hf : f ∈ space s W₁)
    (hn : f ≠ 0) (ht : Trace s U u f) : u ≠ 0 := by
  intro he
  have hu : f ∈ space s U := by
    rw [Trace,he,zero_sub] at ht
    exact neg_mem_iff.mp ht
  exact hn (FractionalObservation.separate hs hd hu hf)

theorem same_state [NeZero n] (hs : 0 < s) (hs' : s < 1) (ho : IsOpen W₂)
    (hne : W₂.Nonempty) (hd : Disjoint U W₂)
    (ht : Trace s U u f) (hv : Trace s U v f)
    (hdata : observe s W₂ u = observe s W₂ v) : u = v := by
  let x : space s U := ⟨u-f,ht⟩
  let y : space s U := ⟨v-f,hv⟩
  have he : fromTrial s U W₂ x = fromTrial s U W₂ y := by
    change observe s W₂ (u-f) = observe s W₂ (v-f)
    rw [map_sub,map_sub,hdata]
  have e := injective hs hs' ho hne hd he
  exact sub_left_inj.mp (show u-f = v-f from congrArg Subtype.val e)

theorem recover_state [NeZero n] (hs : 0 < s) (hs' : s < 1) (ho : IsOpen W₂)
    (hne : W₂.Nonempty) (hd : Disjoint U W₂) (ht : Trace s U u f)
    (w : ℝ → space s U)
    (hw : ∀ a > 0, IsMinOn (fun z : space s U =>
      ‖observe s W₂ z - (observe s W₂ u - observe s W₂ f)‖ ^ 2 +
      a * ‖z‖ ^ 2) univ (w a)) :
    Tendsto (fun a => (w a : Data X) + f) (𝓝[>] 0) (𝓝 u) := by
  have hg : ∀ a > 0, IsMinOn (objective s U W₂ (u-f) a) univ (w a) := by
    unfold objective
    simp only [map_sub]
    exact hw
  have hb := (exact_limit hs hs' ho hne hd (u-f) w hg).mpr ht
  simpa only [sub_add_cancel] using hb.add_const f

#print axioms same_state
#print axioms recover_state

end NonLocalLib.Application.I4.Exterior
