module

public import NonLocalLib.Application.C9CriticalSource
public import NonLocalLib.Application.C13RoundTwoBounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C13 · Finite local moments in the critical case
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Critical
open NonLocalLib.Application.C9 NonLocalLib.Application.C9.Critical
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.Translation Metric Real
open NonLocalLib.Application.C10.Inversion
variable {n : ℕ} {s p q : ℝ}
local notation "E" => Space n


variable [NeZero n] {g u : Space n → ℝ} {Ω : Set (Space n)} {M B C : ℝ}

-- claim: C13-t2-2@2
/-- The critical branch with quantitative whole-space control. The same
normalized reconstruction works for every finite moment order. -/
theorem finiteMoments (hp : 1 < p) (hq : 0 < q) (conj : p.HolderConjugate q)
    (hs : 0 < s) (hn : s < n) (he : (s-n)*q = -(n:ℝ))
    (mg : Measurable g) (l : Integrable (fun y => |g y|)) (mass : (∫ y, |g y|) ≤ B)
    (i : Integrable (fun y => |g y|^p)) (unit : (∫ y, |g y|^p) ≤ 1)
    (mu : Measurable u) (hM : 0 < M) (hΩ : volume Ω ≠ ⊤)
    (c : |C| ≤ M) (rep : u =ᵐ[volume.restrict Ω] scaledPotential s C g) :
    ∀ r : ℝ, 1 ≤ r → IntegrableOn (fun x => |u x| ^ r) Ω ∧
      (∫ x in Ω, |u x| ^ r) ≤
        ((M * (B + exponentialScale n p q)) ^ r * (r/q) ^ (r/q)) * allowance n s Ω := by
  intro r hr
  obtain ⟨j,b⟩ := exponential hp hq conj hs hn he mg l mass i unit mu hM hΩ c rep
  have hb := (integral_nonneg fun y => abs_nonneg (g y)).trans mass
  exact NonLocalLib.Application.C13.criticalMoments mu (mul_pos hM
    (add_pos_of_nonneg_of_pos hb (scale_pos hp n q))) (zero_lt_one.trans_le hr) hq j b

#print axioms finiteMoments

end NonLocalLib.Application.C13.Critical
