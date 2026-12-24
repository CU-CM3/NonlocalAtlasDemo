module

public import NonLocalLib.Application.C9CriticalLocal
public import NonLocalLib.Application.C9CriticalTail
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# C9 · Quantitative critical exponential bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Critical
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology

open NonLocalLib.Kernel.Translation Metric Real
open NonLocalLib.Application.C10.Inversion
variable {n : ℕ} {s p q : ℝ}
local notation "E" => Space n


variable [NeZero n] {g u : Space n → ℝ} {Ω : Set (Space n)} {M B C : ℝ}

-- claim: C9-t1-10@2
/-- A quantitative version of the critical estimate on finite-measure
sets for signed Riesz sources with controlled L¹ mass. No bound on an
exponential integral is part of the input. -/
theorem exponential (hp : 1 < p) (hq : 0 < q) (conj : p.HolderConjugate q)
    (hs : 0 < s) (hn : s < n) (he : (s-n)*q = -(n:ℝ))
    (mg : Measurable g) (l : Integrable (fun y => |g y|)) (mass : (∫ y, |g y|) ≤ B)
    (i : Integrable (fun y => |g y|^p)) (unit : (∫ y, |g y|^p) ≤ 1)
    (mu : Measurable u) (hM : 0 < M) (hΩ : volume Ω ≠ ⊤)
    (c : |C| ≤ M) (rep : u =ᵐ[volume.restrict Ω] scaledPotential s C g) :
    IntegrableOn (critical q (M * (B + exponentialScale n p q)) u) Ω ∧
    (∫ x in Ω, critical q (M * (B + exponentialScale n p q)) u x) ≤ allowance n s Ω := by
  have m : Measurable (fun y => |g y|) := by simpa only [Real.norm_eq_abs] using mg.norm
  have b := (integral_nonneg fun y => abs_nonneg (g y)).trans mass
  exact localized b hp hq conj hs hn he m (fun _ => abs_nonneg _) i unit mu hM hΩ
    (represented hs hn hp mg l mass i unit c rep)

#print axioms exponential

end NonLocalLib.Application.C9.Critical
