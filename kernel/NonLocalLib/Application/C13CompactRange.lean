module

public import NonLocalLib.Application.C13CompactGlobal
public import NonLocalLib.Application.C13CompactAbove
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence for every permitted finite exponent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω : Set (Space n)}

variable [Fact (1 ≤ ENNReal.ofReal p)] [NeZero n]

variable {S D : Set (Space n)} {B : ℝ} {z : Graph n p} {Z : ℕ → Graph n p}

def errors (Z : ℕ → Graph n p) (z : Graph n p) (i : ℕ) : X → ℝ := (Z i-z).fst

theorem finite (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (o : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hf : ∀ i, fixed Ω u (Z i)) (hu : fixed Ω u z)
    (hq : 1 ≤ q) (hsub : s*p < n → q < starP n s p) :
    Vanishes (ENNReal.ofReal q) (errors Z z) := by
  have t := global_limit hs hl hp o hb hz hZ h hf hu
  have hi (i) : InP p (errors Z z i) := Lp.memLp _
  rcases le_or_gt q p with hle|hlt
  · exact below o.measurableSet hb.measure_lt_top.ne (one_pos.trans_le hq) hle
      (fun i => supported o (hf i) hu) hi t
  obtain ⟨r,hr,hq'⟩ : ∃ r, q < r ∧ (s*p < n → r ≤ starP n s p) := by
    by_cases d : s*p < n
    · exact ⟨_,hsub d,fun _ => le_rfl⟩
    exact ⟨q+1,by linarith,fun he => (d he).elim⟩
  obtain ⟨_,_,hh⟩ := stronger hs hl hp hz hZ h (hlt.trans hr) hq'
  exact above (one_pos.trans hp) hlt hr hi t hh

omit [NeZero n] [Fact (1 ≤ ENNReal.ofReal p)] in
theorem differences {Q : ℝ≥0∞} (h : Vanishes Q (errors Z z)) :
    Vanishes Q (fun i x => (Z i).fst x - z.fst x) := by
  have e (i) : errors Z z i =ᵐ[volume] (fun x => (Z i).fst x - z.fst x) :=
    Lp.coeFn_sub (Z i).fst z.fst
  exact ⟨fun i => (h.1 i).ae_eq (e i),
    h.2.congr' (Eventually.of_forall fun i => eLpNorm_congr_ae (e i))⟩

end NonLocalLib.Application.C13.Compact
