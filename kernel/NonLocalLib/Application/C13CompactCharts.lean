module

public import NonLocalLib.Application.C13CompactSemigroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous linear maps of the fractional graph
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

def forward (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) (hp : 1 < p) :
    LpR n p →L[ℝ] LpV n p :=
  ∑ i, (insertV i).comp (control_D n hs hl hp i).extendP

theorem forward_eq (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (w : LpR n p) :
    (chart n hs hl hp w).snd = forward n hs hl hp w := by
  let ev : (LpR n p →L[ℝ] LpV n p) →+ LpV n p :=
    { toFun := fun T => T w, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change _ = ev (∑ i, (insertV i).comp (control_D n hs hl hp i).extendP)
  rw [map_sum]
  rfl

def backward (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1) (hp : 1 < p) :
    Graph n p →L[ℝ] LpR n p where
  toFun z := recover n hs hl hp (unpack z)
  map_add' z w := by
    simp only [recover,unpack,WithLp.add_fst,WithLp.add_snd,map_add,Finset.sum_add_distrib]
    exact add_add_add_comm ..
  map_smul' c z := by
    simp only [recover,unpack,WithLp.smul_fst,WithLp.smul_snd,map_smul,Finset.smul_sum,smul_add,RingHom.id_apply]
  cont := (recover_cont hs hl hp).comp unpack_cont

theorem left (hs : 0 < s) (hl : s < 1) (hp : 1 < p) {z : Graph n p}
    (h : XS s z) : chart n hs hl hp (backward n hs hl hp z) = z := by
  obtain ⟨w,rfl⟩ := (closure_eq hs hl hp).le h
  change chart n hs hl hp (recover n hs hl hp (unpack (assemble (graphMap n hs hl hp w)))) = _
  rw [unpack_assemble,(retract hs hl hp w)]

end NonLocalLib.Application.C13.Compact
