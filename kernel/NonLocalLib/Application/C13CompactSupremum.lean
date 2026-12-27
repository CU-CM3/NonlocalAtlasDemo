module

public import NonLocalLib.Application.C13CompactRange
public import NonLocalLib.Application.C13CompactUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The supercritical endpoint by the fractional Morrey theorem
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

theorem endpoint (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (o : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hz : XS s z) (hZ : ∀ i, XS s (Z i)) (h : WeakLimit Z z)
    (hf : ∀ i, fixed Ω u (Z i)) (hu : fixed Ω u z) (hgt : (n:ℝ) < s*p) :
    Vanishes ⊤ (errors Z z) := by
  have t := global_limit hs hl hp o hb hz hZ h hf hu
  obtain ⟨M,hM,hm⟩ := C9.Morrey.morrey_graph hs hl hp hgt
  let L := (forward n hs hl hp).comp (backward n hs hl hp)
  obtain ⟨K,hK,hk⟩ := (h.diff.map L).bound
  refine uniform (one_pos.trans hp) (C9.Morrey.power_pos (conj_ex hp) hgt)
    (mul_nonneg hM.le hK.le) (fun _ => Lp.memLp _) t ?_
  intro i
  have hi := graph_sub hs hl hp (hZ i) hz
  obtain ⟨v,_,hv,b⟩ := hm _ hi
  refine ⟨v,hv,fun x y => (b x y).trans ?_⟩
  have eq : L (Z i-z) = (Z i-z).snd :=
    (forward_eq hs hl hp _).symm.trans (congrArg WithLp.snd (left hs hl hp hi))
  have le : ‖(Z i-z).snd‖ ≤ K := by rw [← eq];exact hk i
  rw [mul_right_comm M K]
  exact mul_le_mul_of_nonneg_left le (by positivity)

end NonLocalLib.Application.C13.Compact
