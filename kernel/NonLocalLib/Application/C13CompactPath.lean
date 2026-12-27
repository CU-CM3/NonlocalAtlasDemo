module

public import NonLocalLib.Application.C13CompactRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the vector graph and of exterior data along variations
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

open C13.Piola C13.Variation
local notation "M" => MatrixSpace n
variable {U V g : Space n → Space n} {A B : Space n → MatrixSpace n}
  {W : Density n} {α : ℝ} {h₀ : Space n → ℝ}

theorem Rows.line (hu : Rows s p U A) (hv : Rows s p V B)
    (hs : 0 < s) (hl : s < 1) (hp : 1 < p) (t : ℝ) :
    Rows s p (U + t • V) (A + t • B) := by
  intro i
  obtain ⟨z,hz,he,hd⟩ := hu i
  obtain ⟨w,hw,he',hd'⟩ := hv i
  refine ⟨_,graph_line hs hl hp hz hw t,?_,?_⟩
  · rw [WithLp.add_fst,WithLp.smul_fst]
    filter_upwards [he,he',Lp.coeFn_add z.fst (t • w.fst),Lp.coeFn_smul t w.fst]
      with x hx hx' ha hm
    rw [ha,Pi.add_apply,hm,hx,Pi.smul_apply,hx']
    rfl
  rw [WithLp.add_snd,WithLp.smul_snd]
  filter_upwards [hd,hd',Lp.coeFn_add z.snd (t • w.snd),Lp.coeFn_smul t w.snd]
    with x hx hx' ha hm
  intro j
  simp only [ha,Pi.add_apply,hm,Pi.smul_apply]
  change A x (i,j) + t * B x (i,j) = -(z.snd x j + t * w.snd x j)
  rw [hx j,hx' j,mul_neg,neg_add]

def InClass (s p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)] (Ω : Set X)
    (g U : X → X) (A : X → M) :=
  Rows s p U A ∧ U =ᵐ[volume.restrict Ωᶜ] g

theorem InClass.shift (h : InClass s p Ω g U A) (o : IsOpen Ω)
    (hs : 0 < s) (hl : s < 1) (hp : 1 < p)
    (d : ContDiff ℝ ∞ V) (k' : HasCompactSupport V)
    (z : ∀ x ∈ Ωᶜ, V x = 0) (t : ℝ) :
    InClass s p Ω g (U+t • V) (A+t • testGradient s V) := by
  refine ⟨h.1.line (rows_test hs hl hp d k') hs hl hp t,?_⟩
  filter_upwards [ae_restrict_mem o.measurableSet.compl,h.2] with x hx he
  rw [Pi.add_apply,Pi.smul_apply,z x hx,smul_zero,add_zero,he]

end NonLocalLib.Application.C13.Compact
