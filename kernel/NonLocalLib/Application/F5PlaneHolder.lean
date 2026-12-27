module

public import NonLocalLib.Application.F5PlaneOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform interior square-root continuity for normalized solutions
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)

variable {L : ℝ}
variable [Nontrivial H]

def constant (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (s α : ℝ) :=
  max 16 (((∫ z : H, budget s α z) + 1)/gain H s + 1)

omit [Nontrivial H] in
theorem constant_large (s α : ℝ) : 16 ≤ constant H s α := le_max_left _ _

theorem modulus (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (hb : ∀ z, |f z| ≤ gauge α z) (hh : ‖h‖ ≤ 1) :
    f 0 - f h ≤ constant H s α * Real.sqrt ‖h‖ := by
  by_contra! hu
  have hl := constant_large (H:=H) s α
  obtain ⟨a,b,p⟩ := high_exists ha hb hf.con hl hh hu
  have m := (le_div_iff₀ (gain_pos (H:=H) s)).mpr
    (p.bound hs hs' ha ha' hf hb (by linarith))
  have : ((∫ z : H, budget s α z) + 1)/gain H s + 1 ≤ constant H s α := le_max_right _ _
  linarith

theorem holder (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (hb : ∀ z, |f z| ≤ gauge α z) (hh : ‖h‖ ≤ 1) :
    |f h - f 0| ≤ constant H s α * Real.sqrt ‖h‖ := by
  have m := modulus hs hs' ha ha' hf hb hh
  have w := modulus hs hs' ha ha' hf.neg (fun z => by simpa using hb z) hh
  simp only [Pi.neg_apply] at w
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms holder

end NonLocalLib.Application.F5.Planar
