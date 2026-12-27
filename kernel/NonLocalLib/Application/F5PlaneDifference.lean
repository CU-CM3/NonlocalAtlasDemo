module

public import NonLocalLib.Application.F5PlaneSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of the planar equation under taking differences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}
local notation "vol" => (volume : Measure H)


variable [Nontrivial H]

omit [Nontrivial H] in
theorem Harmonic.neg (hf : Harmonic s α f) : Harmonic s α (-f) :=
  ⟨hf.con.neg,hf.growth.neg,hf.minus,by simpa using hf.plus⟩

omit [Nontrivial H] in
theorem Harmonic.shift (ha : 0 ≤ α) (ha' : α ≤ 1) (hf : Harmonic s α f)
    (x : H) : Harmonic s α (fun w => f (x+w)) :=
  ⟨by have := hf.con; fun_prop,hf.growth.shift ha ha' x,hf.plus.shift x,hf.minus.shift x⟩

theorem Harmonic.add (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (hg : Harmonic s α g) : Harmonic s α (f+g) := by
  refine ⟨hf.con.add hg.con,hf.growth.add hg.growth,
    Sub.add hs hs' ha ha' hf.con hf.growth hf.plus hg.con hg.growth hg.plus,?_⟩
  rw [neg_add]
  exact Sub.add hs hs' ha ha' hf.con.neg hf.growth.neg hf.minus hg.con.neg hg.growth.neg hg.minus

def diff (h : H) (f : H → ℝ) (x : H) : ℝ := f (x+h) - f x

theorem Harmonic.delta (hs : 0 < s) (hs' : s < 1) (ha : 0 ≤ α) (ha' : α < s)
    (hf : Harmonic s α f) (h : H) : Harmonic s α (diff h f) := by
  have eq : diff h f = (fun w => f (h+w)) + (-f) := by
    ext w
    simp [diff,sub_eq_add_neg,add_comm]
  rw [eq]
  exact Harmonic.add hs hs' ha ha' (hf.shift ha (ha'.trans hs').le h) hf.neg

end NonLocalLib.Application.F5.Planar
