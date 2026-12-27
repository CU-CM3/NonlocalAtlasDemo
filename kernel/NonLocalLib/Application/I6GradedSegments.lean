module

public import NonLocalLib.Application.I6GradedProfiles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Values and derivatives of the assembled vertical increments
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal RealInnerProductSpace Classical ContDiff

open H7Continue Reference
variable {d N M k : ℕ} {h C A ρ s Y γ a b r t : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {H F E Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup Z]
    {B : Base H F} {U : Submodule ℝ F} {W : Submodule ℝ H}
    {y : ℝ} {u v : F}
open NonLocalLib.Kernel.Extension
namespace Cylinder

variable {L : ℕ → ℝ} {w : ℕ → F} {n i j : ℕ}

def raw (B : Base H F) (s a b : ℝ) (u v : F) (y : ℝ) :=
  ramp B s b (Base.velocity a b u v) y - ramp B s a (Base.velocity a b u v) y

theorem raw_high (B : Base H F) (hab : a < b) (hy : b < y) (s : ℝ) (u v : F) :
    raw B s a b u v y = 0 := by
  simp [raw,ramp,not_le.mpr hy,not_le.mpr (hab.trans hy)]

theorem raw_low (B : Base H F) (hab : a < b) (hy : y ≤ a) (s : ℝ) (u v : F) :
    raw B s a b u v y = factor s y • WithLp.toLp 2 (u-v,(0:H)) := by
  rw [raw,ramp,ramp,ite_eq_left (hy.trans hab.le),ite_eq_left hy,← smul_sub]
  congr 1
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub]
  ext
  · change (y-b) • _ - (y-a) • _ = _
    rw [← sub_smul,sub_sub_sub_cancel_left,endpoint hab]
  exact sub_self _

theorem raw_here (B : Base H F) (hab : a < b) (hy : y ∈ Ioc a b) (s : ℝ) (u v : F) :
    raw B s a b u v y = factor s y • WithLp.toLp 2
      (Base.point a b y u v - v,B.inc (Base.velocity a b u v)) := by
  rw [raw,ramp,ramp,ite_eq_left hy.2,ite_eq_right (not_le.mpr hy.1),sub_zero]
  congr 1
  apply WithLp.ofLp_injective 2
  ext
  · change (y-b) • _ = Base.point a b y u v - v
    rw [show y-b = (a-b)+(y-a) by ring,add_smul,endpoint hab,Base.point,
      Base.velocity,smul_smul,div_eq_mul_inv]
    abel
  rfl

theorem increment_rep (B : Base H F) (S : Scale s Y) (L : ℕ → ℝ) (w : ℕ → F) (i : ℕ) :
    ⇑(increment B S L i w) =ᵐ[measure Y] raw B s (L i) (L (i+1)) (w i) (w (i+1)) := by
  let v := Base.velocity (L i) (L (i+1)) (w i) (w (i+1))
  apply (Lp.coeFn_sub (atom B S (L (i+1)) v) (atom B S (L i) v)).trans
  filter_upwards [atom_rep B S (L (i+1)) v,atom_rep B S (L i) v] with y hy hy'
  rw [Pi.sub_apply,hy,hy']
  rfl

end Cylinder

end NonLocalLib.Application.I6.Graded
