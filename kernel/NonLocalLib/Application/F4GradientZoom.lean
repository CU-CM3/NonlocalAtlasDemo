module

public import NonLocalLib.Application.F4GradientDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, scaled interior estimates for the perturbed extremal inequalities

Adding a constant permits reuse of the exact scaling result for
nonnegative viscosity supersolutions. Removing the constant afterward
recovers the signed inequalities without a change of source.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L κ a b s σ : ℝ}
  {u v f g q : Space n → ℝ} {x y z h k : Space n} {Ω : Set (Space n)}
  {K : Set (Space n → ℝ)} {W : Space n → ℝ} {I : Operator n}

open NonLocalLib.Kernel.Pucci

theorem Lower.zoom_local [NeZero n] (hu : Lower a b σ C u Ω) (hb : ∀ z, |u z| ≤ B)
    (hσ : σ ∈ Ioo 0 2) (hC : 0 ≤ C) (hd : 0 < d) (hd' : d ≤ 1)
    (hx : ball x d ⊆ Ω) : Lower a b σ C (atScale u x d 1) (ball 0 1) := by
  let v := recenter u x (-B)
  have hv : Lower a b σ C v (ball 0 d) := hu.recentered hx _
  have hn (z : X) : 0 ≤ v z := sub_nonneg.mpr (abs_le.mp (hb (x+z))).1
  have hb' (z : X) : |v z| ≤ 2*B := by
    rw [abs_of_nonneg (hn z)]
    unfold v recenter
    linarith [(abs_le.mp (hb (x+z))).2]
  have hs : Supersolution a b σ C d v :=
    ⟨datum_of_bound hv.meas hb',hn,hv.lsc,
      fun _ hw _ hr hr' _ hq he ht => (hv.tests _ hw _ hr hr' _ hq he ht).2⟩
  have hdom : ∀ z ∈ ball (0:X) 1, 0+d • z ∈ ball (0:X) d := by
    intro z hz
    rw [zero_add,mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hd.le]
    exact mul_lt_of_lt_one_right hd (by simpa using hz)
  have hc : d^σ*1*C ≤ C := by
    rw [mul_one]
    exact mul_le_of_le_one_left hC (Real.rpow_le_one hd.le hd' hσ.1.le)
  have hv' := hs.scale hd one_pos hdom hc
  have h := (lower_of_bounded hσ.1 hσ.2 hv'.data hv'.lsc hv'.lower).lift B
  have he : liftBy (atScale v 0 d 1) B = atScale u x d 1 := by
    ext z
    simp [v,liftBy,atScale,recenter]
  rwa [he] at h

/-- The uniform conclusion of Theorem 12.1 for signed lower tests. -/
def UnitEstimate (n : ℕ) (a b s α D : ℝ) :=
  ∀ σ ∈ Ico s 2, ∀ C : ℝ, 0 ≤ C → ∀ B : ℝ, ∀ u : Space n → ℝ,
  (∀ z, |u z| ≤ B) → Lower a b σ C u (ball 0 1) → Lower a b σ C (-u) (ball 0 1) →
  ∀ x ∈ ball (0:Space n) (1/2), ∀ y, |u x-u y| ≤ D*(B+C)*dist x y^α

theorem UnitEstimate.scaled [NeZero n] (h : UnitEstimate n a b s α D)
    (hs : 0 < s) (hσ : σ ∈ Ico s 2) (hC : 0 ≤ C) (hd : 0 < d) (hd' : d ≤ 1)
    (hu : Lower a b σ C u Ω) (hv : Lower a b σ C (-u) Ω)
    (hb : ∀ z, |u z| ≤ B) (hx : ball x d ⊆ Ω) (y : X) :
    |u x-u y| ≤ D*(B+C)*(d⁻¹)^α*dist x y^α := by
  have hσ' : σ ∈ Ioo 0 2 := ⟨hs.trans_le hσ.1,hσ.2⟩
  have hl := hu.zoom_local hb hσ' hC hd hd' hx
  have hh := hv.zoom_local (B := B) (fun z => by simpa using hb z) hσ' hC hd hd' hx
  have he : atScale (-u) x d 1 = -atScale u x d 1 := by ext z; simp [atScale]
  rw [he] at hh
  have hB (z : X) : |atScale u x d 1 z| ≤ B := by simpa [atScale] using hb (x+d • z)
  have h' := h _ hσ _ hC _ _ hB hl hh 0 (mem_ball_self (by norm_num)) (d⁻¹ • (y-x))
  rw [atScale,atScale,smul_zero,add_zero,one_mul,scale_onto hd,one_mul,
    dist_zero_left,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.mul_rpow (by positivity) (norm_nonneg _),← dist_eq_norm,dist_comm y x] at h'
  rwa [mul_assoc _ ((d⁻¹)^α)]

#print axioms UnitEstimate.scaled

end NonLocalLib.Application.F4.Weak
