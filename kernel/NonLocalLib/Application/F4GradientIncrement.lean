module

public import NonLocalLib.Application.F4GradientMove
public import NonLocalLib.Application.F4GradientRemove
public import NonLocalLib.Application.F4GradientZoom
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the Hölder estimate for controlled increments

At each interior point we use Theorem 5.9 in both signs, remove
the exterior increment using the assumed integral translation bound
and apply the uniform Hölder estimate on an actual translated ball.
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

theorem inner_inc_data (hu : Datum u) (R d : ℝ) (h : X) :
    Datum (inc (innerPart u R d) h) := by
  have hd : Datum (innerPart u R d) := by
    obtain ⟨B,hB,hb⟩ := hu.finite
    refine ⟨(gate_continuous _ _).measurable.mul hu.meas,B,hB,?_⟩
    intro z
    rw [innerPart,abs_mul,abs_of_nonneg (gate_range _ _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (gate_range _ _ _).2).trans (hb z)
  exact (shift_data hd h).sub hd

theorem outer_vanish (hd : 0 < d) (hx : x ∈ ball (0:X) (R-4*d)) (hh : ‖h‖ < d/2)
    (u : X → ℝ) (z : X) (hz : ‖z‖ < d) :
    outerPart u R d (x+z) = 0 ∧ outerPart u R d (x+z+h) = 0 := by
  have hx' : ‖x‖ < R-4*d := by simpa using hx
  constructor
  · exact outer_zero hd (by linarith [norm_add_le x z]) _
  exact outer_zero hd (by linarith [norm_add_le x z,norm_add_le (x+z) h]) _

theorem inner_inc_eq (hd : 0 < d) (hx : x ∈ ball (0:X) (R-4*d)) (hh : ‖h‖ < d/2)
    (u : X → ℝ) : inc u h x = inc (innerPart u R d) h x := by
  obtain ⟨h₁,h₂⟩ := outer_vanish hd hx hh u 0 (by simpa using hd)
  simp only [outerPart,add_zero] at h₁ h₂
  rw [inc,inc,sub_eq_zero.mp h₁,sub_eq_zero.mp h₂]

theorem Solution.local_inc (hu : Solution I u (ball (0:X) 1))
    (hi : Elliptic I K) (hen : Envelope K W) (hc : ShiftControl K d L)
    (hb : ∀ z, |u z| ≤ B) (hd : 0 < d) (hR : R ≤ 1) (hh : ‖h‖ < d/2) :
    Signed K (inc (innerPart u R d) h) (ball 0 (R-4*d)) (2*B*L*‖h‖) := by
  have ht : ∀ z ∈ ball (0:X) (R-4*d), z+h ∈ ball (0:X) 1 := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz ⊢
    linarith [norm_add_le z h]
  have hh' := hu.increments hen hi isOpen_ball (ball_subset_ball (by linarith)) ht
  refine hh'.remove hen isOpen_ball (inner_inc_data hu.data _ _ _)
    (fun _ hx => inner_inc_eq hd hx hh u) ?_
  intro x hx p hp
  have he : inc u h - inc (innerPart u R d) h = inc (outerPart u R d) h := by
    ext z
    simp only [inc,outerPart,Pi.sub_apply]
    ring
  rw [he]
  exact moved_linear hen hp hc hd hh (outer_meas hu.data.meas _ _) (outer_bound hb R d)
    (outer_vanish hd hx hh u)

theorem Signed.local_estimate [NeZero n] (hu : Signed K u Ω C)
    (hk : Perturbed a b σ κ K) (he : UnitEstimate n a b s α D)
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hd : 0 < d) (hd' : d ≤ 1)
    (hb : ∀ z, |u z| ≤ B) (hx : ball x d ⊆ Ω) (y : X) :
    |u x-u y| ≤ D*(B+(C+4*B*κ))*(d⁻¹)^α*dist x y^α := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hv := negative_data hu.data
  have hv' (z : X) : |(-u) z| ≤ B := by simpa using hb z
  have hplus := hk.tests (hs.trans_le hσ.1) hσ.2 ha hab hu.data hb hu.upper
  have hneg := hk.tests (hs.trans_le hσ.1) hσ.2 ha hab hv hv' hu.opposite
  have h₁ := lower_of_bounded (hs.trans_le hσ.1) hσ.2 hu.data
    (fun _ hz => (hu.continuous _ hz).lowerSemicontinuousAt) (lower_from_upper hneg)
  have h₂ := lower_reflected (hs.trans_le hσ.1) hσ.2 hu.data
    (fun _ hz => (hu.continuous _ hz).upperSemicontinuousAt) hplus
  exact he.scaled hs hσ (by positivity) hd hd' h₁ h₂ hb hx y

#print axioms Solution.local_inc
#print axioms Signed.local_estimate

def incCost (D α κ d L M : ℝ) :=
  D*((M+d⁻¹)*(1+4*κ)+2*L)*(d⁻¹)^α

theorem incCost_pos (hD : 0 < D) (hκ : 0 ≤ κ) (hd : 0 < d) (hL : 0 ≤ L) (hM : 0 < M)
    (α : ℝ) : 0 < incCost D α κ d L M := by
  unfold incCost
  positivity

theorem Solution.pairs [NeZero n] (hu : Solution I u (ball (0:X) 1))
    (hi : Elliptic I K) (hen : Envelope K W) (hc : ShiftControl K d L)
    (hk : Perturbed a b σ κ K) (he : UnitEstimate n a b s α D)
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hκ : 0 ≤ κ) (hD : 0 < D) (hL : 0 ≤ L)
    (hb : ∀ z, |u z| ≤ B) (hd : 0 < d) (hd' : d ≤ 1) (hR : R ≤ 1)
    (hβ : β ≤ 1) (hM : 0 < M) (hm : Modulus u (ball (0:X) R) β (M*B)) :
    PairBound u (ball (0:X) (R-5*d)) α β d (incCost D α κ d L M*B) := by
  intro x hx h k hh hk'
  have hB := (abs_nonneg _).trans (hb 0)
  have hk₁ : ‖k‖ ≤ 1 := by linarith
  have hsigned := hu.local_inc hi hen hc hb hd hR hk'
  have hsub : ball x d ⊆ ball (0:X) (R-4*d) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hx ⊢
    linarith [mem_ball.mp hz,dist_triangle z x 0,dist_zero_right z,dist_zero_right x]
  have hx' := hsub (mem_ball_self hd)
  have hx'' : x+h ∈ ball (0:X) (R-4*d) :=
    hsub (mem_ball.mpr (by simpa using (show ‖h‖ < d by linarith)))
  have ht := hsigned.local_estimate hk he ha hab hs hσ hκ (by positivity)
    hd hd' (cutoff_increments hm hb hM hd hk₁ hβ) hsub (x+h)
  rw [abs_sub_comm,dist_comm,dist_eq_norm,add_sub_cancel_left,
    ← inner_inc_eq hd hx' hk',← inner_inc_eq hd hx'' hk'] at ht
  refine ht.trans ?_
  have hh' := mul_le_mul_of_nonneg_left (small_power hβ hk₁)
    (show 0 ≤ D*(2*B*L)*(d⁻¹)^α*‖h‖^α by positivity)
  unfold incCost
  linarith

#print axioms Solution.pairs

end NonLocalLib.Application.F4.Weak
