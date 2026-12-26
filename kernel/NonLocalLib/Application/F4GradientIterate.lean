module

public import NonLocalLib.Application.F4GradientIncrement
public import NonLocalLib.Application.F4GradientDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, iteration to mixed superlinear differences

Begin with the trivial exponent zero on the whole space. Stop at
1−α/2, strictly below the endpoint of the telescoping argument. One
last application then gives the superlinear mixed power 1+α/2.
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

def exponentAt (α : ℝ) (j : ℕ) := min ((j:ℝ)*α) (1-α/2)
def interiorAt (d : ℝ) (j : ℕ) := 1-5*d*j

theorem exp_range (hα : α ∈ Ioo 0 1) (j : ℕ) : exponentAt α j ∈ Ico (0:ℝ) 1 := by
  have h := hα.1
  refine ⟨le_min (by positivity) (by linarith [hα.2]),?_⟩
  exact (min_le_right _ _).trans_lt (by linarith)

theorem exp_step (hα : α ∈ Ioo 0 1) (j : ℕ) :
    exponentAt α (j+1) ≤ α + exponentAt α j := by
  unfold exponentAt
  have h := hα.1
  rcases le_total ((j:ℝ)*α) (1-α/2) with h'|h'
  · rw [min_eq_left h']
    exact (min_le_left _ _).trans (by push_cast; linarith)
  rw [min_eq_right h']
  exact (min_le_right _ _).trans (by linarith)

theorem rad_step (d : ℝ) (j : ℕ) :
    interiorAt d (j+1) = interiorAt d j - 5*d := by unfold interiorAt; push_cast; ring

theorem rad_le (hd : 0 < d) (j : ℕ) : interiorAt d j ≤ 1 :=
  sub_le_self _ (by positivity)

theorem moduli [NeZero n] (he : UnitEstimate n a b s α D) (hα : α ∈ Ioo 0 1)
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hD : 0 < D)
    (hd : 0 < d) (hd' : d ≤ 1) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (j : ℕ) :
    ∃ M > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ K : Set (X → ℝ), ∀ W : X → ℝ,
      Envelope K W → Perturbed a b σ κ K → ShiftControl K d L →
      ∀ I : Operator n, Elliptic I K → ∀ B : ℝ, ∀ u : X → ℝ,
      (∀ z, |u z| ≤ B) → Solution I u (ball 0 1) →
      Modulus u (ball 0 (interiorAt d j)) (exponentAt α j) (M*B) := by
  induction j with
  | zero =>
    refine ⟨2,by norm_num,?_⟩
    intro σ hσ K W hen hk hc I hi B u hb hu x _ y
    have h0 : exponentAt α 0 = 0 := by simp [exponentAt,min_eq_left (show 0 ≤ 1-α/2 by linarith [hα.2])]
    rw [h0,Real.rpow_zero,mul_one]
    exact (abs_sub _ _).trans (by linarith [hb x,hb y])
  | succ j ih =>
    obtain ⟨M,hM,hm⟩ := ih
    let E := incCost D α κ d L M + 4/(d/2)^(α+exponentAt α j)
    have hi' := incCost_pos hD hκ hd hL hM α
    have hE : 0 < E := by unfold E; positivity
    have hγ := exp_range hα (j+1)
    refine ⟨stepCost E (exponentAt α (j+1)),by linarith [stepCost_ge hE hγ.2],?_⟩
    intro σ hσ K W hen hk hc I hi B u hb hu
    have hβ := exp_range hα j
    have hp := hu.pairs hi hen hc hk he ha hab hs hσ hκ hD hL hb hd hd'
      (rad_le hd j) hβ.2.le hM (hm σ hσ K W hen hk hc I hi B u hb hu)
    rw [rad_step]
    exact pair_modulus (pair_power hp hb hi' hd hα.1 hβ.1) hb hE hγ (exp_step hα j)

#print axioms moduli

theorem final_pair [NeZero n] (he : UnitEstimate n a b s α D) (hα : α ∈ Ioo 0 1)
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hD : 0 < D)
    (hd : 0 < d) (hd' : d ≤ 1) (hκ : 0 ≤ κ) (hL : 0 ≤ L) (j : ℕ)
    (hj : 1-α/2 ≤ (j:ℝ)*α) (hr : 1/2 ≤ interiorAt d j - 5*d) :
    ∃ E > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ K : Set (X → ℝ), ∀ W : X → ℝ,
      Envelope K W → Perturbed a b σ κ K → ShiftControl K d L →
      ∀ I : Operator n, Elliptic I K → ∀ B : ℝ, ∀ u : X → ℝ,
      (∀ z, |u z| ≤ B) → Solution I u (ball 0 1) →
      Mixed u (ball 0 (1/2)) (α/2) (E*B) := by
  obtain ⟨M,hM,hm⟩ := moduli he hα ha hab hs hD hd hd' hκ hL j
  have hi' := incCost_pos hD hκ hd hL hM α
  refine ⟨incCost D α κ d L M + 4/(d/2)^(α+exponentAt α j),by positivity,?_⟩
  intro σ hσ K W hen hk hc I hi B u hb hu
  have hβ := exp_range hα j
  have hp := hu.pairs hi hen hc hk he ha hab hs hσ hκ hD hL hb hd hd'
    (rad_le hd j) hβ.2.le hM (hm σ hσ K W hen hk hc I hi B u hb hu)
  have hh := pair_power hp hb hi' hd hα.1 hβ.1
  intro x hx h k
  rw [show 1+α/2 = α+exponentAt α j by rw [exponentAt,min_eq_right hj]; ring]
  exact hh x (ball_subset_ball hr hx) h k

theorem radius_choice (hα : 0 < α) :
    ∃ j : ℕ, ∃ d ∈ Ioc (0:ℝ) 1, 1-α/2 ≤ (j:ℝ)*α ∧ 1/2 ≤ interiorAt d j - 5*d := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((1-α/2)/α)
  let d := 1/(20*((j:ℝ)+1))
  have hp : 0 < d := by unfold d; positivity
  have hp' : d ≤ 1 := by
    unfold d
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have he : 20*d*((j:ℝ)+1) = 1 := by unfold d; field_simp
  exact ⟨j,d,⟨hp,hp'⟩,((div_lt_iff₀ hα).mp hj).le,by unfold interiorAt; linarith⟩

#print axioms final_pair

end NonLocalLib.Application.F4.Weak
