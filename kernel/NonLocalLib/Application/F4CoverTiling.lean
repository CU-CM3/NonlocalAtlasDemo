module

public import NonLocalLib.Application.F4CoverStop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, starting the finite subdivision above the unit ball
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.ABP
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity Weak
open NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {α β A B C D E M R r d L a b s σ c ε δ F : ℝ}
  {u f q H : Space n → ℝ} {x y z w p v : Space n} {Ω : Set (Space n)}

namespace Cube

variable {Q P : Cube n}

theorem start_tree (hR : 0 < R) (N j : ℕ) (hw : Q.width = R/4 * 2^j)
    (hg : ∀ x ∈ contacts u, ∃ k ≤ N, Good u f L (radius R k) x) :
    Covered u f L R Q := by
  induction j generalizing Q with
  | zero =>
    refine descend hR 0 N (by simpa [radius] using hw) ?_
    intro x _ hx
    obtain ⟨k,hk,hh⟩ := hg x hx
    exact ⟨k,⟨Nat.zero_le _,by omega⟩,hh⟩
  | succ j ih =>
    refine glue fun e => ih ?_
    rw [child_width,hw,pow_succ]
    ring

theorem root_cube (n : ℕ) [NeZero n] (hR : 0 < R) :
    ∃ (Q : Cube n) (j : ℕ), Q.width = R/4 * 2^j ∧ ball 0 1 ⊆ Q.body := by
  have hn : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos n)
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (8*Real.sqrt n / R) (by norm_num : (1:ℝ) < 2)
  let Q : Cube n := ⟨0,R/4*2^j/(2*Real.sqrt n),by positivity⟩
  have hh : 1 ≤ Q.half := by
    change 1 ≤ R/4*2^j/(2*Real.sqrt n)
    rw [le_div_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hR).mp hj]
  refine ⟨Q,j,?_,(ball_subset_ball hh).trans Q.inner_ball⟩
  change 2*Real.sqrt n*(R/4*2^j/(2*Real.sqrt n)) = R/4*2^j
  field_simp

theorem finite_tiling [NeZero n] (hR : 0 < R) (N : ℕ)
    (hg : ∀ x ∈ contacts u, ∃ k ≤ N, Good u f L (radius R k) x) :
    ∃ 𝒬 : Set (Cube n), 𝒬.Finite ∧ 𝒬.PairwiseDisjoint body ∧
      (∀ x ∈ contacts u, ∃ Q ∈ 𝒬, x ∈ closure Q.body) ∧
      ∀ Q ∈ 𝒬, Eligible u f L R Q := by
  obtain ⟨Q,j,hw,hb⟩ := root_cube n hR
  obtain ⟨𝒬,hf,hd,hq,hc⟩ := start_tree hR N j hw hg
  refine ⟨𝒬,hf,hd,?_,fun P hp => (hq P hp).2⟩
  intro x hx
  obtain ⟨P,hp,hx'⟩ := hc x (Q.subset_lid (hb hx.1)) hx
  exact ⟨P,hp,by rw [P.closure_body]; exact hx'⟩

#print axioms finite_tiling

end Cube

end NonLocalLib.Application.F4.ABP
