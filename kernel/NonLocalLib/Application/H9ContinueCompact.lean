module

public import NonLocalLib.Application.H9ContinueDirection
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# H9 · Stability persists in a neighborhood of the unit disc

The good set is open in the coordinates (ζ, radialUnit ζ). We use the
minimum of the excess over the closed disc and right half-circle
on a fixed compact set of bad pairs. This also controls ζ → 1.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k : ℕ} {α β ρ τ δ R θ s : ℝ} {z u : ℂ} {cfl : Prop}

theorem regularDirection_open (α : ℝ) : IsOpen {w | regularDirection α w} := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  have h : ContinuousAt (fun z : ℂ => z^(α:ℂ)) w :=
    continuousAt_id.cpow continuousAt_const hw.1
  exact inter_mem (isOpen_slitPlane.mem_nhds hw.1)
    (h.preimage_mem_nhds (isOpen_slitPlane.mem_nhds hw.2))

theorem safePair_open (k : ℕ) (ha : 0 < α) (cfl : Prop) (β : ℝ) :
    IsOpen {x | safePair k α cfl β x} := by
  have h₁ := (regularDirection_open α).preimage
    (continuous_snd.mul ((factor_continuous k).comp (continuous_fst (Y := ℂ))))
  have h₂ : IsOpen {x : ℂ × ℂ | cfl ∧ β < ‖bdf k x.1‖^α} := by
    by_cases h : cfl
    · simp only [h,true_and]
      exact isOpen_lt continuous_const ((Real.continuous_rpow_const ha.le).comp
        ((bdf_continuous k).comp continuous_fst).norm)
    · simp [h]
  exact h₁.union h₂

def frame (x : ℂ × ℂ) : Prop :=
  ‖x.2‖ = 1 ∧ (‖1-x.1‖:ℂ)*x.2 = 1-x.1

def bad (k : ℕ) (α : ℝ) (cfl : Prop) (β : ℝ) :=
  {x : ℂ × ℂ | ‖x.1‖ ≤ 2 ∧ frame x ∧ ¬ safePair k α cfl β x}

theorem bad_compact (k : ℕ) (ha : 0 < α) (cfl : Prop) (β : ℝ) :
    IsCompact (bad k α cfl β) := by
  have h : IsClosed {x | frame x} := by
    refine (isClosed_eq continuous_snd.norm continuous_const).inter (isClosed_eq ?_ ?_)
    all_goals fun_prop
  have h' : IsClosed (bad k α cfl β) :=
    (isClosed_le continuous_fst.norm continuous_const).inter
      (h.inter (safePair_open k ha cfl β).isClosed_compl)
  apply (isCompact_closedBall (0:ℂ × ℂ) 2).of_isClosed_subset h'
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le hx.1 (hx.2.1.1.trans_le (by norm_num))

def excess (x : ℂ × ℂ) : ℝ := max (‖x.1‖-1) (-x.2.re)

theorem safe_extended (hk : 1 ≤ k) (hk' : k ≤ 6) (ha : 0 < α) (ha' : α < 2)
    (h : ∀ z : ℂ, ‖z‖ ≤ 1 → z ≠ 1 → safe k α cfl β z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, ‖z‖ ≤ 1+ε → -ε ≤ (radialUnit z).re → z ≠ 1 →
      bdf k z ∈ slitPlane → safe k α cfl β z := by
  have hp : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ bad k α cfl β, ε < excess x := by
    rcases (bad k α cfl β).eq_empty_or_nonempty with he|he
    · exact ⟨1,zero_lt_one,le_rfl,by simp [he]⟩
    obtain ⟨x,hx,hmin⟩ := (bad_compact k ha cfl β).exists_isMinOn he
      (f := excess) (by unfold excess; fun_prop)
    have hx' : 0 < excess x := by
      by_contra! hf
      obtain ⟨hz,hu⟩ := max_le_iff.mp hf
      have hz' := sub_nonpos.mp hz
      apply hx.2.2
      by_cases hh : x.1 = 1
      · have heq : x = (1,x.2) := Prod.ext hh rfl
        rw [heq]
        exact safePair_at_one hk ha ha' hx.2.1.1 (neg_nonpos.mp hu)
      exact (safePair_iff hh (bdf_closed hk hk' hz' hh) hx.2.1.2).mpr (h _ hz' hh)
    refine ⟨min 1 (excess x / 2),lt_min zero_lt_one (half_pos hx'),min_le_left _ _,fun y hy => ?_⟩
    exact (min_le_right _ _).trans_lt ((half_lt_self hx').trans_le (hmin hy))
  obtain ⟨ε,he,h₁,hε⟩ := hp
  refine ⟨ε,he,fun z hz hu hn hs => ?_⟩
  by_contra hf
  have hbad : (z,radialUnit z) ∈ bad k α cfl β := by
    refine ⟨show ‖z‖ ≤ 2 by linarith,⟨direction_norm hn,direction_eq hn⟩,?_⟩
    exact fun h => hf ((safePair_iff hn hs (direction_eq hn)).mp h)
  exact (hε _ hbad).not_ge (max_le (by dsimp; linarith) (neg_le.mp hu))

#print axioms safe_extended

end NonLocalLib.Application.H9Continue
