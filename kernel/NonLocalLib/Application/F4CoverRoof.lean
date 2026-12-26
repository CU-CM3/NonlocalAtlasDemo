module

public import NonLocalLib.Application.F4FurtherDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the contact set and supporting affine planes

The height is the infimum of all affine majorants of the positive
part on the open ball of radius three. A minimizing plane at every
point of the ball is constructed by compactness.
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

def majorizes (u : X → ℝ) (x : X) (c : ℝ) (p : X) :=
  ∀ z ∈ ball (0:X) 3, max (u z) 0 ≤ c + ⟪p,z-x⟫

def heights (u : X → ℝ) (x : X) := {c | ∃ p, majorizes u x c p}

def roof (u : X → ℝ) (x : X) :=
  if x ∈ ball (0:X) 3 then sInf (heights u x) else 0

def contacts (u : X → ℝ) := {x ∈ ball (0:X) 1 | u x = roof u x}

def tangent (u : X → ℝ) (x p : X) :=
  ∀ z ∈ ball (0:X) 3, roof u z ≤ roof u x + ⟪p,z-x⟫

def gradients (u : X → ℝ) (Q : Set X) := {p | ∃ y ∈ closure Q, tangent u y p}

structure Hyp (a b σ : ℝ) (u f : X → ℝ) : Prop where
  meas : Measurable u
  usc : UpperSemicontinuousOn u (closedBall 0 1)
  exterior : ∀ z ∉ ball (0:X) 1, u z ≤ 0
  tests : ∀ x ∈ ball (0:X) 1, ∀ r > (0:ℝ), closedBall x r ⊆ ball (0:X) 1 →
    ∀ q : X → ℝ, ContDiffOn ℝ 2 q (closedBall x r) → q x = u x →
    (∀ y, dist y x < r → y ≠ x → u y < q y) →
    Integrable (integrand b a σ (patch u q x r) x) ∧
    -f x ≤ extremal b a σ (patch u q x r) x

theorem Hyp.bounded (hu : Hyp a b σ u f) : ∃ C > (0:ℝ), ∀ z, u z ≤ C := by
  obtain ⟨x,_,hp⟩ := hu.usc.exists_isMaxOn ⟨0,mem_closedBall_self zero_le_one⟩
    (isCompact_closedBall _ _)
  refine ⟨max (u x) 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro z
  by_cases h : z ∈ ball (0:X) 1
  · exact (hp (ball_subset_closedBall h)).trans (le_max_left _ _)
  exact (hu.exterior _ h).trans (zero_le_one.trans (le_max_right _ _))

theorem majorizes.self (h : majorizes u x c p) (hx : x ∈ ball (0:X) 3) :
    max (u x) 0 ≤ c := by simpa using h _ hx

theorem lower_height (hx : x ∈ ball (0:X) 3) :
    ∀ c ∈ heights u x, max (u x) 0 ≤ c := by
  rintro c ⟨p,hp⟩
  exact hp.self hx

theorem Hyp.dominate (hu : Hyp a b σ u f) (hx : x ∈ ball (0:X) 3) :
    max (u x) 0 ≤ roof u x := by
  obtain ⟨C,hC,hb⟩ := hu.bounded
  rw [roof,ite_eq_left hx]
  apply le_csInf _ (lower_height hx)
  exact ⟨C,0,fun z _ => by simpa using max_le (hb z) hC.le⟩

theorem majorizes.upper (h : majorizes u x c p) (hy : y ∈ ball (0:X) 3) :
    roof u y ≤ c + ⟪p,y-x⟫ := by
  rw [roof,ite_eq_left hy]
  apply csInf_le ⟨_,lower_height hy⟩
  refine ⟨p,fun z hz => ?_⟩
  rw [add_assoc,← inner_add_right,show y-x+(z-y)=z-x by abel]
  exact h _ hz

theorem majorizes.norm_le (h : majorizes u x c p) (hd : 0 < d) (hx : ‖x‖+d < 3) :
    ‖p‖ ≤ c/d := by
  rw [le_div_iff₀ hd]
  by_cases h0 : p = 0
  · rw [h0,norm_zero,zero_mul]
    exact (le_max_right _ _).trans (h.self (by rw [mem_ball,dist_zero_right]; linarith))
  have hp := norm_pos_iff.mpr h0
  let v := (d/‖p‖) • p
  have hn : ‖v‖ = d := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  have hy : x-v ∈ ball (0:X) 3 := by
    rw [mem_ball,dist_zero_right]
    linarith [norm_sub_le x v]
  have hh := (le_max_right _ _).trans (h _ hy)
  have he : ⟪p,v⟫ = d*‖p‖ := by
    unfold v
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rw [sub_right_comm,sub_self,zero_sub,inner_neg_right,he] at hh
  linarith

theorem Hyp.plane (hu : Hyp a b σ u f) (hx : x ∈ ball (0:X) 3) :
    ∃ p, majorizes u x (roof u x) p := by
  obtain ⟨C,hC,hb⟩ := hu.bounded
  have hx' : ‖x‖ < 3 := by simpa using hx
  let d := (3-‖x‖)/2
  have hd : 0 < d := by unfold d; linarith
  have hd' : ‖x‖+d < 3 := by unfold d; linarith
  let S := (Icc (0:ℝ) C ×ˢ closedBall (0:X) (C/d)) ∩
    {t : ℝ × X | majorizes u x t.1 t.2}
  have hc : IsCompact S := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right ?_
    simp only [majorizes,Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ => isClosed_le continuous_const
      (continuous_fst.add (continuous_snd.inner continuous_const))
  have hC' : (C,(0:X)) ∈ S :=
    ⟨⟨⟨hC.le,le_rfl⟩,mem_closedBall_self (div_nonneg hC.le hd.le)⟩,
      fun z _ => by simpa using max_le (hb z) hC.le⟩
  obtain ⟨⟨c,p⟩,⟨⟨⟨_,hc'⟩,_⟩,hp⟩,hm⟩ := hc.exists_isMinOn ⟨_,hC'⟩ continuous_fst.continuousOn
  have he : roof u x = c := by
    rw [roof,ite_eq_left hx]
    have h : c ∈ heights u x := ⟨p,hp⟩
    refine le_antisymm (csInf_le ⟨_,lower_height hx⟩ h) (le_csInf ⟨_,h⟩ ?_)
    rintro D ⟨v,hv⟩
    rcases le_total D C with hD|hD
    · have hn := hv.norm_le hd hd'
      have hl := (le_max_right _ _).trans (hv.self hx)
      exact hm (show (D,v) ∈ S from ⟨⟨⟨hl,hD⟩,
        mem_closedBall.mpr (by rw [dist_zero_right]; exact hn.trans (div_le_div_of_nonneg_right hD hd.le))⟩,hv⟩)
    exact le_trans hc' hD
  rw [he]
  exact ⟨p,hp⟩

#print axioms Hyp.plane

/-- For bounded measurable data, convergence of every test integral
is automatic, so only the upper viscosity inequality must be supplied. -/
theorem hyp_of_bounded [NeZero n] (hs : 0 < σ) (hs' : σ < 2)
    (hu : Datum u) (hc : UpperSemicontinuousOn u (closedBall 0 1))
    (hn : ∀ z ∉ ball (0:X) 1, u z ≤ 0)
    (ht : UpperTests (extremal b a σ) u (fun z => -f z) (ball 0 1)) :
    Hyp a b σ u f := by
  refine ⟨hu.meas,hc,hn,?_⟩
  intro x hx r hr hd q hq he hh
  exact ⟨integrable_lower hs hs' (patch_data hu hq) (patch_smooth hq hr u) b a,
    ht _ hx _ hr hd _ hq he hh⟩

#print axioms hyp_of_bounded

end NonLocalLib.Application.F4.ABP
