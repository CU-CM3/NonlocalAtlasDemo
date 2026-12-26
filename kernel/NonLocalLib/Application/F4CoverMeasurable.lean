module

public import NonLocalLib.Application.F4CoverRoof
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, measurability of the envelope and closedness of supporting planes

Writing all majorizing planes relative to the origin permits the
same family to be used at every point.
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

def family (u : X → ℝ) := {t : ℝ × X | majorizes u 0 t.1 t.2}

theorem heights_eq (u : X → ℝ) (x : X) :
    heights u x = (fun t : ℝ × X => t.1 + ⟪t.2,x⟫) '' family u := by
  ext c
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨(c-⟪p,x⟫,p),?_,sub_add_cancel _ _⟩
    intro z hz
    have hh := hp z hz
    rw [inner_sub_right] at hh
    change max (u z) 0 ≤ c-⟪p,x⟫ + ⟪p,z-0⟫
    rw [sub_zero]
    linarith
  rintro ⟨⟨d,v⟩,hv,rfl⟩
  refine ⟨v,?_⟩
  intro z hz
  have h : max (u z) 0 ≤ d + ⟪v,z⟫ := by
    simpa using show max (u z) 0 ≤ d + ⟪v,z-0⟫ from hv _ hz
  change max (u z) 0 ≤ d + ⟪v,x⟫ + ⟪v,z-x⟫
  rw [inner_sub_right]
  linarith

theorem Hyp.heights_nonempty (hu : Hyp a b σ u f) (x : X) :
    (heights u x).Nonempty := by
  obtain ⟨C,hC,hb⟩ := hu.bounded
  exact ⟨C,0,fun z _ => by simpa using max_le (hb z) hC.le⟩

theorem Hyp.roof_le_iff (hu : Hyp a b σ u f) (hx : x ∈ ball (0:X) 3) :
    c ≤ roof u x ↔ ∀ t ∈ family u, c ≤ t.1 + ⟪t.2,x⟫ := by
  rw [roof,ite_eq_left hx]
  constructor
  · intro h t ht
    apply h.trans
    apply csInf_le ⟨_,lower_height hx⟩
    rw [heights_eq]
    exact mem_image_of_mem _ ht
  intro h
  apply le_csInf (hu.heights_nonempty _)
  rw [heights_eq]
  rintro _ ⟨t,ht,rfl⟩
  exact h _ ht

theorem Hyp.roof_measurable (hu : Hyp a b σ u f) : Measurable (roof u) := by
  refine measurable_of_Ici fun c => ?_
  let E := {x : X | ∀ t ∈ family u, c ≤ t.1 + ⟪t.2,x⟫}
  have hc : IsClosed E := by
    simp only [E,Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.add (continuous_const.inner continuous_id))
  have he : (roof u) ⁻¹' Ici c =
      ((ball (0:X) 3 ∩ E) ∪ ((ball 0 3)ᶜ ∩ (fun _ : X => (0:ℝ)) ⁻¹' Ici c)) := by
    ext x
    by_cases hx : x ∈ ball (0:X) 3
    · simp [hx,hu.roof_le_iff hx,E]
    simp [hx,roof]
  rw [he]
  exact (measurableSet_ball.inter hc.measurableSet).union
    (measurableSet_ball.compl.inter (measurable_const measurableSet_Ici))

def slopePairs (u : X → ℝ) := {w : X × X | ∀ z ∈ ball (0:X) 3,
  ∀ t ∈ family u, roof u z - ⟪w.2,z-w.1⟫ ≤ t.1 + ⟪t.2,w.1⟫}

theorem closed_pairs (u : X → ℝ) : IsClosed (slopePairs u) := by
  simp only [slopePairs,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.sub (continuous_snd.inner (continuous_const.sub continuous_fst)))
      (continuous_const.add (continuous_const.inner continuous_fst))

theorem Hyp.tangent_iff (hu : Hyp a b σ u f) (hx : x ∈ ball (0:X) 3) :
    tangent u x p ↔ (x,p) ∈ slopePairs u := by
  constructor
  · intro h z hz
    exact (hu.roof_le_iff hx).mp (sub_le_iff_le_add.mpr (h _ hz))
  intro h z hz
  exact sub_le_iff_le_add.mp ((hu.roof_le_iff hx).mpr (h _ hz))

theorem Hyp.gradients_compact (hu : Hyp a b σ u f) (hΩ : IsCompact (closure Ω))
    (hs : closure Ω ⊆ ball (0:X) 3)
    (hb : gradients u Ω ⊆ closedBall p r) : IsCompact (gradients u Ω) := by
  have he : gradients u Ω =
      Prod.snd '' (((closure Ω) ×ˢ closedBall p r) ∩ slopePairs u) := by
    ext v
    constructor
    · rintro ⟨y,hy,ht⟩
      exact ⟨(y,v),⟨⟨hy,hb ⟨y,hy,ht⟩⟩,(hu.tangent_iff (hs hy)).mp ht⟩,rfl⟩
    rintro ⟨⟨y,q⟩,⟨⟨hy,_⟩,ht⟩,rfl⟩
    exact ⟨y,hy,(hu.tangent_iff (hs hy)).mpr ht⟩
  rw [he]
  exact ((hΩ.prod (isCompact_closedBall _ _)).inter_right (closed_pairs _)).image continuous_snd

#print axioms Hyp.roof_measurable
#print axioms Hyp.gradients_compact

end NonLocalLib.Application.F4.ABP
