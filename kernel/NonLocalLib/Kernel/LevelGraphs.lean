module
public import NonLocalLib.Kernel.VerticalFits
public import NonLocalLib.Kernel.HeightGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering separated jumps using scale-dependent affine fits
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

open TopologicalSpace
variable {V : E → ℝ → ℝ} {a b c l u : ℝ}
variable {T : E → ℝ → Prop} {C : ℝ}

def levelRecord (V : E → ℝ → ℝ) (i : HeightIndex) (x : E) (t : ℝ) : Prop :=
  let a : ℝ := i.1
  let b : ℝ := i.2.1
  let s : ℝ := i.2.2.1
  let k : ℕ := i.2.2.2.1
  let n : ℕ := i.2.2.2.2.1
  let l : ℝ := i.2.2.2.2.2.1
  let u : ℝ := i.2.2.2.2.2.2
  a < t ∧ t < b ∧ 0 < s ∧ l < u ∧ dist x (denseSeq E n) < s/6 ∧ fits V x a b s k ∧
    (∀ᵐ p ∂volume, p ∈ Ioo a t → V x p < l) ∧ (∀ᵐ p ∂volume, p ∈ Ioo t b → u < V x p)

theorem level_recorded (hg : atLevel V x t) (hr : rising (V x) t) :
    ∃ i : HeightIndex, levelRecord V i x t := by
  obtain ⟨a,b,s,K,ha,hb,hs,_,hh⟩ := hg
  obtain ⟨l,u,hl,hl',hu⟩ := hr
  obtain ⟨a',ha',hL⟩ := left_detect.mp hl'
  obtain ⟨b',hb',hU⟩ := right_detect.mp hu
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt ha ha')
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min hb hb')
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn hs
  obtain ⟨k,hk⟩ := exists_nat_gt K
  obtain ⟨n,hn⟩ := (denseRange_denseSeq E).exists_dist_lt x (show 0 < (z:ℝ)/6 by positivity)
  exact ⟨(q,r,z,k,n,l,u),hq',hr,hz,hl,hn,
    hh.restrict (le_max_left _ _ |>.trans hq.le) (hr'.le.trans (min_le_left _ _)) hz'.le hk.le,
    hL.mono fun _ h hp => h ⟨((le_max_right _ _).trans hq.le).trans_lt hp.1,hp.2⟩,
    hU.mono fun _ h hp => h ⟨hp.1,hp.2.trans_le (hr'.le.trans (min_le_right _ _))⟩⟩

theorem extend_level (V : E → ℝ → ℝ) (i : HeightIndex) :
    ∃ (g : E → ℝ) (C : ℝ≥0), LipschitzWith C g ∧ ∀ x t, levelRecord V i x t → g x = t := by
  obtain ⟨a,b,s,k,n,l,u⟩ := i
  let m := ((u:ℝ)-l)*hatMass
  by_cases hex : ∃ x t, levelRecord V (a,b,s,k,n,l,u) x t
  case neg => exact ⟨fun _ => 0,0,LipschitzWith.of_dist_le_mul (by simp),fun x t h => (hex ⟨x,t,h⟩).elim⟩
  obtain ⟨x₀,t₀,ha₀,hb₀,hs₀,hl₀,_⟩ := hex
  have hm : 0 < m := mul_pos (sub_pos.mpr hl₀) hatMass_pos
  obtain ⟨δ,hδ,hδ',h₁,h₂⟩ := gap_parameter hm hs₀ (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    (sub_pos.mpr (ha₀.trans hb₀))
  let C := 8 * (δ⁻¹ + (k + 3*k/δ)/(m/2))
  suffices hh : ∀ x t, levelRecord V (a,b,s,k,n,l,u) x t →
      ∀ y p, levelRecord V (a,b,s,k,n,l,u) y p → t < p → p - t ≤ C * dist x y by
    obtain ⟨g,hg,he⟩ := extend_height hh
    exact ⟨g,_,hg,he⟩
  rintro x t ⟨ha,_,_,_,_,h1,_,hR⟩ y p ⟨_,hb,_,_,_,h2,hL,_⟩ htp
  obtain ⟨c,r,hr,hr',hc⟩ := rational_probe htp
  have hsub := hc.trans (Ioo_subset_Ioo ha.le hb.le)
  obtain ⟨hi,hx',hs⟩ := h1.2 c r hr hsub
  obtain ⟨_,hy',ht⟩ := h2.2 c r hr hsub
  have hg := probe_gap (h:=u) (l:=l) hr hc h1.1 h2.1
    (hR.mono fun _ h h' => h ⟨h'.1,h'.2.trans hb⟩)
    (hL.mono fun _ h h' => h ⟨ha.trans h'.1,h'.2⟩)
  have hrb : (r:ℝ) ≤ (b:ℝ)-a := by
    have he : (c:ℝ)-r ∈ Ioo (a:ℝ) b := hsub (mem_closedBall.mpr (by
      rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hr]))
    have hh : (c:ℝ) ∈ Ioo (a:ℝ) b := hsub (mem_closedBall_self hr.le)
    linarith [he.1,hh.2]
  have hs' : 3*(δ*(r:ℝ)) ≤ (s:ℝ) := (by gcongr : 3*(δ*(r:ℝ)) ≤ 3*(δ*((b:ℝ)-a))).trans h₂
  have hv : m * (r:ℝ) ≤ _ := (show m * (r:ℝ) = ((u:ℝ)-l)*(r*hatMass) by unfold m; ring).le.trans hg
  have hg' := ht.gap hs hi hy' hx' (by positivity) hr hm hδ hs' hδ' h₁ hv
  unfold C
  linarith

theorem level_graphs (V : E → ℝ → ℝ) :
    ∃ (g : ℕ → E → ℝ) (C : ℕ → ℝ≥0), (∀ i, LipschitzWith (C i) (g i)) ∧
      ∀ x t, atLevel V x t → separated (V x) t → ∃ i, g i x = t := by
  choose g C hg he using fun i : Bool × HeightIndex =>
    extend_level (if i.1 then V else fun y s => -V y s) i.2
  obtain ⟨f,hf⟩ := exists_surjective_nat (Bool × HeightIndex)
  refine ⟨g ∘ f,C ∘ f,fun i => hg _,fun x t ht hs => ?_⟩
  rcases hs with h | h
  · obtain ⟨i,hi⟩ := level_recorded ht h
    obtain ⟨j,hj⟩ := hf (true,i)
    exact ⟨j,by rw [Function.comp_apply,hj]; exact he _ _ _ hi⟩
  · obtain ⟨i,hi⟩ := level_recorded ht.neg h
    obtain ⟨j,hj⟩ := hf (false,i)
    exact ⟨j,by rw [Function.comp_apply,hj]; exact he _ _ _ hi⟩

#print axioms level_recorded
#print axioms extend_level
#print axioms level_graphs

end NonLocalLib.Kernel.Slicing
