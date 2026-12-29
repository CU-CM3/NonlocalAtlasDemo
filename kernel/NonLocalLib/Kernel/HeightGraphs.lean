module
public import NonLocalLib.Kernel.HeightRecord
public import NonLocalLib.Kernel.HeightExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The jumps obeying the uniform weak estimate lie on countably many Lipschitz graphs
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

theorem extend_record (V : E → ℝ → ℝ) (i : HeightIndex) :
    ∃ (g : E → ℝ) (C : ℝ≥0), LipschitzWith C g ∧ ∀ x t, heightRecord V i x t → g x = t := by
  obtain ⟨a,b,s,k,n,l,u⟩ := i
  let C := 8 * (9 * rate E k) / (((u:ℝ)-l) * hatMass)
  suffices hh : ∀ x t, heightRecord V (a,b,s,k,n,l,u) x t →
      ∀ y p, heightRecord V (a,b,s,k,n,l,u) y p → t < p → p - t ≤ C * dist x y by
    obtain ⟨g,hg,he⟩ := extend_height hh
    exact ⟨g,_,hg,he⟩
  rintro x t ⟨ha,_,_,hl,hx,h1,_,hR⟩ y p ⟨_,hb,_,_,hy,h2,hL,_⟩ htp
  obtain ⟨c,r,hr,hr',hc⟩ := rational_probe htp
  have hsub := hc.trans (Ioo_subset_Ioo ha.le hb.le)
  obtain ⟨hi,hx',hs⟩ := h1.2 c r hr hsub
  obtain ⟨_,hy',ht⟩ := h2.2 c r hr hsub
  have hdist : 3 * dist x y ≤ (s:ℝ) := by
    change dist x (denseSeq E n) < (s:ℝ)/6 at hx
    change dist y (denseSeq E n) < (s:ℝ)/6 at hy
    linarith [dist_triangle_right x y (denseSeq E n)]
  have hg := probe_gap (h:=u) (l:=l) hr hc h1.1 h2.1
    (hR.mono fun _ h h' => h ⟨h'.1,h'.2.trans hb⟩)
    (hL.mono fun _ h h' => h ⟨ha.trans h'.1,h'.2⟩)
  have he := ht.local_pair hs hi hy' hx' (by positivity) hdist
  have hd : 0 < ((u:ℝ)-l)*hatMass := mul_pos (sub_pos.mpr hl) hatMass_pos
  have hm := hg.trans ((le_abs_self _).trans he)
  unfold C
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right hr' hd.le]

theorem height_graphs (V : E → ℝ → ℝ) :
    ∃ (g : ℕ → E → ℝ) (C : ℕ → ℝ≥0), (∀ i, LipschitzWith (C i) (g i)) ∧
      ∀ x t, atHeight V x t → separated (V x) t → ∃ i, g i x = t := by
  choose g C hg he using fun i : Bool × HeightIndex =>
    extend_record (if i.1 then V else fun y s => -V y s) i.2
  obtain ⟨f,hf⟩ := exists_surjective_nat (Bool × HeightIndex)
  refine ⟨g ∘ f,C ∘ f,fun i => hg _,fun x t ht hs => ?_⟩
  rcases hs with h | h
  · obtain ⟨i,hi⟩ := height_recorded ht h
    obtain ⟨j,hj⟩ := hf (true,i)
    exact ⟨j,by rw [Function.comp_apply,hj]; exact he _ _ _ hi⟩
  · obtain ⟨i,hi⟩ := height_recorded ht.neg h
    obtain ⟨j,hj⟩ := hf (false,i)
    exact ⟨j,by rw [Function.comp_apply,hj]; exact he _ _ _ hi⟩

#print axioms extend_record
#print axioms height_graphs

end NonLocalLib.Kernel.Slicing
