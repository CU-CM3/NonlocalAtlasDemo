module

public import NonLocalLib.Application.F5SlabPerimeter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, localizing inequalities to the interface
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K G I : Set (Space n)}
open NonLocalLib.Application.F5Density (Boundary)

theorem inside_cover (hk : IsCompact K) (hs : K ⊆ interior E) :
    ∃ f : X → ℝ, WeightFn f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ K, f y = 1) ∧ tsupport f ⊆ E := by
  rcases K.eq_empty_or_nonempty with h|h
  · exact ⟨_,weight_const n 0,fun _ => le_rfl,by simp [h],by simp⟩
  obtain ⟨U,ho,hk',hu⟩ := hk.exists_isOpen_closure_subset (isOpen_interior.mem_nhdsSet.mpr hs)
  obtain ⟨f,hf,hh,h₁,h₂⟩ := smooth_cover hk h ho hk'
  exact ⟨f,hf,fun y => (hh y).1,h₁,(closure_mono h₂).trans (hu.trans interior_subset)⟩

theorem Approx.zero_cover (m : Approx b Ω E) (he : MeasurableSet E)
    (hk : IsCompact K) (hs : ∀ y ∈ K, y ∉ frontier E) :
    ∃ f : X → ℝ, WeightFn f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ K, 1 ≤ f y) ∧ m.area f = 0 := by
  have h₁ : K ∩ closure E ⊆ interior E := by
    intro y hy
    exact Classical.byContradiction fun h => hs y hy.1 ⟨hy.2,h⟩
  have h₂ : K ∩ closure Eᶜ ⊆ interior Eᶜ := by
    intro y hy
    have hh : y ∉ frontier Eᶜ := by rw [frontier_compl]; exact hs y hy.1
    exact Classical.byContradiction fun h => hh ⟨hy.2,h⟩
  obtain ⟨u,hu,hn,ht,hs'⟩ := inside_cover (hk.inter_right isClosed_closure) h₁
  obtain ⟨v,hv,hn',ht',hs''⟩ := inside_cover (hk.inter_right isClosed_closure) h₂
  refine ⟨u+v,hu.add hv,fun y => add_nonneg (hn y) (hn' y),?_,?_⟩
  · intro y hy
    rw [Pi.add_apply]
    by_cases h : y ∈ E
    · rw [ht y ⟨hy,subset_closure h⟩]
      exact le_add_of_nonneg_right (hn' y)
    rw [ht' y ⟨hy,subset_closure h⟩]
    exact le_add_of_nonneg_left (hn y)
  rw [m.area_add hu hv,m.vanishes hu hs',← m.area_reverse he hv,
    (m.reverse he).vanishes hv hs'',add_zero]

theorem Approx.nonneg_edge (m : Approx b Ω E) (he : MeasurableSet E)
    (hk : IsCompact K) (hf : WeightFn f) (hs : ∀ y ∉ K, 0 ≤ f y)
    (hh : ∀ y ∈ K, y ∈ frontier E → 0 ≤ f y) : 0 ≤ m.area f := by
  have hl (δ : ℝ) (hd : 0 < δ) : 0 ≤ m.area f + δ*m.total := by
    let S := K ∩ {y | f y ≤ -δ}
    have hc : IsCompact S := hk.inter_right (isClosed_le hf.smooth.continuous continuous_const)
    obtain ⟨g,hg,hn,h1,hz⟩ := m.zero_cover he hc (by
      intro y hy h
      have ht : f y ≤ -δ := hy.2
      linarith [hh y hy.1 h])
    obtain ⟨C,hC,hb⟩ := hf.bound
    have hp := m.area_pos ((hf.add (weight_const n δ)).add (hg.scale C)) (by
      intro y
      change 0 ≤ f y + δ + C*g y
      have ht := mul_nonneg hC.le (hn y)
      by_cases hy : y ∈ K
      · by_cases h : f y ≤ -δ
        · linarith [(abs_le.mp (hb y)).1,le_mul_of_one_le_right hC.le (h1 y ⟨hy,h⟩)]
        linarith
      linarith [hs y hy])
    rw [m.area_add (hf.add (weight_const n δ)) (hg.scale _),m.area_add hf (weight_const n δ),
      m.area_const,m.area_scale hg,hz,mul_zero,add_zero] at hp
    exact hp
  by_contra! hl'
  have hm : 0 < m.total+1 := by linarith [m.bound.nonneg]
  have hd := div_pos (neg_pos.mpr hl') hm
  have h := hl _ hd
  linarith [div_mul_cancel₀ (-m.area f) hm.ne']

#print axioms Approx.nonneg_edge

end NonLocalLib.Application.F5.ClassicalArea
