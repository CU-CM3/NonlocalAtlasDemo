module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormLocal
public import NonLocalLib.Kernel.JumpFormOpposite
public import NonLocalLib.Kernel.JumpFormNormalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Some initial data prevent positive-time ascent of an unbounded jump form
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

theorem no_slope (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (h : Unbounded μ Ω k) :
    ∃ u ∈ disk μ Ω k, ¬ ∃ K ≥ 0, Slope Ω k K u := by
  obtain ⟨y,hy,_⟩ := norm_one h zero_lt_one
  by_contra hall
  obtain ⟨x,hx,δ,hδ,K,hK,hs⟩ := local_bound hm hk ⟨y,hy⟩ (fun u hu => Classical.byContradiction fun hf => hall ⟨u,hu,hf⟩)
  obtain ⟨t,ht,ht',hd⟩ := parameter x hδ
  obtain ⟨v,hv,he,hv'⟩ := norm_one h (lt_min zero_lt_one
    (by positivity : 0 < t/(K+1)))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hv'
  obtain ⟨hn,hn'⟩ := opposite hv
  have hp := estimate hm hk hx hs ht ht' hd hv h₁.le
  have hq := estimate hm hk hx hs ht ht' hd hn (by simpa using h₁.le)
  rw [flip,norm_neg,hn'] at hq
  have ht₀ : K*‖v‖ < t := by
    rw [lt_div_iff₀ (by positivity)] at h₂
    linarith only [h₂,norm_nonneg v]
  rw [he] at hp hq
  linarith only [hp,hq,mul_lt_mul_of_pos_right ht₀ ht]

theorem obstruction (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (h : Unbounded μ Ω k) :
    ∃ x ∈ disk μ Ω k, ∀ T : ℝ, 0 < T →
      ¬ ∃ u v : ℝ → Space μ, u 0 = x ∧ Ascending.Path T u v ∧
        ∀ᵐ t : ℝ, t ∈ Ioo 0 T → Weak Ω k (u t) (v t) := by
  obtain ⟨x,hx,hs⟩ := no_slope hm hk h
  refine ⟨x,hx,?_⟩
  rintro T ht ⟨u,v,hu,hp,hw⟩
  subst x
  exact hs (Ascending.necessary ht hp hx.1 (lower _ _ hm hk)
    (hw.mono fun t ht ht' => (ht ht').supports hm hk))

#print axioms obstruction

end NonLocalLib.Kernel.JumpForm
