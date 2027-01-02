module

public import NonLocalLib.Application.B7FlowTrace
public import NonLocalLib.Application.B7FlowEvolution
public import NonLocalLib.Kernel.JumpBilinear
public import NonLocalLib.Kernel.JumpFormSupport
public import NonLocalLib.Kernel.JumpFormClosure
public import NonLocalLib.Application.B8AdjointEvolve
public import NonLocalLib.Kernel.JumpFormGradient
public import NonLocalLib.Kernel.AscendingContract
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# B8 · Existence in the energy class and uniqueness for integrable velocity
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.B8.Adjoint

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.B7.Flow
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpForm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {k : X × X → ℝ} {Ω : Set X} {T : ℝ} {x : Space μ} {u w : ℝ → Space μ}

def Dissipative (Ω : Set X) (k : X × X → ℝ) (T : ℝ) (x : Space μ) (u : ℝ → Space μ) :=
  u 0 = x ∧ ∃ v, Ascending.Path T u v ∧
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → Weak Ω k (u t) (-v t)

def Strong (Ω : Set X) (k : X × X → ℝ) (T : ℝ) (x : Space μ) (u : ℝ → Space μ) :=
  ∃ v q, Solution (graph μ Ω k) T x u v q

theorem Strong.law (hu : Strong Ω k T x u) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) :
    Dissipative Ω k T x u := by
  obtain ⟨v,q,h₀,hv,_,_,_,h⟩ := hu
  refine ⟨h₀,v,hv,?_⟩
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with t ht hi
  obtain ⟨he,hf⟩ := ht (Ioo_subset_Ioc_self hi)
  exact pairing_negative hm hk he hf

theorem Dissipative.unique (hu : Dissipative Ω k T x u) (hw : Dissipative Ω k T x w)
    (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) : EqOn u w (Icc 0 T) := by
  obtain ⟨h₀,v,hv,h₁⟩ := hu
  obtain ⟨h₀',p,hp,h₂⟩ := hw
  apply Ascending.uniqueness hv hp (h₀.trans h₀'.symm)
  filter_upwards [h₁,h₂] with t ht ht' hi
  have h := ((ht hi).supports hm hk).pair ((ht' hi).supports hm hk)
  rw [show -v t - -p t = -(v t-p t) by abel,inner_neg_right] at h
  exact neg_nonneg.mp h

theorem descent (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) (ht : 0 < T)
    (hx : x ∈ domain μ Ω k) :
    ∃ u, Strong Ω k T x u ∧ Dissipative Ω k T x u ∧
      ∀ w, Dissipative Ω k T x w → EqOn u w (Icc 0 T) := by
  obtain ⟨y,hy⟩ := (graph_iff hm hk).mp hx
  obtain ⟨u,v,q,hs⟩ := evolve (graph_closed _ _ _) ht hy
  have h : Strong Ω k T x u := ⟨v,q,hs⟩
  have he := h.law hm hk
  exact ⟨u,h,he,fun _ h' => he.unique h' hm hk⟩

#print axioms descent

end NonLocalLib.Application.B8.Adjoint
