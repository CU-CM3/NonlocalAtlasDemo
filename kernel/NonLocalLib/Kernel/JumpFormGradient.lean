module

public import NonLocalLib.Kernel.AscendingNecessary
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import NonLocalLib.Kernel.JumpFormExterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Identifying the concrete form with its graph
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.JumpForm

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {k : X × X → ℝ} {Ω : Set X} {u v : Space μ}

def delta (k : X × X → ℝ) (u : Space μ) :=
  JumpSpace.jump (fun z => Real.sqrt (k z)) u

theorem delta_sq (hk : ∀ z, 0 ≤ k z) (u : Space μ) (z : X × X) :
    ‖delta k u z‖^2 = integrand k u z := by
  rw [delta,JumpSpace.jump,Real.norm_eq_abs,sq_abs,Real.inner_apply,mul_pow,
    Real.sq_sqrt (hk z),integrand,mul_comm]

theorem graph_iff (hm : Measurable k) (hk : ∀ z, 0 ≤ k z) :
    u ∈ domain μ Ω k ↔ ∃ q, WithLp.toLp 2 (u,q) ∈ graph μ Ω k := by
  have hu := (Lp.stronglyMeasurable u).measurable
  have hd : Measurable (delta k u) := by
    unfold delta JumpSpace.jump
    simp only [Real.inner_apply]
    exact ((hu.comp measurable_fst).sub (hu.comp measurable_snd)).mul hm.sqrt
  have he : MemLp (delta k u) 2 (μ.prod μ) ↔ Integrable (integrand k u) (μ.prod μ) := by
    rw [memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable]
    simp_rw [delta_sq hk]
  constructor
  · rintro ⟨h₀,h₁⟩
    have h := he.mpr h₁
    exact ⟨h.toLp _,h.coeFn_toLp,h₀⟩
  · rintro ⟨q,hq,h₀⟩
    have ht : (q : X × X → ℝ) =ᵐ[μ.prod μ] delta k u := hq
    exact ⟨h₀,he.mp ((memLp_congr_ae ht).mp (Lp.memLp q))⟩

theorem identify (hk : ∀ z, 0 ≤ k z) {p q : Space (μ.prod μ)}
    (hu : WithLp.toLp 2 (u,p) ∈ graph μ Ω k) (hv : WithLp.toLp 2 (v,q) ∈ graph μ Ω k) :
    ⟪q,p⟫ = form k u v := by
  have he : (p : X × X → ℝ) =ᵐ[μ.prod μ] delta k u := hu.1
  have hf : (q : X × X → ℝ) =ᵐ[μ.prod μ] delta k v := hv.1
  rw [L2.inner_def,form]
  apply integral_congr_ae
  filter_upwards [he,hf] with z h₁ h₂
  rw [h₁,h₂]
  simp only [delta,JumpSpace.jump,Real.inner_apply,product]
  linear_combination (u z.1-u z.2)*(v z.1-v z.2) * (Real.sq_sqrt (hk z))

theorem pairing_negative (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    {p : Space (μ.prod μ)} (hu : WithLp.toLp 2 (u,p) ∈ graph μ Ω k)
    (hv : WithLp.toLp 2 (v,p) ∈ (graph μ Ω k)ᗮ) :
    Weak Ω k u (-v) := by
  refine ⟨(graph_iff hm hk).mpr ⟨p,hu⟩,?_⟩
  intro y hy
  obtain ⟨q,hq⟩ := (graph_iff hm hk).mp hy
  have he := ((graph μ Ω k).mem_orthogonal _).mp hv _ hq
  rw [WithLp.prod_inner_apply] at he
  change ⟪y,v⟫+⟪q,p⟫ = 0 at he
  rw [inner_neg_right,← identify hk hu hq]
  linarith only [he]

end NonLocalLib.Kernel.JumpForm
