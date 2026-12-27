module

public import NonLocalLib.Application.B7FlowCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · All zero-extended L² data belong to the pivot closure
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

open C7Graph C7Comparison C7Forms
variable {d : Data E ℝ} {C D : ℝ}

open B7Cancellation
open scoped ContDiff

variable {Ω : Set E} {k a q : E × E → ℝ} {φ : E → ℝ}


theorem graph_test (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (hs : ∀ z, k (Prod.swap z) = k z) (hL : LocalMoment k)
    (hd : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (ho : tsupport φ ⊆ Ω) :
    ∃ u : (scalar Ω k a q).space, ⇑((scalar Ω k a q).state u) =ᵐ[volume] φ := by
  let d := scalar Ω k a q
  have hp : MemLp φ 2 volume := hd.continuous.memLp_of_hasCompactSupport hc
  have hg : MemLp (d.grad k φ) 2 ν := finite_increment hm hk hs hL hd hc
  let z := WithLp.toLp 2 (hp.toLp φ,hg.toLp (d.grad k φ))
  have hz : z ∈ d.space := by
    constructor
    · change ∀ᵐ x, x ∉ Ω → hp.toLp φ x = 0
      filter_upwards [hp.coeFn_toLp] with x hx
      rw [hx]
      exact fun hh => image_eq_zero_of_notMem_tsupport (fun h => hh (ho h))
    exact hg.coeFn_toLp.trans (d.grad_congr k hp.coeFn_toLp.symm)
  exact ⟨⟨z,hz⟩,hp.coeFn_toLp⟩

theorem initial (hΩ : IsOpen Ω) (hm : Measurable k) (hk : ∀ z, 0 ≤ k z)
    (hs : ∀ z, k (Prod.swap z) = k z) (hL : LocalMoment k)
    (x : X) (hx : ∀ᵐ z, z ∉ Ω → x z = 0) :
    x ∈ closure (range (scalar Ω k a q).state) := by
  let d := scalar Ω k a q
  change x ∈ closure (LinearMap.range d.state.toLinearMap : Set X)
  rw [← Submodule.topologicalClosure_coe,← Submodule.orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  have h : ∀ᵐ z, z ∈ Ω → y z = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp y).locallyIntegrable (by norm_num)).locallyIntegrableOn _)
    intro ψ hd hc ho
    obtain ⟨u,hu⟩ := graph_test (a := a) (q := q) hm hk hs hL hd hc ho
    have he : ⟪d.state u,y⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hy _ ⟨u,rfl⟩
    rw [L2.inner_def] at he
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [hu] with z hz
    rw [Real.inner_apply,smul_eq_mul,show d.state u z = ψ z from hz]
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h,hx] with z hh hh'
  change ⟪y z,x z⟫ = 0
  by_cases hz : z ∈ Ω
  · rw [hh hz,inner_zero_left]
  rw [hh' hz,inner_zero_right]

#print axioms initial

end NonLocalLib.Application.B7.Flow
