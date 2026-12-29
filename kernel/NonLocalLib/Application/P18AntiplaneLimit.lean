module
public import NonLocalLib.Application.P18UniformData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Common limit evolution with a pointwise approximate gradient and a uniform real LEFM bound
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)}
variable {f J : ℝ → ℝ} {a b K : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {ρ T : ℝ} {load : ℝ → SliceField U ℝ}
open NonLocalLib.Application.P18Translations NonLocalLib.Kernel.Slicing

-- claim: P18-t3-1@2
/-- Theorem 3.1, pp. 27–28 and 32, with the material nondegeneracy
condition made explicit. Equation (2.9) uses the gradient of the
original stored potential. The initial data enter through (2.3)–(2.7).
The constant is independent of the horizons and the individual bounds
in (3.1). The same extracted trajectory has the properties in (2.4)
and (3.2) at every time. -/
theorem antiplane_limit
    (hK : 0 ≤ K) (hj : Measurable J) (hrm : 0 < radialMass 2 J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hconv : Convex ℝ U) (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (u₀ v₀ : SliceField U ℝ)
    (h₀ : PlanarData U (zeroOutside u₀) a b J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
    ∀ (u v A g : ℕ → ℝ → SliceField U ℝ),
    (∀ n, Motion ρ T load (stored U J f (δ n)) (u n) (v n) (A n) (g n)) →
    (∀ n, u n 0 = u₀) → (∀ n, v n 0 = v₀) →
    (∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) →
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧ TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, atTime U (x t) a b J C := by
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  obtain ⟨R,hR,hE⟩ := data_bound hq hK hj hrm hJ hc hf ha hr ht hU hb hconv hρ hload u₀ v₀ h₀
  refine ⟨Real.pi/2 * R,by positivity,?_⟩
  intro δ hd hdl u v A g hm hu hv hbound
  let W := fun n => stored U J f (δ n)
  have he := fun n => hE _ (hd n) _ _ _ _ (hm n) (hu n) (hv n)
  have hW (n : ℕ) (t : ℝ) (_ : t ∈ Icc 0 T) :
      ENNReal.ofReal (W n (u n t)) =
      (transverse 2).potential U 1 J f (δ n) (zeroOutside (u n t)) :=
    actual_energy hb hc hf ha hr ht hJ (hd n) _
  have hW' (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
      ENNReal.ofReal (W n (u n t)) =
      (transverse 2).potential U 1 J (NonLocalLib.Kernel.SliceLimit.extend f) (δ n)
        (zeroOutside (u n t)) := by
    rw [(transverse 2).potential_extend (hd n)]
    exact hW n t h
  obtain ⟨x,φ,hφ,hx,hux⟩ := time_compact hU hb hrm hj (fun t h => (hJ t h).1)
    (extended hc hf ha hr ht) hd hdl hρ hm he hW' hR.le hbound
  have hs := limiting_costs hq hK hj (fun t h => (hJ t h).2) hc hf ha hr ht hU hb
    hd hdl hρ he hW hbound hφ hux
  refine ⟨x,φ,hφ,hx,hux,?_⟩
  intro t ht'
  obtain ⟨M,hM,hw⟩ := fixed_time_bounds hbound hux t ht'
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : IntegrableOn (⇑(x t)) U := (Lp.memLp (x t)).integrable (by norm_num)
  have hβ := (extended hc hf ha hr ht).cap
  obtain ⟨s,hf',hp⟩ := planar_budget hq hj hJ hrm ha hβ hU hb hi hM hw
    ENNReal.ofReal_lt_top (hs t ht').1 (hs t ht').2
  exact physical_bound s hf' hb ha hβ hrm hR.le hp

#print axioms antiplane_limit

end NonLocalLib.Application.P18.ScalarSections
