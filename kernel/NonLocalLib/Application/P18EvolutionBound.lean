module
public import NonLocalLib.Application.P18InitialBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Common subsequence and a uniform Griffith budget from the original planar initial energy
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
variable {ρ T : ℝ} {load : ℝ → SliceField U ℝ} {q : Body 2}
    {u v A₀ g : ℕ → ℝ → SliceField U ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P18Translations NonLocalLib.Kernel.Slicing

variable {S : Set (Body 2)}

-- claim: P18-t3-1@2
/-- From planar initial data to a single uniformly converging trajectory,
with full distributional SBV structure at every time and a uniform bound
for its strain and fracture costs. Positive radial mass is explicit. -/
theorem planar_evolution
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable J) (hrm : 0 < radialMass 2 J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (stored U J f (δ n)) (u n) (v n) (A₀ n) (g n))
    (hu : ∀ n, u n 0 = u 0 0) (hv : ∀ n, v n 0 = v 0 0)
    (hconv : Convex ℝ U)
    (s₀ : Variation U S (zeroOutside (u 0 0))) (hinit : fractureCost s₀ a b J < ∞)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) :
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ) (R : ℝ),
    StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧
    TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) ∧ 0 < R ∧
    ∀ t ∈ Icc 0 T, ∃ s : Variation U (genuineJump U (x t)) (x t), Faithful s ∧
      fractureCost s a b J ≤ ENNReal.ofReal (Real.pi/2) * ENNReal.ofReal R := by
  obtain ⟨B,hB⟩ := planar_initial_bound s₀ hq hK hj hJ hrm hc hf ha hr ht hconv hb hinit
  obtain ⟨x,φ,R,hφ,hx,hux,hR,hs⟩ := compact_evolution hq hK hj hJ hc hf ha hr ht
    hU hb hd hdl hρ hload hm hu hv (fun n => hB _ (hd n)) hbound
  refine ⟨x,φ,R,hφ,hx,hux,hR,?_⟩
  intro t ht'
  obtain ⟨M,hM,hw⟩ := fixed_time_bounds hbound hux t ht'
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : IntegrableOn (⇑(x t)) U := (Lp.memLp (x t)).integrable (by norm_num)
  exact planar_budget hq hj hJ hrm ha (extended hc hf ha hr ht).cap hU hb hi hM hw
    ENNReal.ofReal_lt_top (hs t ht').1 (hs t ht').2

#print axioms planar_evolution

end NonLocalLib.Application.P18.ScalarSections
