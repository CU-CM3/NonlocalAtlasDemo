module

public import NonLocalLib.Application.P4Moments
public import NonLocalLib.Kernel.LongitudinalOperator
public import NonLocalLib.Kernel.RadialSystem
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P4 · The whole-space normalization in Theorem 1

Here m is the full moment in (4). The earlier body definition named
moment is φ = m/3. Nonzero limiting shear gives finite positive moments
for every sufficiently small horizon, without a fixed rescaled shape.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Navier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.Longitudinal
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Application.P4.Body
open MeasureTheory FourierTransform TemperedDistribution Module
open scoped SchwartzMap LineDeriv

abbrev Index := Fin 3
abbrev Field := Index → Data V
abbrev Basis := OrthonormalBasis Index ℝ V

def mass (w : ℝ → ℝ) := ∫ z : V, w ‖z‖ * ‖z‖ ^ 2
def phi (w : ℝ → ℝ) := mass w / 3
def kernel (w : ℝ → ℝ) (r : ℝ) := w r / phi w
def shear (η : ℝ) (w : ℝ → ℝ) := η * mass w / 15
def pressure (κ η : ℝ) (w : ℝ → ℝ) := κ - η * phi w / 3
def lame (κ μ : ℝ) := κ - 2 * μ / 3
def radial (w : ℝ → ℝ) (x y : V) := w (dist x y)

structure Horizons (W : ℝ → ℝ → ℝ) (η μ : ℝ) : Prop where
  eta : 0 < η
  modulus : 0 < μ
  shape : ∀ᶠ δ in 𝓝[>] (0:ℝ), Measurable (W δ) ∧
    (∀ r, 0 ≤ r → 0 ≤ W δ r) ∧ ∀ r, δ ≤ r → W δ r = 0
  limit : Tendsto (fun δ => η / 15 * ∫ z in ball (0 : V) δ, ‖z‖ ^ 2 * W δ ‖z‖)
    (𝓝[>] (0:ℝ)) (𝓝 μ)

structure Good (δ : ℝ) (w : ℝ → ℝ) : Prop where
  small : δ ≤ 1
  measurable : Measurable w
  nonneg : ∀ r, 0 ≤ r → 0 ≤ w r
  support : ∀ r, δ ≤ r → w r = 0
  positive : 0 < mass w

variable {W : ℝ → ℝ → ℝ} {w : ℝ → ℝ} {δ η μ : ℝ}

theorem mass_ball (hs : ∀ r, δ ≤ r → w r = 0) :
    mass w = ∫ z in ball (0 : V) δ, ‖z‖ ^ 2 * w ‖z‖ := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : ‖z‖ < δ
  · simp [Set.indicator,hz,mul_comm]
  simp [Set.indicator,hz,hs _ (le_of_not_gt hz)]

theorem moment_identity (w : ℝ → ℝ) (x : V) :
    P4.moment volume (radial w) x = phi w := by
  have he : (∫ y, P4.momentDensity (radial w) x y) =
      ∫ z, P4.momentDensity (radial w) x (z+x) :=
    (integral_add_right_eq_self (fun y => P4.momentDensity (radial w) x y) x).symm
  rw [P4.moment,he,phi,mass]
  simp [P4.momentDensity,radial,dist_comm x,dist_eq_norm,mul_comm]

theorem sigma_identity (κ η : ℝ) (w : ℝ → ℝ) (x : V) :
    Body.sigma univ (radial w) (fun _ => κ) (fun _ => η) x = pressure κ η w := by
  rw [Body.sigma,Measure.restrict_univ,moment_identity,pressure]

theorem Horizons.shear_limit (h : Horizons W η μ) :
    Tendsto (fun δ => shear η (W δ)) (𝓝[>] (0:ℝ)) (𝓝 μ) := by
  refine h.limit.congr' ?_
  filter_upwards [h.shape] with δ hδ
  rw [shear,mass_ball hδ.2.2]
  ring

theorem Horizons.good (h : Horizons W η μ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), Good δ (W δ) := by
  filter_upwards [h.shape,h.shear_limit.eventually (lt_mem_nhds h.modulus),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with δ hδ hp hs
  refine ⟨le_of_lt hs,hδ.1,hδ.2.1,hδ.2.2,?_⟩
  by_contra! hn
  exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos h.eta.le hn) (by norm_num : (0:ℝ) ≤ 15))) hp

theorem Good.normalized (h : Good δ w) : Profile V (kernel w) := by
  have hm := h.positive
  have hp : 0 < phi w := by unfold phi; positivity
  have hi : Integrable (fun z : V => w ‖z‖ * ‖z‖ ^ 2) :=
    Classical.byContradiction fun hh => hm.ne' (integral_undef hh)
  have he : (fun z : V => kernel w ‖z‖ * ‖z‖ ^ 2) =
      fun z : V => (w ‖z‖ * ‖z‖ ^ 2) / phi w := by
    funext z
    rw [kernel,div_mul_eq_mul_div]
  refine ⟨h.measurable.div_const _,fun r hr => div_nonneg (h.nonneg r hr) hp.le,
    fun r hr => by rw [kernel,h.support r (h.small.trans hr.le),zero_div],?_,?_⟩
  · rw [he]
    exact hi.div_const _
  · rw [he,integral_div]
    change mass w / phi w = (finrank ℝ V : ℝ)
    norm_num [V,phi]
    field_simp

theorem Horizons.shrinks (h : Horizons W η μ) :
    Shrinking V (fun δ => kernel (W δ)) := by
  filter_upwards [h.good] with δ hδ
  exact ⟨hδ.normalized,fun r hr => by rw [kernel,hδ.support r hr,zero_div]⟩

theorem pressure_split (κ η : ℝ) (w : ℝ → ℝ) :
    pressure κ η w = lame κ (shear η w) - shear η w := by
  unfold pressure phi shear lame
  ring

theorem Horizons.pressure_limit (h : Horizons W η μ) (κ : ℝ) :
    Tendsto (fun δ => pressure κ η (W δ)) (𝓝[>] (0:ℝ)) (𝓝 (lame κ μ - μ)) := by
  simp_rw [pressure_split,lame]
  exact (tendsto_const_nhds.sub ((h.shear_limit.const_mul _).div_const _)).sub h.shear_limit

end NonLocalLib.Application.P4.Navier
