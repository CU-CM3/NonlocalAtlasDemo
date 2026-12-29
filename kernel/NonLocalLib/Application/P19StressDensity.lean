module
public import NonLocalLib.Application.P19VectorWave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Integrability of the elastic work, inertia and load in the weak balance
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}
open NonLocalLib.Kernel.TimeProbes
variable {Ψ dΨ d₂Ψ : ℝ → SliceField U (Body d)} {Φ : ℝ → Body d → Body d}
  {G : ℝ → Body d → Body d →L[ℝ] Body d} {F : ℝ × Body d → Body d}

theorem spatial_work [NeZero d] (s : Deformation k U w)
    (R : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hb : Bornology.IsBounded U) (hsub : D ⊆ U)
    (he : fractureEnergy s (axes d) a β W < ∞)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) :
    IntegrableOn (fun x => elasticPair (axes d) (s.strain x) (fderiv ℝ φ x)) D := by
  let : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hq := (axes d).norm_eq_one 0
  have hn := normalization_nonneg d
  let := weight_finite d hn R.cap R.bound
  have hr := (positive_moment_iff R.meas R.nonneg R.bound).mpr hin
  have hg := s.rate_mem hq R hr he
  have hh := (long_multiply hq hφ hk hg).integral_prod_right
  have hp : 0 < normalization d := inv_pos.mpr (Horizon.omega_pos d)
  have ho := omega_pos d
  have ht : 0 < normalization d * (omega d * radialMass d W) / (d+2:ℝ) := by positivity
  refine IntegrableOn.mono_set ?_ hsub
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr ht.ne') _).mp
  exact hh.congr (.of_forall fun x =>
    contract_two (axes d) (s.strain x) (fderiv ℝ φ x) R.meas R.nonneg R.bound hr hn hq)

theorem vector_terms [IsFiniteMeasure (volume.restrict U)] (hc : Continuous F)
    (hk : HasCompactSupport F) (hy : ContinuousOn y (Icc 0 T)) :
    IntegrableOn (fun t => ∫ x in U, ⟪y t x,F (t,x)⟫) (Icc 0 T) := by
  have h := slice_cont (curve_rep U hc hk) (hk.uniformContinuous_of_continuous hc)
  simp_rw [← section_inner_vector _ hc hk]
  exact (hy.inner (𝕜 := ℝ) h.continuousOn).integrableOn_Icc

#print axioms spatial_work
#print axioms vector_terms

end NonLocalLib.Application.P19.IntegralGeometry
