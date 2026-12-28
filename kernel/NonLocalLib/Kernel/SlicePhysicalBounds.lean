module

public import NonLocalLib.Kernel.SliceUpperGlobal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Energy bounds on the zero-extended body and on its interior -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric

open scoped ENNReal RealInnerProductSpace

variable {f : ℝ → ℝ} {a b h x A B : ℝ} {D : Set ℝ} {u : ℝ → ℝ}
variable {R : Derivative D u}

variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ} {e : ι → Body d} {r : ι → ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {K C : ℝ}


variable {J : ℝ → ℝ} {ε M : ℝ} {q : Body d} {δ : ℕ → ℝ}

variable (P : Projection (Body d) V)

def Projection.insideCost (μ : Measure (Body d)) (e : Body d → Body d) (U : Set (Body d))
    (a b : ℝ) (w : Body d → V) :=
  ∫⁻ p, griffith (windowSet U e p) a b (P.sectionAt e w p) ∂lineMeasure μ e

theorem Projection.physical_upper (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hw : Measurable w)
    (hs : ∀ᵐ p ∂lineMeasure (bondMeasure d C J) (direction q),
      FiniteSBV univ (P.sectionAt (direction q) w p))
    (he : 0 < ε) :
    P.potential U C J f ε w ≤ P.fullCost (bondMeasure d C J) (direction q) a b w := by
  have H := extended hc hf ha hr ht
  have := weight_finite d hC hK hJ
  have hh := P.global_upper H (tangential_limit hc hf ha hr ht) hU hb (direction_meas _)
    (dir_unit hq) hw hs (r := fun i => ε*radius i) (measurable_const.mul radius_meas)
    (fun i => mul_pos he (radius_pos i))
  rwa [P.energy_eq H he C hj q hw,P.potential_extend he] at hh

variable [BorelSpace V] [SecondCountableTopology V] {z : ℕ → Body d → V}

theorem Projection.physical_lower (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M) :
    P.insideCost (bondMeasure d C J) (direction q) U a b w ≤
      liminf (fun n => P.potential U C J f (δ n) (z n)) atTop := by
  rcases lt_or_eq_of_le (le_top :
    liminf (fun n => P.potential U C J f (δ n) (z n)) atTop ≤ ∞) with hl|hl
  · exact (P.ambient hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv hM hzM hl).2.le
  exact le_top.trans_eq hl.symm

#print axioms Projection.physical_upper
#print axioms Projection.physical_lower
end NonLocalLib.Kernel.SliceLimit
