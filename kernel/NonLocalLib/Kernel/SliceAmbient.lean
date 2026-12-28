module

public import NonLocalLib.Kernel.SliceKernelMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A nonlocal fracture potential controls almost every line and its integrated energy -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w : Body d → V} {z : ℕ → Body d → V} {q : Body d} {δ : ℕ → ℝ}

variable (P : Projection (Body d) V)

theorem Projection.potential_extend (he : 0 < ε) (C : ℝ) (J f : ℝ → ℝ) (w : Body d → V) :
    P.potential U C J (extend f) ε w = P.potential U C J f ε w := by
  unfold potential
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro ξ
  rw [extend,max_eq_right (by positivity)]

theorem Projection.ambient [BorelSpace V] [SecondCountableTopology V]
    (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hL : liminf (fun n => P.potential U C J f (δ n) (z n)) atTop < ∞) :
    let e := direction q
    let ν := lineMeasure (bondMeasure d C J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) (P.sectionAt e w p) ∧
      MemLp (P.sectionAt e w p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b (P.sectionAt e w p))
      (liminf (fun n => P.potential U C J f (δ n) (z n)) atTop) := by
  have H := extended hc hf ha hr ht
  have := weight_finite d hC hK hJ
  have heq (n : ℕ) :
      P.energy (bondMeasure d C J) U (direction q) (fun i => δ n*radius i) (extend f) (z n) =
      P.potential U C J f (δ n) (z n) :=
    (P.energy_eq H (hd n) C hj q (hz n)).trans (P.potential_extend (hd n) _ _ _ _)
  have ha' : ∀ n, AEStronglyMeasurable (z n-w) (volume.restrict U) :=
    fun n => ((hz n).sub hw).aestronglyMeasurable
  simp_rw [← heq] at hL ⊢
  exact P.integral_lower H (direction_meas q) (dir_unit hq) radius_meas radius_pos hU hb
    hd hdl hw hz hu ha' hv hM hzM hL

#print axioms Projection.potential_extend
#print axioms Projection.ambient
end NonLocalLib.Kernel.SliceLimit
