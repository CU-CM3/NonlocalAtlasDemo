module
public import NonLocalLib.Application.P18PhysicalCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Initial data using the one-sided mean traces and distributional formula (2.3)–(2.7)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ}

/-- The initial distributional derivative of the zero-extended displacement
is prescribed only in the interior. Its density and signed amplitude are
integrable. This definition does not require a graph cover, a priori
chord integrability, or an upper bound for any nonlocal energy. -/
structure PlanarData (D : Set (Body 2)) (u : Body 2 → ℝ) (a β : ℝ) (W : ℝ → ℝ) where
  G : Body 2 → Body 2
  density : IntegrableOn G D
  R : RecordedTraces (genuineJump D u) u
  finite : IntegrableOn (fun x => R.pos x - R.neg x) (genuineJump D u) (surface 1 (Body 2))
  weak : ∀ e : Body 2, ‖e‖ = 1 → ∀ φ : Body 2 → ℝ,
    ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ D →
    -(∫ x in D, u x * fderiv ℝ φ x e) =
      (∫ x in D, ⟪G x,e⟫ * φ x) +
      ∫ x in genuineJump D u, (R.pos x - R.neg x) * ⟪R.N x,e⟫ * φ x ∂surface 1 (Body 2)
  initial : ENNReal.ofReal (Real.pi * a * radialMass 2 W) * gradientMass D G +
    ENNReal.ofReal (2 * Real.pi * β * radialMass 2 W) *
      surface 1 (Body 2) (genuineJump D u) < ∞

theorem planar_data {y : SliceField U ℝ} (ho : IsOpen U) (hb : Bornology.IsBounded U)
    (h : PlanarData U (zeroOutside y) a β W) :
    ∃ s : Variation U (genuineJump U (zeroOutside y)) (zeroOutside y),
      Faithful s ∧ fractureCost s a β W < ∞ := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hi : Integrable (zeroOutside y) volume :=
    (show IntegrableOn (⇑y) U volume from (Lp.memLp y).integrable (by norm_num)).integrable_indicator ho.measurableSet
  have hd : finrank ℝ (Body 2) = 1+1 := by simp [Body]
  refine ⟨⟨ho,hi.integrableOn,h.G,h.density,h.R.N,_,fun _ hx => hx.1,
    h.R.oriented hd (zero_meas ho _) hi,h.R.plus.sub h.R.minus,
    fun z hz => sub_ne_zero.mpr (h.R.data z hz).2.1,h.finite,h.weak⟩,?_,h.initial⟩
  intro z hz
  obtain ⟨_,h1,h2,h3⟩ := h.R.data z hz
  exact ⟨_,_,h1,h2,h3,rfl⟩

#print axioms planar_data

end NonLocalLib.Application.P18.ScalarSections
