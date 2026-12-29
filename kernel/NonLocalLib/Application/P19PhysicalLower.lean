module
public import NonLocalLib.Application.P19BoundedReconstruction
public import NonLocalLib.Kernel.InfluenceMass
public import NonLocalLib.Application.P19PhysicalPrice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · From the physical peridynamic energy to the complete lower inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

open NonLocalLib.Application.P19Slicing
variable {q : Body d} {K a β M : ℝ} {W f : ℝ → ℝ} {δ : ℕ → ℝ}
  {z : ℕ → Body d → Body d}


open NonLocalLib.Application.P19
variable {v : ℕ → SliceField U (Body d)} {x : SliceField U (Body d)} {C : ℝ}

/-- The large-scale estimate works for any vanishing sequence of positive
horizons, in particular for every convergent subsequence of reciprocal horizons.
The positive total influence is the denominator in (4.2)–(4.3). -/
theorem physical_lower [NeZero d] (hdim : d = k+1) (hk : 0 < k)
    (L : Material W f K a β) (hin : 0 < ballInfluence d W)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 x)) (hM : 0 ≤ M)
    (hzM : ∀ n, ∀ᵐ y ∂volume.restrict U, ‖v n y‖ ≤ M)
    (hC : ∀ n, Horizon.PD (δ n) W f (v n) ≤ C) :
    (∀ᵐ y ∂volume.restrict U, ‖x y‖ ≤ M) ∧
      ∃ s : Deformation k U (⇑x), fractureEnergy s (axes d) a β W ≤
        liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop := by
  let q := axes d 0
  have hq : ‖q‖ = 1 := (axes d).norm_eq_one _
  have he : (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) = fun n =>
      (longitudinal hq).potential U (normalization d) W f (δ n) (zeroOutside (v n)) :=
    funext fun n => physical_slice L hq hU hb (hd n) (v n)
  have hl : liminf (fun n => ENNReal.ofReal (Horizon.PD (δ n) W f (v n))) atTop < ∞ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal C) ?_ ENNReal.ofReal_lt_top
    refine le_trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)) ?_
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n => ENNReal.ofReal_le_ofReal (hC n))
  have hwm (n) : ∀ᵐ y ∂volume.restrict U, ‖zeroOutside (v n) y‖ ≤ M := by
    filter_upwards [zero_inside hU (v n),hzM n] with y hy hb'
    rwa [hy]
  rw [he] at hl ⊢
  exact nonlocal_reconstruction hdim hk hq L.cap L.meas L.bound L.concave L.continuous
    L.initial L.start L.stop hU hb hd hdl (Lp.stronglyMeasurable x).measurable
    (fun n => zero_meas hU (v n)) (Lp.memLp x) (zero_limit hU hv)
    hM hwm L.nonneg ((positive_moment_iff L.meas L.nonneg L.bound).mpr hin) hl

#print axioms physical_lower

end NonLocalLib.Application.P19.BoundedDeformation
