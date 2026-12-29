module

public import NonLocalLib.Kernel.SliceAmbient
public import NonLocalLib.Kernel.SliceReadings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Lipton 2014, Theorem 3.1, (1.1)–(1.5) -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18Slicing
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.SliceLimit

open scoped ENNReal RealInnerProductSpace

variable {U : Set (Body 2)} {q : Body 2}
variable {f J : ℝ → ℝ} {a b M K : ℝ} {δ : ℕ → ℝ}
variable {w : Body 2 → ℝ} {z : ℕ → Body 2 → ℝ}

-- claim: P18-t3-1@2
/-- Antiplane strain energy. Apply the spatial lower bound to any time
slice on which the displacements converge strongly in L². With C = 1
the scalar bond has exactly the weight J / ε. This yields SBV on
almost all weighted lines and simultaneous control of the bulk and
jump costs. Spatial precompactness and planar rectifiability remain. -/
theorem integrated_lines (hq : ‖q‖ = 1)
    (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hw : Measurable w) (hz : ∀ n, Measurable (z n))
    (hu : MemLp w 2 (volume.restrict U))
    (hv : Tendsto (fun n => eLpNorm (z n - w) 2 (volume.restrict U)) atTop (𝓝 0))
    (hM : 0 ≤ M) (hzM : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M)
    (hL : liminf (fun n => (transverse 2).potential U 1 J f (δ n) (z n)) atTop < ∞) :
    let e := direction q
    let ν := lineMeasure (bondMeasure 2 1 J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((transverse 2).sectionAt e w p) ∧
      MemLp ((transverse 2).sectionAt e w p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((transverse 2).sectionAt e w p))
      (liminf (fun n => (transverse 2).potential U 1 J f (δ n) (z n)) atTop) :=
  (transverse 2).ambient hq zero_le_one hK hj hJ hc hf ha hr ht hU hb hd hdl hw hz hu hv
    hM hzM hL

#print axioms integrated_lines
end NonLocalLib.Application.P18Slicing
