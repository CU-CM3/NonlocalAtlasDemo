module
public import NonLocalLib.Kernel.LongLocal
public import NonLocalLib.Kernel.LongRate
public import NonLocalLib.Kernel.TimeTestFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vector test fields at either prescribed or bond-dependent radii
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {q x ξ : Body d} {U : Set (Body d)} {φ : Body d → Body d}
    {L : Body d → ℝ} {δ : ℕ → ℝ} {μ : Measure (Body d)}
    {G : Body d → Body d →L[ℝ] Body d}
open NonLocalLib.Kernel.Slicing

theorem long_family (hq : ‖q‖ = 1) (hU : IsOpen U)
    (hφ : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ) (hs : tsupport φ ⊆ U)
    (hr : ∀ᵐ ξ ∂μ, radius ξ ≤ 1)
    (hl : Measurable L) (hL : ∀ ξ, radius ξ ≤ 1 → L ξ ∈ Ioc (0:ℝ) 1)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) :
    ∃ M, TestFamily μ U (fun n => longProbe q L (δ n) φ) (longRate q (fderiv ℝ φ)) M := by
  obtain ⟨M,hM⟩ := (hk.fderiv ℝ).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  refine ⟨M,fun n => long_probe_meas q hl (δ n) hφ.continuous,
    long_meas q (hφ.continuous_fderiv one_ne_zero),?_,?_,?_⟩
  · intro n
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hr] with y hy
    obtain ⟨u,_,hu⟩ := long_probe_slope hφ (hd n) (hL y.1 hy).1 q y.2
    change |longProbe q L (δ n) φ (y.1,y.2)| ≤ M
    rw [hu]
    exact (long_op _ hq _).trans (hM _)
  · exact .of_forall fun y => (long_op _ hq y.1).trans (hM _)
  intro η hη
  obtain ⟨r,hr',h⟩ := long_local (L := L) hq hU hφ hk hs hη
  refine ⟨r,hr',?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds hr')] with n hn
  filter_upwards [hr] with ξ hξ
  exact h ξ ((norm_le_radius ξ).trans hξ) (hL ξ hξ) (δ n) ⟨hd n,hn.le⟩

theorem long_chord (hq : ‖q‖ = 1) (ε : ℝ) (φ : Body d → Body d)
    {y : Pair d} (hy : y.1 ≠ 0) :
    NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) ε φ y =
      longProbe q radius ε φ y := by
  have hp : radius y.1 • direction q y.1 = y.1 := by
    simp only [radius,direction,hy,ite_false,smul_inv_smul₀ (norm_ne_zero_iff.mpr hy)]
  rw [longProbe,mul_smul,hp]
  rfl

#print axioms long_family
#print axioms long_chord

end NonLocalLib.Kernel.BondPassage
