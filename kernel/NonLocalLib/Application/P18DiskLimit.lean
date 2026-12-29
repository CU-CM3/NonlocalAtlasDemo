module
public import NonLocalLib.Application.P18VisibleLower
public import NonLocalLib.Application.P18VisibleLimit
public import NonLocalLib.Kernel.EnergyLiminf
public import NonLocalLib.Kernel.WorkWithLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · The extended limit on classes and its lower comparison on actual sequences
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondPassage
open NonLocalLib.Kernel.FractureScale NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow
variable {U S : Set (Body 2)} {φ : Body 2 → ℝ} {G : Body 2 → Body 2} {q : Body 2}
variable {f p J : ℝ → ℝ} {a b K C M B ε T ρ t : ℝ} {δ : ℕ → ℝ}
variable {u v g : SliceField U ℝ} {z : ℕ → SliceField U ℝ}
variable {O : Set (Body 2)} {w : Body 2 → ℝ} {whole : Bool}

def diskLimit (whole : Bool) (J f : ℝ → ℝ) (δ : ℕ → ℝ) (u : SliceField U ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (physicalEnergy U (origins whole U) J f (δ n) u)) atTop

theorem bounded_version (hU : IsOpen U) (hM : 0 ≤ M)
    (hv : Tendsto z atTop (𝓝 u)) (hm : ∀ n, ∀ᵐ x ∂volume.restrict U, ‖z n x‖ ≤ M) :
    ∃ w, BoundedVersion u w M := by
  refine has_version hU hM ?_
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp hv).exists_seq_tendsto_ae
  filter_upwards [hφ,ae_all_iff.mpr hm] with y hy hb
  exact le_of_tendsto hy.norm (Eventually.of_forall fun n => hb (φ n))

theorem disk_lower (whole : Bool) (hq : ‖q‖ = 1) (H : Law f p a b) (hj : Measurable J) (hJ : ∀ r ∈ Icc (0:ℝ) 1, J r ∈ Icc 0 K)
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hO : IsOpen O) (hB : Bornology.IsBounded O) (hi : closure U ⊆ O)
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hM : 0 ≤ M) (hw : BoundedVersion u w M)
    (hc : Convex ℝ U) (hv : Tendsto z atTop (𝓝 u))
    (he : ∀ n, physicalEnergy U (origins whole U) J f (δ n) (z n) ≤ B) :
    diskLimit whole J f δ u < ∞ ∧
    (∀ c < (diskLimit whole J f δ u).toReal, ∀ᶠ n in atTop,
      c < physicalEnergy U (origins whole U) J f (δ n) (z n)) ∧
    Tendsto (fun n => physicalEnergy U (origins whole U) J f (δ n) u)
      atTop (𝓝 (diskLimit whole J f δ u).toReal) := by
  have hl := visible_limit whole hq H hj hJ hU hb hO hB hi hd ht hM hw hc
  have hn : ∀ n, 0 ≤ physicalEnergy U (origins whole U) J f (δ n) (z n) :=
    fun _ => ENNReal.toReal_nonneg
  have hs := visible_lower whole hq H hj hJ hU hb hO hB hd ht hM hw hv
  have hf := (NonLocalLib.Kernel.Slicing.real_energy hn he hs).1
  rw [diskLimit,hl.liminf_eq]
  refine ⟨hf,below_liminf hs hn,?_⟩
  refine ((ENNReal.tendsto_toReal hf.ne).comp hl).congr' ?_
  exact .of_forall fun n => ENNReal.toReal_ofReal ENNReal.toReal_nonneg

#print axioms bounded_version
#print axioms disk_lower

end NonLocalLib.Application.P18.ScalarSections
