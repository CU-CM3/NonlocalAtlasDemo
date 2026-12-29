module
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential bounded pointwise closure of compact interior tests
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {D A B : Set E} {u v : E → ℝ}

/-- The closure used to pass from distributional testing to Borel
localization. All the intermediate functions take values in [0,1]. -/
inductive Interior (D : Set E) : (E → ℝ) → Prop
| test (u : E → ℝ) (hd : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ D) (hb : ∀ x, u x ∈ Icc 0 1) : Interior D u
| limit (u : E → ℝ) (v : ℕ → E → ℝ) (h : ∀ n, Interior D (v n))
    (ht : ∀ x, Tendsto (fun n => v n x) atTop (𝓝 (u x))) : Interior D u

theorem Interior.bound (h : Interior D u) (x : E) : u x ∈ Icc 0 1 := by
  induction h with
  | test _ _ _ _ hb => exact hb x
  | limit _ _ _ ht ih =>
    exact isClosed_Icc.mem_of_tendsto (ht x) (Eventually.of_forall ih)

theorem Interior.off (h : Interior D u) {x : E} (hx : x ∉ D) : u x = 0 := by
  induction h with
  | test _ _ _ hs _ =>
    exact by_contra fun hh => hx (hs (subset_tsupport _ hh))
  | limit _ _ _ ht ih =>
    exact tendsto_nhds_unique (ht x) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (ih n).symm))

theorem Interior.cut (h : Interior D u) (g : Interior D v) :
    Interior D (fun x => u x * (1 - v x)) := by
  induction h with
  | limit a b h ht ih =>
    exact .limit _ _ ih (fun x => (ht x).mul tendsto_const_nhds)
  | test a hd hc hs hb =>
    induction g with
    | limit b c h ht ih =>
      exact .limit _ _ ih (fun x => tendsto_const_nhds.mul (tendsto_const_nhds.sub (ht x)))
    | test b gd gc gs gb =>
      apply Interior.test _ (hd.mul (contDiff_const.sub gd)) (hc.mul_right (f':=fun x => 1-b x))
        (tsupport_mul_subset_left.trans hs)
      intro x
      exact ⟨mul_nonneg (hb x).1 (sub_nonneg.mpr (gb x).2),
        (mul_le_of_le_one_right (hb x).1 (sub_le_self 1 (gb x).1)).trans (hb x).2⟩

variable [MeasurableSpace E] [BorelSpace E]

theorem Interior.measurable (h : Interior D u) : Measurable u := by
  induction h with
  | test _ hd _ _ _ => exact hd.continuous.measurable
  | limit _ _ _ ht ih =>
    exact measurable_of_tendsto_metrizable (fun n => ih n) (tendsto_pi_nhds.mpr ht)

#print axioms Interior.bound
#print axioms Interior.off
#print axioms Interior.cut
#print axioms Interior.measurable

end NonLocalLib.Kernel.Slicing
