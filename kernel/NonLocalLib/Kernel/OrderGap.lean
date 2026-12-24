module

public import NonLocalLib.Kernel.SignTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The directed L¹ distance

All comparisons are on equivalence classes modulo equality almost
everywhere. Integrability is required at each use of an integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.OrderGap
open SignTest MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X]

def gap (μ : Measure X) (u v : X → ℝ) := plus μ (u - v)
def distance (μ : Measure X) (u v : X → ℝ) := ∫ x, |u x - v x| ∂μ

variable {μ : Measure X} {u v w f g : X → ℝ}

theorem nonnegative (μ : Measure X) (u v : X → ℝ) : 0 ≤ gap μ u v :=
  integral_nonneg fun _ => le_max_right _ _

theorem ordered (hu : Integrable u μ) (hv : Integrable v μ) :
    gap μ u v = 0 ↔ u ≤ᵐ[μ] v := by
  rw [gap,plus,integral_eq_zero_iff_of_nonneg_ae (f := fun x => max ((u-v) x) 0)
    (Eventually.of_forall fun x => le_max_right _ _) (integrable_plus (hu.sub hv))]
  constructor
  · intro h
    filter_upwards [h] with x hx
    change max (u x - v x) 0 = 0 at hx
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq hx)
  · intro h
    filter_upwards [h] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)

theorem symmetric (μ : Measure X) (u v : X → ℝ) : distance μ u v = distance μ v u := by
  unfold distance
  simp only [abs_sub_comm (u _) (v _)]

theorem sum (hu : Integrable u μ) (hv : Integrable v μ) :
    distance μ u v = gap μ u v + gap μ v u := by
  rw [gap,gap,plus,plus,← integral_add (integrable_plus (hu.sub hv))
    (integrable_plus (hv.sub hu))]
  apply integral_congr_ae
  filter_upwards with x
  change |u x-v x| = max (u x-v x) 0 + max (v x-u x) 0
  rcases le_total (u x) (v x) with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h),zero_add,
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero,
      abs_of_nonneg (sub_nonneg.mpr h)]

theorem le_distance (hu : Integrable u μ) (hv : Integrable v μ) :
    gap μ u v ≤ distance μ u v := by
  rw [sum hu hv]
  exact le_add_of_nonneg_right (nonnegative _ _ _)

theorem triangle (hu : Integrable u μ) (hv : Integrable v μ) (hw : Integrable w μ) :
    gap μ u w ≤ gap μ u v + gap μ v w := by
  rw [gap,gap,gap,plus,plus,plus,← integral_add (integrable_plus (hu.sub hv))
    (integrable_plus (hv.sub hw))]
  refine integral_mono (integrable_plus (hu.sub hw))
    ((integrable_plus (hu.sub hv)).add (integrable_plus (hv.sub hw))) ?_
  intro x
  change max (u x-w x) 0 ≤ max (u x-v x) 0 + max (v x-w x) 0
  refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  simpa only [sub_add_sub_cancel] using
    add_le_add (le_max_left (u x-v x) 0) (le_max_left (v x-w x) 0)

theorem perturb (hu : Integrable u μ) (hv : Integrable v μ)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    gap μ u v ≤ gap μ f g + (distance μ u f + distance μ v g) := by
  rw [symmetric μ v g]
  linarith only [triangle hu hf hv, triangle hf hg hv, le_distance hu hf, le_distance hg hv]

structure Approximates (μ : Measure X) (U : ℕ → X → ℝ) (u : X → ℝ) : Prop where
  sequence : ∀ n, Integrable (U n) μ
  finite : Integrable u μ
  tends : Tendsto (fun n => distance μ (U n) u) atTop (𝓝 0)

variable {U V F G : ℕ → X → ℝ}

theorem limit (h : Approximates μ U u) (k : Approximates μ V v) :
    Tendsto (fun n => gap μ (U n) (V n)) atTop (𝓝 (gap μ u v)) := by
  have t := h.tends.add k.tends
  rw [zero_add] at t
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n => gap μ u v - (distance μ (U n) u + distance μ (V n) v))
      atTop (𝓝 (gap μ u v)) by simpa only [sub_zero] using t.const_sub (gap μ u v))
    (show Tendsto (fun n => gap μ u v + (distance μ (U n) u + distance μ (V n) v))
      atTop (𝓝 (gap μ u v)) by simpa only [add_zero] using t.const_add (gap μ u v))
  · intro n
    rw [sub_le_iff_le_add,symmetric μ (U n),symmetric μ (V n)]
    exact perturb h.finite k.finite (h.sequence n) (k.sequence n)
  · exact fun n => perturb (h.sequence n) (k.sequence n) h.finite k.finite

theorem pass (h : Approximates μ U u) (k : Approximates μ V v)
    (a : Approximates μ F f) (b : Approximates μ G g)
    (contract : ∀ n, gap μ (U n) (V n) ≤ gap μ (F n) (G n)) :
    gap μ u v ≤ gap μ f g :=
  le_of_tendsto_of_tendsto (limit h k) (limit a b) (Eventually.of_forall contract)

theorem compare (hu : Integrable u μ) (hv : Integrable v μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hc : gap μ u v ≤ gap μ f g) (ho : f ≤ᵐ[μ] g) : u ≤ᵐ[μ] v :=
  (ordered hu hv).mp (le_antisymm (hc.trans_eq ((ordered hf hg).mpr ho)) (nonnegative _ _ _))

theorem unique (hu : Integrable u μ) (hv : Integrable v μ) (hf : Integrable f μ)
    (h : gap μ u v ≤ gap μ f f) (k : gap μ v u ≤ gap μ f f) : u =ᵐ[μ] v :=
  (compare hu hv hf hf h (Eventually.of_forall fun _ => le_rfl)).antisymm
    (compare hv hu hf hf k (Eventually.of_forall fun _ => le_rfl))

theorem constant (h : Integrable u μ) : Approximates μ (fun _ => u) u where
  sequence _ := h
  finite := h
  tends := by simp [distance]

end NonLocalLib.Kernel.OrderGap
