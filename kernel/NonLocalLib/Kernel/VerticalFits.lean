module
public import NonLocalLib.Kernel.VerticalControl
public import NonLocalLib.Kernel.ScaleGap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Countable vertical tests controlled by local affine approximation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {s t K M : ℝ} {f g : E → ℝ} {y z : E}

open TopologicalSpace
variable {V : E → ℝ → ℝ} {a b c l u : ℝ}

def fits (V : E → ℝ → ℝ) (x : E) (a b s K : ℝ) : Prop :=
  Integrable (V x) volume ∧ ∀ c r : ℚ, (0:ℝ) < r → closedBall (c:ℝ) r ⊆ Ioo a b →
    let G := fun y => reading (V y) c r
    Integrable G volume ∧ screenPoint G x ∧ scaleFit G x s r K

def atLevel (V : E → ℝ → ℝ) (x : E) (t : ℝ) : Prop :=
  ∃ a b s K : ℝ, a < t ∧ t < b ∧ 0 < s ∧ 0 ≤ K ∧ fits V x a b s K

theorem fits.restrict (h : fits V x a b s K)
    {a' b' s' K' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hs : s' ≤ s) (hk : K ≤ K') :
    fits V x a' b' s' K' := by
  refine ⟨h.1,fun c r hr hI => ?_⟩
  obtain ⟨hi,hp,hscr⟩ := h.2 c r hr (hI.trans (Ioo_subset_Ioo ha hb))
  refine ⟨hi,hp,fun t ht ht' htr => ?_⟩
  obtain ⟨⟨A,hA⟩,hb⟩ := hscr t ht (ht'.trans hs) htr
  exact ⟨⟨A,fun y hy => (hA y hy).trans (mul_le_mul_of_nonneg_right hk dist_nonneg)⟩,
    fun y hy => (hb y hy).trans (mul_le_mul_of_nonneg_right hk hr.le)⟩

theorem fits.neg (h : fits V x a b s K) :
    fits (fun y t => -V y t) x a b s K := by
  refine ⟨h.1.neg,fun c r hr hI => ?_⟩
  obtain ⟨hi,hp,hscr⟩ := h.2 c r hr hI
  simp only [reading_neg]
  refine ⟨hi.neg,?_,?_⟩
  · unfold screenPoint at hp ⊢
    apply Tendsto.congr' _ hp.neg
    filter_upwards with q
    simp only [screen_value,neg_mul,integral_neg]
  intro v hv hv' hvr
  obtain ⟨⟨A,hA⟩,hb⟩ := hscr v hv hv' hvr
  refine ⟨⟨-A,?_⟩,?_⟩
  · intro y hy
    have h := hA y hy
    simp only [screen_value,neg_mul,integral_neg] at h ⊢
    rw [show (-A) (y-x) = -A (y-x) by rfl]
    rw [abs_le] at h ⊢
    constructor <;> linarith
  intro y hy
  simpa only [screen_value,neg_mul,integral_neg,abs_neg] using
    (show |-(smoothScreen (fun z => reading (V z) c r) hv y)| ≤ K*r by
      rw [abs_neg]; exact hb y hy)

theorem atLevel.neg (h : atLevel V x t) : atLevel (fun y s => -V y s) x t := by
  obtain ⟨a,b,s,K,ha,hb,hs,hk,ht⟩ := h
  exact ⟨a,b,s,K,ha,hb,hs,hk,ht.neg⟩

#print axioms fits.restrict
#print axioms fits.neg
#print axioms atLevel.neg

end NonLocalLib.Kernel.Slicing
