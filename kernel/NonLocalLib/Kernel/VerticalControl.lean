module
public import NonLocalLib.Kernel.SeparationWindow
public import NonLocalLib.Kernel.LocalScreenEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform horizontal estimate for a countable family of vertical probes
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

def tracks (V : E → ℝ → ℝ) (x : E) (a b s K : ℝ) : Prop :=
  Integrable (V x) volume ∧ ∀ c r : ℚ, (0:ℝ) < r → closedBall (c:ℝ) r ⊆ Ioo a b →
    let G := fun y => reading (V y) c r
    Integrable G volume ∧ screenPoint G x ∧ screening G x s K

def atHeight (V : E → ℝ → ℝ) (x : E) (t : ℝ) : Prop :=
  ∃ a b s K : ℝ, a < t ∧ t < b ∧ 0 < s ∧ 0 ≤ K ∧ tracks V x a b s K

theorem tracks.restrict (h : tracks V x a b s K)
    {a' b' s' K' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) (hs : s' ≤ s) (hk : K ≤ K') :
    tracks V x a' b' s' K' := by
  refine ⟨h.1,fun c r hr hI => ?_⟩
  obtain ⟨hi,hp,hscr⟩ := h.2 c r hr (hI.trans (Ioo_subset_Ioo ha hb))
  refine ⟨hi,hp,fun t ht ht' g hg htg M hM hb p => ?_⟩
  exact (hscr t ht (ht'.trans hs) g hg htg M hM hb p).trans (by gcongr)

theorem tracks.neg (h : tracks V x a b s K) :
    tracks (fun y t => -V y t) x a b s K := by
  refine ⟨h.1.neg,fun c r hr hI => ?_⟩
  obtain ⟨hi,hp,hscr⟩ := h.2 c r hr hI
  simp only [reading_neg]
  refine ⟨hi.neg,?_,?_⟩
  · unfold screenPoint at hp ⊢
    apply Tendsto.congr' _ hp.neg
    filter_upwards with q
    simp only [screen_value,neg_mul,integral_neg]
  intro v hv hv' f hf ht M hM hm p
  simp only [neg_mul,integral_neg,abs_neg]
  exact hscr v hv hv' f hf ht M hM hm p

theorem atHeight.neg (h : atHeight V x t) : atHeight (fun y s => -V y s) x t := by
  obtain ⟨a,b,s,K,ha,hb,hs,hk,ht⟩ := h
  exact ⟨a,b,s,K,ha,hb,hs,hk,ht.neg⟩

#print axioms tracks.restrict
#print axioms tracks.neg
#print axioms atHeight.neg

end NonLocalLib.Kernel.Slicing
