module

public import NonLocalLib.Kernel.SliceSquare
public import NonLocalLib.Kernel.SlicePartialLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Simultaneous compactness and integral lower bound on a measurable family of lines -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {O : ι → Set ℝ} {s : ι → ℕ → ℝ} {z : ι → ℕ → ℝ → ℝ} {w : ι → ℝ → ℝ}

def sliceError (O : ι → Set ℝ) (z : ι → ℕ → ℝ → ℝ) (w : ι → ℝ → ℝ) (n : ℕ) (i : ι) :=
  quadratic (volume.restrict (O i)) (z i n - w i)

def sliceEnergy (O : ι → Set ℝ) (f : ℝ → ℝ) (s : ι → ℕ → ℝ)
    (z : ι → ℕ → ℝ → ℝ) (n : ℕ) (i : ι) :=
  ENNReal.ofReal (action (O i) f (s i n) (z i n))

/-- The bound holds even for the upper integral. We exhibit a measurable
majorant instead of postulating measurability of the limit jump functional. -/
def UpperBound (μ : Measure ι) (F : ι → ℝ≥0∞) (c : ℝ≥0∞) :=
  ∃ G : ι → ℝ≥0∞, Measurable G ∧ (∀ᵐ i ∂μ, F i ≤ G i) ∧ (∫⁻ i, G i ∂μ) ≤ c

theorem UpperBound.le {F : ι → ℝ≥0∞} {c : ℝ≥0∞} (h : UpperBound μ F c) :
    (∫⁻ i, F i ∂μ) ≤ c := by
  obtain ⟨_,_,ha,hl⟩ := h
  exact (lintegral_mono_ae ha).trans hl

theorem family_lower (H : Potential f a b) (hO : ∀ i, IsOpen (O i))
    (hfin : ∀ i, IsFiniteMeasure (volume.restrict (O i)))
    (hs : ∀ i n, 0 < s i n) (ht : ∀ i, Tendsto (s i) atTop (𝓝 0))
    (hz : ∀ i n, Measurable (z i n))
    (hu : ∀ᵐ i ∂μ, MemLp (w i) 2 (volume.restrict (O i)))
    (hM : 0 ≤ M)
    (hw : ∀ᵐ i ∂μ, ∀ n, eLpNorm (z i n) ∞ (volume.restrict (O i)) ≤ ENNReal.ofReal M)
    (hF : ∀ n, Measurable (sliceError O z w n))
    (hE : ∀ n, Measurable (sliceEnergy O f s z n))
    (hv : Tendsto (fun n => ∫⁻ i, sliceError O z w n i ∂μ) atTop (𝓝 0))
    (hL : liminf (fun n => ∫⁻ i, sliceEnergy O f s z n i ∂μ) atTop < ∞) :
    (∀ᵐ i ∂μ, FiniteSBV (O i) (w i) ∧ MemLp (w i) ∞ (volume.restrict (O i))) ∧
    UpperBound μ (fun i => griffith (O i) a b (w i))
      (liminf (fun n => ∫⁻ i, sliceEnergy O f s z n i ∂μ) atTop) := by
  obtain ⟨p,hp,h₁,h₂⟩ := sliced_diagonal hF hE hv
  have h₃ := ae_lt_top (Measurable.liminf (fun n => hE (p n))) (h₂.trans_lt hL).ne
  suffices ∀ᵐ i ∂μ, FiniteSBV (O i) (w i) ∧ MemLp (w i) ∞ (volume.restrict (O i)) ∧
      griffith (O i) a b (w i) ≤ liminf (fun n => sliceEnergy O f s z (p n) i) atTop from
    ⟨this.mono fun _ h => ⟨h.1,h.2.1⟩,
      ⟨_,Measurable.liminf (fun n => hE (p n)),this.mono (fun _ h => h.2.2),h₂⟩⟩
  filter_upwards [hu,hw,h₁,h₃] with i hi hb he hl
  have := hfin i
  exact partial_lower (s := s i ∘ p) (z := z i ∘ p) H (hO i)
    (fun _ => hs _ _) ((ht i).comp hp) (fun _ => hz _ _) hi
    (quadratic_lim (w := fun n => z i (p n)-w i) (fun n =>
      (hz i (p n)).aestronglyMeasurable.sub hi.aestronglyMeasurable) he)
    hM (fun _ => hb _) hl

#print axioms UpperBound.le
#print axioms family_lower
end NonLocalLib.Kernel.SliceLimit
