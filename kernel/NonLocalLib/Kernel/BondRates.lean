module
public import NonLocalLib.Kernel.BondShift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Actual increments, energy and stress on position–bond space
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BondPassage
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit
variable {f p J : ℝ → ℝ} {a b s t r C B K M ε η : ℝ} {m : ℕ}
variable {d : ℕ} {U D : Set (Body d)} {q x ξ : Body d} {δ : ℕ → ℝ}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  {w u : Body d → V} {z : ℕ → Body d → V}
variable {μ : Measure (Body d)} (P : Projection (Body d) V)

def chord (ε : ℝ) (w : Body d → V) (z : Pair d) :=
  (P.read (z.1,w (z.2+ε • z.1)) - P.read (z.1,w z.2))/(ε * radius z.1)

def costAt (f : ℝ → ℝ) (ε : ℝ) (w : Body d → V) (z : Pair d) :=
  loadCost f (ε * radius z.1) (chord P ε w z)

def forceAt (p : ℝ → ℝ) (ε : ℝ) (w : Body d → V) (z : Pair d) :=
  stress p (ε * radius z.1) (chord P ε w z)

theorem chord_meas (hw : Measurable w) (ε : ℝ) : Measurable (chord P ε w) :=
  ((P.meas.comp (measurable_fst.prodMk (hw.comp (step ε).measurable.snd))).sub
    (P.meas.comp (measurable_fst.prodMk (hw.comp measurable_snd)))).div
      (measurable_const.mul (radius_meas.comp measurable_fst))

theorem cost_meas (H : Potential f a b) (hw : Measurable w) (ε : ℝ) :
    Measurable (costAt P f ε w) := by
  have hs : Measurable (fun z : Pair d => ε * radius z.1) :=
    measurable_const.mul (radius_meas.comp measurable_fst)
  exact (H.measurable.comp (hs.mul ((chord_meas P hw ε).pow_const 2))).div hs

theorem force_meas (H : Law f p a b) (hw : Measurable w) (ε : ℝ) :
    Measurable (forceAt P p ε w) := by
  have hs : Measurable (fun z : Pair d => ε * radius z.1) :=
    measurable_const.mul (radius_meas.comp measurable_fst)
  have h := chord_meas P hw ε
  exact (measurable_const.mul h).mul (H.measurableSlope.comp (hs.mul (h.pow_const 2)))

theorem force_bound (H : Law f p a b) (he : 0 < ε) (w : Body d → V) (z : Pair d) :
    forceAt P p ε w z ^ 2 ≤ 4*a*costAt P f ε w z :=
  H.stress_sq (mul_pos he (radius_pos _)) _

theorem chain_chord (m : ℕ) (ε : ℝ) (w : Body d → V) (z : Pair d) :
    chainAverage m ε (chord P ε w) z = chord P (m*ε) w z := by
  let X := fun i : ℕ => P.read (z.1,w (z.2 + (i*ε) • z.1))
  have hi : ∀ i < m, chord P ε w (step (i*ε) z) =
      (X (i+1) - X i)/(ε * radius z.1) := by
    intro i _
    simp [chord,X,step,add_mul,add_smul,add_assoc]
  have h := BondChain.clean X _ hi
  simpa only [chainAverage,blend,X,Nat.cast_zero,zero_mul,zero_smul,add_zero,
    chord,mul_assoc] using h

#print axioms chord_meas
#print axioms cost_meas
#print axioms force_meas
#print axioms force_bound
#print axioms chain_chord

end NonLocalLib.Kernel.BondPassage
