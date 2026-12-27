module

public import NonLocalLib.Application.C9ScaleVector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definition 1.5 in the exact product norm, with the original compact test class

The test gradient is the physical derivative, with its distributional action given by partial_test.
The ambient space is complete, so closing the test graph realizes the prescribed completion.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]


def Test (s : ℝ) (z : Graph n r) : Prop :=
  ∃ f : X → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    (z.fst : X → ℝ) =ᵐ[volume] f ∧ (z.snd : X → X) =ᵐ[volume] C10.grad s f

def XS (s : ℝ) (z : Graph n r) : Prop := z ∈ closure {w | Test s w}

theorem partial_eq (s : ℝ) (f : X → ℝ) (i : Fin n) (x : X) :
    partialRiesz s f i x = C10.grad s f x i := by
  rw [partialRiesz,C9.axis,EuclideanSpace.basisFun_inner]

theorem read_grad {V : LpV n r} :
    (V : X → X) =ᵐ[volume] C10.grad s f ↔
    ∀ i, (readV i V : X → ℝ) =ᵐ[volume] partialRiesz s f i := by
  constructor
  · intro h i
    filter_upwards [h,read_ae i V] with x hx he
    rw [he,hx,partial_eq]
  intro h
  filter_upwards [ae_all_iff.mpr h,ae_all_iff.mpr (fun i => read_ae i V)] with x hx he
  exact PiLp.ext fun i => by rw [← he, hx, partial_eq]

variable [NeZero n]

def chart (n : ℕ) [NeZero n] (hs : 0 < s) (hl : s < 1)
    (hr : 1 < r) (w : LpR n r) : Graph n r :=
  assemble (graphMap n hs hl hr w)

theorem chart_continuous (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    Continuous (chart n hs hl hr) := assemble_cont.comp (chart_cont hs hl hr)

theorem chart_closed (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    IsClosed (Set.range (chart n hs hl hr)) := by
  have e : Set.range (chart n hs hl hr) = unpack ⁻¹' Set.range (graphMap n hs hl hr) := by
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨v,(unpack_assemble _).symm⟩
    rintro ⟨v,hv⟩
    exact ⟨v,unpack_inj ((unpack_assemble _).trans hv)⟩
  rw [e]
  exact (closed hs hl hr).preimage unpack_cont

theorem chart_test (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (φ : 𝓢(X,ℝ))
    (hc : HasCompactSupport (φ : X → ℝ)) :
    let z := chart n hs hl hr ((realS n (-s) φ).toLp (ENNReal.ofReal r))
    (z.fst : X → ℝ) =ᵐ[volume] φ ∧ (z.snd : X → X) =ᵐ[volume] C10.grad s φ := by
  intro z
  constructor
  · change (smoothOp n r hs ((realS n (-s) φ).toLp (ENNReal.ofReal r)) : X → ℝ) =ᵐ[volume] φ
    rw [smoothS hs hr.le,undo']
    exact φ.coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ ENNReal.ofReal r)).ne' volume
  apply read_grad.mpr
  intro i
  change ((unpack z).2 i : X → ℝ) =ᵐ[volume] _
  unfold z chart
  rw [unpack_assemble]
  exact Dp_test hs hl hr φ hc i

theorem test_exists (hs : 0 < s) (hl : s < 1) (hr : 1 < r)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ z : Graph n r, (z.fst : X → ℝ) =ᵐ[volume] f ∧
      (z.snd : X → X) =ᵐ[volume] C10.grad s f :=
  ⟨_,chart_test hs hl hr (hc.toSchwartzMap hd) hc⟩

end NonLocalLib.Application.C9.Scale
