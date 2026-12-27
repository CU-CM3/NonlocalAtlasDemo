module

public import NonLocalLib.Application.C9ScaleTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Both inclusions using a Schwartz inverse and density in the Schwartz topology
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

variable [NeZero n]


theorem chart_XS (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (w : LpR n r) :
    XS s (chart n hs hl hr w) := by
  let L := SchwartzMap.toLpCLM ℝ ℝ (ENNReal.ofReal r) (volume : Measure X)
  have hd : DenseRange L := SchwartzMap.denseRange_toLpCLM ENNReal.ofReal_ne_top
  have hc : IsClosed {w : LpR n r | XS s (chart n hs hl hr w)} :=
    isClosed_closure.preimage (chart_continuous hs hl hr)
  refine hd.induction_on (p:=fun v => XS s (chart n hs hl hr v)) w hc ?_
  intro φ
  have h := (SchwartzMap.dense_hasCompactSupport (E:=X) (F:=ℝ)).denseRange_subtypeVal
  suffices he : ∀ ψ, XS s (chart n hs hl hr (L (realS n (-s) ψ))) by
    simpa only [undo] using he (realS n s φ)
  intro ψ
  refine h.induction_on (p:=fun v => XS s (chart n hs hl hr (L (realS n (-s) v)))) ψ
    (hc.preimage (L.continuous.comp (realS n (-s)).continuous)) ?_
  intro v
  exact subset_closure (show Test s _ from
    ⟨v.val,v.val.smooth ⊤,v.property,chart_test hs hl hr v.val v.property⟩)

theorem closure_eq (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    closure {z : Graph n r | Test s z} = Set.range (chart n hs hl hr) := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (chart_closed hs hl hr)
    rintro z ⟨f,hd,hc,hu,hv⟩
    let φ := hc.toSchwartzMap hd
    let w := (realS n (-s) φ).toLp (ENNReal.ofReal r) volume
    have he := chart_test hs hl hr φ hc
    refine ⟨w,?_⟩
    apply WithLp.ofLp_injective
    exact Prod.ext (Lp.ext (he.1.trans hu.symm)) (Lp.ext (he.2.trans hv.symm))
  rintro _ ⟨v,rfl⟩
  exact chart_XS hs hl hr v

omit [NeZero n] in
theorem bessel_iff (hs : 0 < s) (U : LpR n r) :
    BesselRange s U (ENNReal.ofReal r) ↔ U ∈ Set.range (smoothOp n r hs) := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨hf.toLp f,Lp.ext ?_⟩
    have h := Gop_ae hs (p:=ENNReal.ofReal r) ENNReal.ofReal_ne_top (hf.toLp f)
    rw [convolve_congr s hf.coeFn_toLp] at h
    exact h.trans he.symm
  rintro ⟨w,rfl⟩
  exact ⟨w,Lp.memLp w,Gop_ae hs ENNReal.ofReal_ne_top w⟩

#print axioms closure_eq

end NonLocalLib.Application.C9.Scale
