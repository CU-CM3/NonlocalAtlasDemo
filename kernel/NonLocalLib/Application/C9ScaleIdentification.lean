module

public import NonLocalLib.Application.C9ScaleUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel potentials and the completed fractional gradient space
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


/-- Definition 1.5, on measurable representatives modulo a.e. equality.
The graph norm identity is graph_norm. The second coordinate is unique by XS.unique. -/
def XClass (s : ℝ) (u : X → ℝ) (r : ℝ) [Fact (1 ≤ ENNReal.ofReal r)] : Prop :=
  ∃ z : Graph n r, XS s z ∧ (z.fst : X → ℝ) =ᵐ[volume] u

theorem chart_bessel (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (w : LpR n r) :
    BesselRange s (chart n hs hl hr w).fst (ENNReal.ofReal r) :=
  (bessel_iff hs _).mpr ⟨w,rfl⟩

theorem bessel_graph (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (u : X → ℝ) :
    BesselRange s u (ENNReal.ofReal r) ↔
    ∃! z : Graph n r, XS s z ∧ (z.fst : X → ℝ) =ᵐ[volume] u := by
  constructor
  · rintro ⟨f,hf,h⟩
    let w := hf.toLp f
    have e := Gop_ae hs (p:=ENNReal.ofReal r) ENNReal.ofReal_ne_top w
    rw [convolve_congr s hf.coeFn_toLp] at e
    have hu : ((chart n hs hl hr w).fst : X → ℝ) =ᵐ[volume] u := e.trans h.symm
    refine ⟨chart n hs hl hr w,⟨chart_XS hs hl hr w,hu⟩,?_⟩
    rintro z ⟨hz,hz'⟩
    have ee := Lp.ext (hz'.trans hu.symm)
    have d := hz.unique hs hl hr (chart_XS hs hl hr w) ee
    apply WithLp.ofLp_injective
    exact Prod.ext ee d
  rintro ⟨z,⟨hz,hz'⟩,_⟩
  obtain ⟨w,rfl⟩ := (closure_eq hs hl hr).le hz
  obtain ⟨g,hg,h⟩ := chart_bessel hs hl hr w
  exact ⟨g,hg,hz'.symm.trans h⟩

-- claim: C9-t1-7@1
/-- Theorem 1.7. For all 1 < r < ∞ and 0 < s < 1, the completion in
Definition 1.5 and the Bessel convolution range of Definition 2.1 are the
same space. Each function determines a unique element of the completion. -/
theorem identification (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    {u : X → ℝ | XClass s u r} =
      {u : X → ℝ | BesselRange s u (ENNReal.ofReal r)} ∧
    ∀ z w : Graph n r, XS s z → XS s w → z.fst = w.fst → z.snd = w.snd := by
  refine ⟨?_,fun _ _ => XS.unique hs hl hr⟩
  ext u
  change XClass s u r ↔ BesselRange s u (ENNReal.ofReal r)
  rw [bessel_graph hs hl hr]
  constructor
  · rintro ⟨z,hz,hu⟩
    refine ⟨z,⟨hz,hu⟩,?_⟩
    rintro w ⟨hw,hv⟩
    have h := Lp.ext (hv.trans hu.symm)
    apply WithLp.ofLp_injective
    exact Prod.ext h (hw.unique hs hl hr hz h)
  exact fun h => h.exists

#print axioms identification

end NonLocalLib.Application.C9.Scale
