module

public import NonLocalLib.Application.S08Boundary
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# S08 · Derivation of the interior-only Neumann row

Equations (2.2)–(2.4), pp. S814–S815. Use signed distance −b
at x and n−b at y in the outward normal frame. The two normal
extensions in (2.2) use the same reconstructed second derivative.
We prove the operator identity for arbitrary flux and the independence
of the corrected row from the values outside the region of evaluation.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S08.Collar
open MeasureTheory Set

/-- The local extension of the normal flux at signed distance s. -/
def extendFlux (f g A s : ℝ) := g - s*f - s*A

def exterior (b f g A : ℝ) (y : Plane) :=
  y.2 * (extendFlux f g A (-b) + extendFlux f g A (y.2-b)) + y.1^2*A

lemma reconstruct (b f g κ L : ℝ) (y : Plane) :
    exterior b f g (L-κ*g) y = predicted b f g κ L y := by
  unfold exterior extendFlux predicted moment dn
  ring

variable {X : Type*} [MeasurableSpace X] {D : Set X}
    {ν : Measure X} {η : Measure ℝ} {μ : Measure Plane}
    {x : X} {c : ℝ → X} {b : ℝ}

def bulk (ν : Measure X) (D : Set X) (x : X) (u : X → ℝ) :=
  -2 * ∫ y in D, u y - u x ∂ν

def line (η : Measure ℝ) (x : X) (c : ℝ → X) (u : X → ℝ) :=
  2 * ∫ t, u (c t) - u x ∂η

def corrected (ν : Measure X) (D : Set X) (x : X) (c : ℝ → X)
    (η : Measure ℝ) (μ : Measure Plane) (b : ℝ) (u : X → ℝ) :=
  bulk ν D x u - (∫ p, moment b p ∂μ) * line η x c u

lemma inside_only (hD : MeasurableSet D) (hx : x ∈ D) (hc : ∀ᵐ t ∂η, c t ∈ D)
    {u v : X → ℝ} (h : EqOn u v D) :
    corrected ν D x c η μ b u = corrected ν D x c η μ b v := by
  have p : bulk ν D x u = bulk ν D x v := by
    unfold bulk
    congr 1
    apply setIntegral_congr_fun hD
    intro y hy
    exact congrArg₂ (· - ·) (h hy) (h hx)
  have q : line η x c u = line η x c v := by
    unfold line
    congr 1
    apply integral_congr_ae
    filter_upwards [hc] with t ht
    rw [h hx,h ht]
  rw [corrected,corrected,p,q]

-- claim: S08-result-1@1
/-- The substitution in (2.2) produces (2.4) for arbitrary boundary flux.
The corrected operator and integrability of its sampling rows are
unchanged under any exterior modification. This identity does not
estimate the error in the normal extensions used in (2.2). -/
theorem neumann (hD : MeasurableSet D) (hx : x ∈ D) (hc : ∀ᵐ t ∂η, c t ∈ D)
    (hn : Integrable (fun y => y.2) μ)
    (hd : Integrable (dn b) μ) (hm : Integrable (moment b) μ)
    (f g κ : ℝ) (u : X → ℝ)
    (hb : IntegrableOn (fun y => u y - u x) D ν)
    (hl : Integrable (fun t => u (c t) - u x) η) :
    let A := line η x c u - κ*g
    Integrable (exterior b f g A) μ ∧
    (bulk ν D x u - (∫ y, exterior b f g A y ∂μ) = f ↔
      corrected ν D x c η μ b u = load μ b f g κ) ∧
    (∀ v : X → ℝ, EqOn u v D →
      IntegrableOn (fun y => v y - v x) D ν ∧
      Integrable (fun t => v (c t) - v x) η ∧
      corrected ν D x c η μ b u = corrected ν D x c η μ b v) := by
  let L := line η x c u
  have e : exterior b f g (L-κ*g) = predicted b f g κ L := funext (reconstruct b f g κ L)
  dsimp only
  rw [e]
  refine ⟨((hn.const_mul (2*g)).sub (hd.const_mul f)).add (hm.const_mul _),?_,?_⟩
  · rw [integrate_prediction hn hd hm]
    unfold corrected L
    constructor <;> intro h <;> linarith only [h]
  · intro v h
    refine ⟨hb.congr_fun ?_ hD,hl.congr ?_,inside_only hD hx hc h⟩
    · intro y hy
      exact congrArg₂ (· - ·) (h hy) (h hx)
    · filter_upwards [hc] with t ht
      rw [h hx,h ht]

#print axioms neumann
end NonLocalLib.Application.S08.Collar
