module

public import NonLocalLib.Application.C9DirichletBessel
public import NonLocalLib.Application.C9DirichletVector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bessel fields and their distributional fractional gradient in Fourier coordinates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


def J (n : ℕ) (s : ℝ) : Field n →L[ℝ] Field n := act (bessel s)

def D (n : ℕ) (s : ℝ) : Field n →L[ℝ] VectorField n :=
  bundle (fun j => act (entry s j))

/-- The Bessel potential space defined by the Fourier transform of g_s
in section 2, in the Plancherel case. -/
def Bessel (s : ℝ) (u : Field n) : Prop :=
  ∃ w : Field n, ∀ᵐ ξ ∂volume, trans n u ξ = bessel s ξ * trans n w ξ

/-- The symbol of D^s with Fourier phase exp(-2πi x·ξ). -/
def Gradient (s : ℝ) (u : Field n) (V : VectorField n) : Prop :=
  ∀ j, ∀ᵐ ξ ∂volume, trans n (get j V) ξ = derivSymbol s ξ j * trans n u ξ

theorem image (hs : 0 ≤ s) (u : Field n) :
    Bessel s u ↔ ∃ w, J n s w = u := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨w,trans_inj (Lp.ext ?_)⟩
    filter_upwards [(bessel_symbol hs).apply w,h] with ξ h1 h2
    exact h1.trans h2.symm
  rintro ⟨w,rfl⟩
  exact ⟨w,(bessel_symbol hs).apply w⟩

theorem J_injective (hs : 0 ≤ s) : Function.Injective (J n s) := by
  intro u v h
  apply trans_inj
  apply Lp.ext
  have h' : act (bessel s) u = act (bessel s) v := h
  filter_upwards [(bessel_symbol hs).apply u,(bessel_symbol hs).apply v] with ξ hu hv
  rw [h',hv] at hu
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mask_pos s ξ).ne') hu.symm

theorem gradient (hs : 0 ≤ s) (w : Field n) : Gradient s (J n s w) (D n s w) := by
  intro j
  rw [D,bundle_get,J]
  filter_upwards [(entry_symbol hs j).apply w,(bessel_symbol hs).apply w] with ξ hx hy
  rw [hx,hy,entry,mul_assoc]

theorem get_ext {U V : VectorField n} (h : ∀ j, get j U = get j V) : U = V := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun j => get_ae j U),
    ae_all_iff.mpr (fun j => get_ae j V)] with x hu hv
  exact PiLp.ext fun j => by rw [← hu,← hv,h j]

theorem Gradient.unique {u : Field n} {V W : VectorField n}
    (hv : Gradient s u V) (hw : Gradient s u W) : V = W := by
  apply get_ext
  intro j
  apply trans_inj
  apply Lp.ext
  filter_upwards [hv j,hw j] with ξ ha hb
  exact ha.trans hb.symm

#print axioms gradient

end NonLocalLib.Application.C9.Dirichlet
