module

public import NonLocalLib.Application.C9DirichletSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak skew identity against all compact tests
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

open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {Ω : Set (Space n)}


theorem Gradient.test [NeZero n] (hs : 0 < s) (hl : s < 1)
    {U : Field n} {V : VectorField n} (hg : Gradient s U V)
    (hd : ContDiff ℝ ∞ v) (hk : HasCompactSupport v) (j : Fin n) :
    (∫ x, V x j * v x) = -(∫ x, U x * partialRiesz s v j x) := by
  have hf : MemLp v 2 volume := hd.continuous.memLp_of_hasCompactSupport hk
  have ha := (partial_integrable hs hl hd hk j).2
  have he := skew_spectrum (hg j) (test_wave hs hl hd hk j (hf.toLp v)
    (ha.toLp _) hf.coeFn_toLp ha.coeFn_toLp)
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    filter_upwards [get_ae j V,hf.coeFn_toLp] with x hx hy
    rw [hx,hy]
  congr 1
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]

/-- Integrability of the unnormalized Riesz potential of order 1-s.
The positive normalization in (6) is a scalar multiple. -/
def Admits (s : ℝ) (f : X → ℝ) :=
  ∀ᵐ y ∂volume, Integrable (fun x => C10.Inversion.riesz s (y-x) • f x)

/-- Distributional gradient in the precise sense of (6). -/
def Physical (s : ℝ) (U : Field n) (V : VectorField n) :=
  ∀ (v : X → ℝ), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∀ j, Integrable (fun x => potential s U x * fderiv ℝ v x (C9.axis j)) ∧
      Integrable (fun x => V x j * v x) ∧
      fractionalAction s U (C9.axis j) v = ∫ x, V x j * v x

theorem Physical.unique {U : Field n} {V W : VectorField n}
    (hv : Physical s U V) (hw : Physical s U W) : V = W := by
  apply get_ext
  intro j
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g h k
  refine Eq.trans ?_ (((hv g h k j).2.2.symm.trans (hw g h k j).2.2).trans ?_)
  · apply integral_congr_ae
    filter_upwards [get_ae j V] with x hx
    rw [smul_eq_mul,hx,mul_comm]
  apply integral_congr_ae
  filter_upwards [get_ae j W] with x hx
  rw [smul_eq_mul,hx,mul_comm]

end NonLocalLib.Application.C9.Dirichlet
