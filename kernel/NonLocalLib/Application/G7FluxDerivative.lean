module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxField
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# G7 · Directional derivatives of the weighted integrand
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G7.Flux

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.PowerFlux
open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7ConsistencyEvent NonLocalLib.Application.G7Radial

variable {d : ℕ} {Φ : ℝ → ℝ} {B p : ℝ} {f u : Vec d → ℝ}

def derivField (p : ℝ) (f u : Vec d → ℝ) (i : Fin d) (x z : Vec d) :=
  2 * f x * D f x (e i) * (psi p (D u x z) * z i) +
    f x^2 * (dp p (D u x z) * (H u x (e i) z) * z i)

theorem field_diff (hp : 3 ≤ p) (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 3 u)
    (i : Fin d) (z : Vec d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => field p f u i (s • e i) z)
      (derivField p f u i (t • e i) z) t := by
  let x := t • e i
  have hpath : HasDerivAt (fun s : ℝ => s • e i) (e i) t := by
    simpa using (hasDerivAt_id' t).smul_const (e i)
  have hf' : HasDerivAt (fun s : ℝ => f (s • e i)) (D f x (e i)) t :=
    (hf.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt t hpath
  have hD : ContDiff ℝ 2 (D u) := hu.fderiv_right (by norm_num)
  have hu' : HasDerivAt (fun s : ℝ => D u (s • e i)) (H u x (e i)) t :=
    (hD.differentiable (by norm_num) x).hasFDerivAt.comp_hasDerivAt t hpath
  have hv : HasDerivAt (fun s : ℝ => D u (s • e i) z) (H u x (e i) z) t :=
    (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasDerivAt t hu'
  have he := (hf'.pow 2).mul (((derivative hp _).comp t hv).mul_const (z i))
  simpa [field,derivField,Function.comp_def,x,Pi.mul_def,Pi.pow_def] using he

theorem joint (hp : 3 ≤ p) (hf : ContDiff ℝ 2 f) (hu : ContDiff ℝ 3 u) (i : Fin d) :
    Continuous (Function.uncurry (fun t : ℝ => derivField p f u i (t • e i))) := by
  have hD : ContDiff ℝ 2 (D u) := hu.fderiv_right (by norm_num)
  have hd : Continuous (D f) := (show ContDiff ℝ 1 (D f) from hf.fderiv_right (by norm_num)).continuous
  have hh : Continuous (H u) := (show ContDiff ℝ 1 (H u) from hD.fderiv_right (by norm_num)).continuous
  have he := hf.continuous
  have hv := hD.continuous
  have hψ := continuous_psi hp
  have hdψ := continuous_dp hp
  unfold Function.uncurry derivField
  fun_prop

end NonLocalLib.Application.G7.Flux
