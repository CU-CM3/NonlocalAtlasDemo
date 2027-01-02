module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G7FluxDerivative
public import NonLocalLib.Application.G7FluxDifferentiate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G7 · Summing the coordinate derivatives of the angular averages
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

theorem component (hp : 3 ≤ p) (R : Radial Φ B) (o : Fin d) (hf : ContDiff ℝ 2 f)
    (hu : ContDiff ℝ 3 u) (i : Fin d) :
    Integrable (derivField p f u i 0) (κ d Φ) ∧
    ∫ z, derivField p f u i 0 z ∂κ d Φ =
      constant Φ p o * deriv (fun t : ℝ => flux p f u i (t • e i)) 0 := by
  have hct (t : ℝ) : Continuous (field p f u i (t • e i)) := by
    have := continuous_psi hp
    unfold field
    fun_prop
  have he := under_integral R hct (joint hp hf hu i) (field_diff hp hf hu i)
  simp only [zero_smul] at he
  refine ⟨he.1,?_⟩
  have h := he.2.deriv
  simp_rw [field_value hp R o,deriv_const_mul_field] at h
  exact h.symm

def leading (p : ℝ) (f u : Vec d → ℝ) (z : Vec d) :=
  psi p (D u 0 z)*D f 0 z + dp p (D u 0 z)*(H u 0 z z / 2)*f 0

theorem directions (p : ℝ) (f u : Vec d → ℝ) (z : Vec d) :
    ∑ i, derivField p f u i 0 z = 2*f 0*leading p f u z := by
  have hg : ∑ i, z i * D f 0 (e i) = D f 0 z := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg (D f 0) (coord z)
  have hH : ∑ i, z i * H u 0 (e i) z = H u 0 z z := by
    let L := ContinuousLinearMap.apply ℝ ℝ z
    have h := congrArg L (congrArg (H u 0) (coord z))
    simp only [map_sum,map_smul,smul_eq_mul] at h
    exact h
  calc
    _ = ∑ i, (2*f 0*psi p (D u 0 z)*(z i*D f 0 (e i)) +
          f 0^2 * dp p (D u 0 z)*(z i*H u 0 (e i) z)) := by
      apply Finset.sum_congr rfl
      intros
      unfold derivField
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hg,hH,leading]
      ring

theorem integral_div (hp : 3 ≤ p) (R : Radial Φ B) (o : Fin d) (hf : ContDiff ℝ 2 f)
    (hu : ContDiff ℝ 3 u) (h0 : 0 < f 0) :
    ∫ z, leading p f u z ∂κ d Φ = constant Φ p o / (2*f 0) * divergence p f u := by
  have he := component hp R o hf hu
  have hx := integral_finsetSum (μ:=κ d Φ) Finset.univ
    (f:=fun i z => derivField p f u i 0 z) (fun i _ => (he i).1)
  simp_rw [directions,fun i => (he i).2] at hx
  rw [integral_const_mul,← Finset.mul_sum] at hx
  unfold divergence
  field_simp
  linarith

end NonLocalLib.Application.G7.Flux
