module

public import NonLocalLib.Application.G7ConsistencyEvent
public import NonLocalLib.Application.G8DebiasBasis
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# G8 · The drift and trace equal the differential operator in (64)
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.Debias

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {x : Vec d} {v φ f γ : Vec d → ℝ} {h δ K : ℝ}
    {A L R T J U F D₁ : ℝ}

def field (γ f φ : Vec d → ℝ) (i : Fin d) (y : Vec d) :=
  γ y * f y^2 * D φ y (e i)

def continuum (γ f φ : Vec d → ℝ) (x : Vec d) :=
  (∑ i, deriv (fun t : ℝ => field γ f φ i (x+t • e i)) 0) / f x

theorem field_deriv (hγ : DifferentiableAt ℝ γ x) (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ (D φ) x) (i : Fin d) :
    deriv (fun t : ℝ => field γ f φ i (x+t • e i)) 0 =
      f x * (γ x * f x * hessAt φ x i i + 2*γ x*(gradAt f x i*gradAt φ x i)
        + f x*(gradAt γ x i*gradAt φ x i)) := by
  let y := fun t : ℝ => x+t • e i
  have hp : HasDerivAt y (e i) 0 := by
    simpa [y] using (((hasDerivAt_id' (0:ℝ)).smul_const (e i)).const_add x)
  have he : y 0 = x := by simp [y]
  have hd {g : Vec d → ℝ} (hg : DifferentiableAt ℝ g x) :
      HasDerivAt (fun t => g (y t)) (D g x (e i)) 0 := by
    rw [← he] at hg
    have ha := hg.hasFDerivAt.comp_hasDerivAt 0 hp
    rw [he] at ha
    exact ha
  rw [← he] at hv
  have hD := hv.hasFDerivAt.comp_hasDerivAt 0 hp
  rw [he] at hD
  have h1 : HasDerivAt (fun t => D φ (y t) (e i)) (H φ x (e i) (e i)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt.comp_hasDerivAt 0 hD
  have h2 := (((hd hγ).mul ((hd hf).pow 2)).mul h1).deriv
  simp only [Pi.pow_def,Pi.mul_def,he] at h2
  unfold field hessAt gradAt
  change deriv (fun t => γ (y t)*f (y t)^2*D φ (y t) (e i)) 0 = _
  rw [h2]
  norm_num
  ring

theorem continuum_eq (hγ : DifferentiableAt ℝ γ x) (hf : DifferentiableAt ℝ f x)
    (hv : DifferentiableAt ℝ (D φ) x) (h0 : 0 < f x) :
    continuum γ f φ x = limit (γ x) (f x) (gradAt γ x) (gradAt f x) (gradAt φ x) (hessAt φ x) := by
  simp only [continuum,field_deriv hγ hf hv,limit,Finset.sum_add_distrib,← Finset.mul_sum]
  field_simp

end NonLocalLib.Application.G8.Debias
