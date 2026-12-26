module

public import NonLocalLib.Application.E6DecayEquation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Critical dissipation along finite Euler grids

For the critical moment the dimension-dependent exponent is below
one. Summing against the terminal value yields a two-time estimate
that will persist through L¹ convergence.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

variable {u v : bounded (volume : Measure E)}

theorem critical_step (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hN : σ < (finrank ℝ E:ℝ)) (hp : 1 < p) (hpc : p = (1-m)*(finrank ℝ E:ℝ)/σ)
    (hh : 0 < h) (hs : E6Jump.Step volume (bond E σ) m h u.val v.val P) :
    mass volume p u.val + strength (volume : Measure E) m σ p (coefficient E σ) * h *
      mass volume p u.val ^ (1-σ/(finrank ℝ E:ℝ)) ≤ mass volume p v.val := by
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  have hd := (step_equation hσ hm hs).dissipate hm (mul_pos hh hc)
    hσ.1 hN hp hpc (E6StepIteration.initial_finite hp.le u)
  have he : strength (volume : Measure E) m σ p (h * coefficient E σ) =
      strength (volume : Measure E) m σ p (coefficient E σ) * h := by
    unfold strength
    ring
  rw [he] at hd
  have h' := (step_chain hp u v).trans hd
  rw [show powerMass volume p u.val = mass volume p u.val from rfl] at h'
  linarith only [h']

theorem grid_sum (hq : 0 < q) (hK : 0 < K) (hh : 0 < h)
    {D : ℕ → ℝ} (hn : ∀ n, 0 ≤ D n)
    (hs : ∀ n, D (n+1) + K*h*(D (n+1))^q ≤ D n) (n : ℕ) :
    D n + K * ((n:ℝ)*h) * (D n)^q ≤ D 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : D (n+1) ≤ D n := (le_add_of_nonneg_right
      (mul_nonneg (mul_pos hK hh).le (Real.rpow_nonneg (hn _) _))).trans (hs n)
    have he := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hn _) hm hq.le)
      (by positivity : 0 ≤ K * ((n:ℝ)*h))
    rw [Nat.cast_succ]
    linarith only [ih,he,hs n]

theorem critical_grid (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hN : σ < (finrank ℝ E:ℝ)) (hp : 1 < p) (hpc : p = (1-m)*(finrank ℝ E:ℝ)/σ)
    (hJ : Stationary volume (bond E σ) m J) (v : bounded (volume : Measure E))
    {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    mass volume p ((J (width t n))^[n+1] v).val +
      strength (volume : Measure E) m σ p (coefficient E σ) * (t:ℝ) *
      mass volume p ((J (width t n))^[n+1] v).val ^ (1-σ/(finrank ℝ E:ℝ)) ≤
      mass volume p v.val := by
  let D := fun j => mass volume p ((J (width t n))^[j] v).val
  have hq : 0 < 1-σ/(finrank ℝ E:ℝ) :=
    sub_pos.mpr ((div_lt_one (hσ.1.trans hN)).mpr hN)
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  have hK := strength_pos (volume : Measure E) σ hm hp hc
  have hh := E6EulerGrid.width_pos ht n
  rw [← E6EulerGrid.exact_time t n]
  change D (n+1) + _ ≤ D 0
  apply grid_sum hq hK hh
  · intro j
    exact integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  intro j
  obtain ⟨_,hj⟩ := hJ _ hh ((J (width t n))^[j] v)
  simp only [D,Function.iterate_succ_apply']
  exact critical_step hσ hm hN hp hpc hh hj

#print axioms critical_grid

end Spectral

end NonLocalLib.Application.E6Continue
