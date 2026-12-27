module

public import NonLocalLib.Application.N16GainNull
public import NonLocalLib.Application.C9DirichletSigns
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Data on the domain and the right hand side of (2.2)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

open C7Weighted

variable {ℓ : (C9.Space n → ℝ) → ℝ}

open C9.Dirichlet (Field trans)

theorem load_integrable (hr : -s ≤ r) (hf : Reg r F) (hw : Reg s V) :
    Integrable (fun ξ => pair (F ξ) (V ξ)) := by
  have hf' := hf.lower hr
  apply (hf'.finite.add hw.finite).mono' (pair_meas hf.meas hw.meas).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,Pi.add_apply]
  refine (pair_bound _ _).trans ?_
  have h : ‖F x‖*‖V x‖ = (W (-s) x * ‖F x‖) * (W s x * ‖V x‖) := by
    rw [mul_mul_mul_comm,← W_add,neg_add_cancel,W,rpow_zero,one_mul]
  rw [h]
  simpa [mass] using young (u := W (-s) x * ‖F x‖) (v := W s x * ‖V x‖) one_pos

theorem load_l2 (G : Field n) (hw : Basic w) :
    load (trans n G) (hat w) = ∫ x, G x * w x := by
  let W := hw.two.toLp w
  have he : (W : X → ℝ) =ᵐ[volume] w := hw.two.coeFn_toLp
  have h := congrArg Complex.re (C9.Dirichlet.embedded_pair W G)
  rw [L2.inner_def,Complex.ofReal_re] at h
  have h' := integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) (trans n W) (trans n G))
  change _ = Complex.re _ at h'
  rw [← h'] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  · apply integral_congr_ae
    filter_upwards [C9.Dirichlet.integral_trans hw.one W he] with ξ hξ
    rw [RCLike.inner_apply,hξ]
    rfl
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx,mul_comm]

/-- Standard extension definition for L² data of order r ≥ 0. -/
def Restriction (Ω : Set X) (r : ℝ) (f : X → ℝ) : Prop :=
  ∃ G : Field n, (G : X → ℝ) =ᵐ[volume.restrict Ω] f ∧ Reg r (trans n G)

theorem Restriction.datum (hd : Smooth Ω) (hf : Restriction Ω r f) (s : ℝ) :
    Datum Ω s r (fun w => ∫ x in Ω, f x*w x) := by
  obtain ⟨G,hg,hg'⟩ := hf
  refine ⟨trans n G,hg',?_⟩
  intro w hw
  rw [load_l2 G (hw.basic hd.bounded)]
  have he : ∀ᵐ x ∂volume, x ∉ Ω → G x * w x = 0 := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier Ω by
      rw [ae_iff]; simpa using hd.null] with x hx
    rw [hd.opened.frontier_eq] at hx
    intro h
    rw [hw.supp x (fun h' => hx ⟨h',h⟩),mul_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero he]
  exact integral_congr_ae (hg.symm.mul (EventuallyEq.rfl : w =ᵐ[volume.restrict Ω] w))

#print axioms Restriction.datum

end NonLocalLib.Application.N16.Gain
