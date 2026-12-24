module

public import NonLocalLib.Application.C2CompleteOperators
public import NonLocalLib.Kernel.RadialPrincipalValue
public import NonLocalLib.Kernel.RadialCoefficients
public import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Sobolev operators in Bessel potential spaces

Du, Gunzburger, Lehoucq and Zhou, 7 September 2011,
PDF pp. 27–31. The Sobolev space used here consists of tempered
distributions satisfying Mathlib's MemSobolev predicate. Give it
the norm of the L² Bessel potential and transport the multiplier
operators to continuous linear maps on these spaces.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv

/-- Order-t Bessel potential space in dimension n. -/
structure H (n : ℕ) (t : ℝ) where
  dist : 𝓢'(R n, ℂ)
  member : MemSobolev t 2 dist

variable {n : ℕ} {s t : ℝ}

def chart (n : ℕ) (t : ℝ) : H n t ≃ Data (R n) :=
  (show H n t ≃ {f : 𝓢'(R n, ℂ) // MemSobolev t 2 f} from
    ⟨fun u => ⟨u.dist, u.member⟩, fun f => ⟨f.val, f.property⟩,
      fun _ => rfl, fun _ => rfl⟩).trans (sobolevEquiv t).symm

instance : NormedAddCommGroup (H n t) := (chart n t).normedAddCommGroup

instance : NormedSpace ℂ (H n t) := AddEquiv.normedSpace ℂ (chart n t).addEquiv

/-- The Fourier coordinate of the Bessel potential is an isometry. -/
def coord (n : ℕ) (t : ℝ) : H n t ≃ₗᵢ[ℂ] Data (R n) where
  toLinearEquiv := (chart n t).addEquiv.linearEquiv ℂ
  norm_map' _ := rfl

@[simp] theorem from_coord (u : Data (R n)) :
    ((coord n t).symm u).dist = realize t u := rfl

theorem on_coord (u : H n t) : realize t (coord n t u) = u.dist := by
  rw [← from_coord, LinearIsometryEquiv.symm_apply_apply]

/-- Under the transported operations the underlying distribution
depends continuously and linearly on the element of H. -/
def toDist (n : ℕ) (t : ℝ) : H n t →L[ℂ] 𝓢'(R n, ℂ) :=
  realizeL t ∘L (coord n t).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem toDist_apply (u : H n t) : toDist n t u = u.dist := on_coord u

@[simp] theorem dist_add (u v : H n t) : (u+v).dist = u.dist + v.dist := by
  rw [← toDist_apply, map_add, toDist_apply, toDist_apply]

@[simp] theorem dist_neg (u : H n t) : (-u).dist = -u.dist := by
  rw [← toDist_apply, map_neg, toDist_apply]

@[simp] theorem dist_smul (a : ℂ) (u : H n t) : (a • u).dist = a • u.dist := by
  rw [← toDist_apply, map_smul, toDist_apply]

@[simp] theorem dist_sub (u v : H n t) : (u-v).dist = u.dist - v.dist := by
  rw [← toDist_apply, map_sub, toDist_apply, toDist_apply]

/-- The norm is exactly the norm of the L² function representing
the Bessel potential of the distribution. -/
theorem norm_potential (u : H n t) :
    ∃ g : Data (R n), (g : 𝓢'(R n, ℂ)) = besselPotential (R n) ℂ t u.dist ∧
      ‖g‖ = ‖u‖ := by
  refine ⟨𝓕⁻ (coord n t u), ?_, ?_⟩
  · rw [← on_coord u, bessel_realize]
  · rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq, LinearIsometryEquiv.norm_map]

/-- Physical realization of an H¹ element as an L² function. -/
def physicalInput (n : ℕ) : H n 1 →L[ℂ] Data (R n) :=
  physical ∘L (coord n 1).toContinuousLinearEquiv.toContinuousLinearMap

theorem input_dist (u : H n 1) : (physicalInput n u : 𝓢'(R n, ℂ)) = u.dist :=
  (physical_realize (coord n 1 u)).trans (on_coord u)

/-- Transport a coordinate multiplier between two arbitrary
orders. This fixes the action on all elements, including those
which are only distributions. -/
def transport (t s : ℝ) (A : Data (R n) →L[ℂ] Data (R n)) : H n t →L[ℂ] H n s :=
  (coord n s).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L A ∘L
    (coord n t).toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem transport_apply (A : Data (R n) →L[ℂ] Data (R n)) (u : H n t) :
    coord n s (transport t s A u) = A (coord n t u) :=
  LinearIsometryEquiv.apply_symm_apply _ _

theorem transport_dist (A : Data (R n) →L[ℂ] Data (R n)) (u : H n t) :
    (transport t s A u).dist = realize s (A (coord n t u)) := rfl

theorem transport_norm (A : Data (R n) →L[ℂ] Data (R n)) (s t : ℝ) :
    ‖transport t s A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [← (coord n s).norm_map, transport_apply, ← (coord n t).norm_map u]
  exact A.le_opNorm _

/-- The coordinate directions of the printed components. -/
abbrev frame (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

def derivative (t : ℝ) (i : Fin n) : H n t →L[ℂ] H n (t-1) :=
  transport t (t-1) (localComponent (frame n i))

theorem derivative_dist (u : H n t) (i : Fin n) :
    (derivative t i u).dist = ∂_{frame n i} u.dist := by
  rw [derivative, transport_dist, realize_local _ ((frame n).orthonormal.1 i), on_coord]

def nonlocalDerivative (t s : ℝ) (k : ℝ → ℝ) (i : Fin n) :
    H n t →L[ℂ] H n (t-s) :=
  transport t (t-s) (orderMap k (frame n i) s)

theorem order_norm {k : ℝ → ℝ} (hk : Measurable k) (hp : ∀ r, 0 ≤ r → 0 ≤ k r) (i : Fin n)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := R n) k s)) (t : ℝ) :
    ‖nonlocalDerivative t s k i‖ ≤ cost (R n) k s :=
  (transport_norm _ _ _).trans ((order_multiplier hk hp ((frame n).orthonormal.1 i) hs hs' hm).op_norm volume)

/-- The multiplier on a tempered distribution does not depend on
the chosen admissible loss of order. This proof does not require
a unit upper bound on the interaction radius. -/
theorem order_identity {k : ℝ → ℝ} (hk : Measurable k) (hp : ∀ r, 0 ≤ r → 0 ≤ k r)
    (i : Fin n) (hs : 0 ≤ s) (hs' : s ≤ 1) (hm : Integrable (moment (E := R n) k s))
    (hm' : Integrable (moment (E := R n) k 1)) (u : H n t) :
    (nonlocalDerivative t s k i u).dist = (nonlocalDerivative t 1 k i u).dist := by
  rw [nonlocalDerivative, nonlocalDerivative, transport_dist, transport_dist]
  have b := order_multiplier hk hp ((frame n).orthonormal.1 i) hs hs' hm
  have b' := order_multiplier hk hp ((frame n).orthonormal.1 i) zero_le_one le_rfl hm'
  apply (fourierEquiv ℂ 𝓢'(R n, ℂ)).injective
  change 𝓕 (_ : 𝓢'(R n, ℂ)) = 𝓕 (_ : 𝓢'(R n, ℂ))
  rw [realize_fourier, realize_fourier]
  ext φ
  rw [smulLeftCLM_apply_apply, smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [b.apply_ae (coord n t u), b'.apply_ae (coord n t u)] with ξ hξ hξ'
  unfold orderMap cost
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
    SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), hξ, hξ']
  have hw (q : ℝ) : ((1 + ‖ξ‖^2)^(-(t-q)/2) : ℝ) =
      (1 + ‖ξ‖^2)^(-t/2) * weight ξ ^ q := by
    rw [weight, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    ring_nf
  rw [hw s, hw 1]
  simp only [multiplier, Complex.ofReal_mul, Complex.ofReal_div, smul_eq_mul]
  have hn (q : ℝ) : ((weight ξ ^ q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (weight_pos ξ) q).ne'
  have h₁ := hn s
  have h₂ := hn 1
  field_simp

#print axioms norm_potential
#print axioms order_norm
#print axioms order_identity

end NonLocalLib.Application.C2Complete.Sobolev
