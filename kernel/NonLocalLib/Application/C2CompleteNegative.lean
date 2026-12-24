module

public import NonLocalLib.Application.C2CompleteFirst
public import NonLocalLib.Kernel.RadialPairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · The outer derivative into H⁻¹

Corollary 5.5, (5.15), PDF p. 30. The coefficients leave us
with an L² field, with no spatial derivative assumed. The
outer map must therefore be taken on order-zero data. Its
pairing with H¹ inputs and its local limit are identified below.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ}

def fromL2 (n : ℕ) : Data (R n) →L[ℂ] H n 0 :=
  (coord n 0).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    fourierCLM ℂ (Data (R n))

theorem fromL2_dist (u : Data (R n)) : (fromL2 n u).dist = (u : 𝓢'(R n, ℂ)) := by
  change realize 0 (𝓕 u) = _
  rw [realize_zero, fourierInv_fourier_eq]

def outer (k : ℝ → ℝ) (i : Fin n) : Data (R n) →L[ℂ] H n (-1) :=
  (coord n (-1)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    orderMap k (frame n i) 1 ∘L fourierCLM ℂ (Data (R n))

def localOuter (i : Fin n) : Data (R n) →L[ℂ] H n (-1) :=
  (coord n (-1)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    localComponent (frame n i) ∘L fourierCLM ℂ (Data (R n))

theorem outer_dist (k : ℝ → ℝ) (i : Fin n) (u : Data (R n)) :
    (outer k i u).dist = (nonlocalDerivative 0 1 k i (fromL2 n u)).dist := by
  rw [nonlocalDerivative, transport_dist, zero_sub]
  change realize (-1) _ = realize (-1) (orderMap k (frame n i) 1
    (coord n 0 ((coord n 0).symm (𝓕 u))))
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem local_outer_dist (i : Fin n) (u : Data (R n)) :
    (localOuter i u).dist = ∂_{frame n i} (u : 𝓢'(R n, ℂ)) := by
  have h := realize_local 0 ((frame n).orthonormal.1 i) (𝓕 u)
  rw [zero_sub, realize_zero, fourierInv_fourier_eq] at h
  exact h

/-- Standard Sobolev duality in Bessel coordinates. -/
def pairing (v : H n (-1)) (u : H n 1) := inner ℂ (coord n 1 u) (coord n (-1) v)

theorem pairing_eval (v : H n (-1)) (ψ : 𝓢(R n, ℂ)) :
    pairing v (test 1 ψ) = v.dist (conjugateTest ψ) := by
  rw [pairing, test, LinearIsometryEquiv.apply_symm_apply,
    ← realize_neg_eval, on_coord]

theorem outer_pair (K : SecondMoment n k) (i : Fin n) (v : Data (R n)) (u : H n 1) :
    pairing (outer k i v) u = -inner ℂ (forward k i u) v := by
  have b := order_multiplier K.measurable K.nonneg ((frame n).orthonormal.1 i)
    zero_le_one le_rfl K.order_one
  let A := orderMap k (frame n i) 1
  let a := coord n 1 u
  change inner ℂ a (coord n (-1) ((coord n (-1)).symm (A (𝓕 v)))) =
    -inner ℂ (𝓕⁻ (A a)) v
  rw [LinearIsometryEquiv.apply_symm_apply, ← Lp.inner_fourier_eq (𝓕⁻ (A a)) v,
    fourier_fourierInv_eq, L2.inner_def, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  unfold A orderMap cost
  filter_upwards [b.apply_ae a, b.apply_ae (𝓕 v)] with ξ h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply, RCLike.inner_apply]
  simp only [multiplier, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem outer_moving (P : ∀ ε > 0, Normalized n ε (Φ ε)) :
    Moving (fun ε => outer (n := n) (family Φ ε)) localOuter := by
  intro i u v hu
  have h := shrinking (Fin.pos i) P
  have ht := moving_limit h ((frame n).orthonormal.1 i)
    (((fourierCLM ℂ (Data (R n))).continuous.tendsto v).comp hu)
  refine (((coord n (-1)).symm.continuous.tendsto _).comp ht).congr' ?_
  filter_upwards [h] with δ hδ
  change (coord n (-1)).symm (component (family Φ δ) _ _) =
    (coord n (-1)).symm (orderMap (family Φ δ) _ _ _)
  unfold family
  rw [RadialDerivative.order_one hδ.1]
  rfl

#print axioms outer_pair
#print axioms local_outer_dist
#print axioms outer_moving

end NonLocalLib.Application.C2Complete.Sobolev
