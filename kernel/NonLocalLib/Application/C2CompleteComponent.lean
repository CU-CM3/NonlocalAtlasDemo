module

public import NonLocalLib.Application.C2CompleteExtension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Weighted components in Proposition 5.6

Du, Gunzburger, Lehoucq and Zhou (7 September 2011), PDF
pp. 26–29. The scalar space is complexified. We identify the
components by their spatial rows on the L² representative,
prove the adjoint sign in physical space, and give both norm
limits and the bounded maps on every admissible Sobolev scale.
The plus row is a symmetric principal value. An ordinary
integral is recovered wherever it exists.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k φ : ℝ → ℝ} {Φ : ℝ → ℝ → ℝ} {ε s : ℝ}

def family (Φ : ℝ → ℝ → ℝ) (ε : ℝ) := restrictProfile ε (Φ ε)

def reverseMap (k : ℝ → ℝ) (i : Fin n) : H n 1 →L[ℂ] Data (R n) := -forward k i

/-- Skew-adjoint identity in the unweighted physical L² pairing,
with both arguments in the common H¹ domain. -/
theorem adjoint_sign (K : SecondMoment n k) (i : Fin n) (u v : H n 1) :
    inner ℂ (forward k i u) (physicalInput n v) =
      inner ℂ (physicalInput n u) (reverseMap k i v) := by
  have b := order_multiplier K.measurable K.nonneg ((frame n).orthonormal.1 i)
    zero_le_one le_rfl K.order_one
  let a := coord n 1 u
  let c := coord n 1 v
  let I : Data (R n) →L[ℂ] Data (R n) := L2Multiplier.op volume 1 inverseWeight
  let A := orderMap k (frame n i) 1
  change inner ℂ (𝓕⁻ (A a)) (𝓕⁻ (I c)) = inner ℂ (𝓕⁻ (I a)) (-(𝓕⁻ (A c)))
  rw [inner_neg_right, ← Lp.inner_fourier_eq (𝓕⁻ (A a)) (𝓕⁻ (I c)),
    ← Lp.inner_fourier_eq (𝓕⁻ (I a)) (𝓕⁻ (A c))]
  simp only [fourier_fourierInv_eq, L2.inner_def, ← integral_neg]
  apply integral_congr_ae
  unfold I A orderMap cost
  filter_upwards [b.apply_ae a, b.apply_ae c, inverseWeight_bound.apply_ae a,
    inverseWeight_bound.apply_ae c] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, RCLike.inner_apply, RCLike.inner_apply]
  simp only [multiplier, inverseWeight, map_mul, map_inv₀, Complex.conj_I, Complex.conj_ofReal]
  ring

theorem forward_bound (K : SecondMoment n k) (i : Fin n) :
    ‖forward k i‖ ≤ (n:ℝ) * (2 * π) := by
  have h := (order_multiplier K.measurable K.nonneg ((frame n).orthonormal.1 i)
    zero_le_one le_rfl K.order_one).op_norm volume
  have b : ‖orderMap k (frame n i) 1‖ ≤ cost (R n) k 1 := h
  have e : cost (R n) k 1 = (n:ℝ) * (2 * π) := by
    simp only [cost, moment, one_add_one_eq_two, Real.rpow_two, Real.rpow_one, K.mass]
  rw [e] at b
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => ?_)
  change ‖(𝓕⁻ (orderMap k (frame n i) 1 (coord n 1 u)) : Data (R n))‖ ≤ _
  rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq, ← (coord n 1).norm_map u]
  exact ((orderMap k (frame n i) 1).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right b (norm_nonneg _))

/-- The order-s maps are continuous linear by construction.
Their actions agree with the physical operators on every
Schwartz input, and the same bounds apply in both directions. -/
structure ScaleBounds (k : ℝ → ℝ) (i : Fin n) (s t : ℝ) : Prop where
  direct : ‖nonlocalDerivative t s k i‖ ≤ cost (R n) k s
  reverse : ‖-nonlocalDerivative t s k i‖ ≤ cost (R n) k s
  on_tests : ∀ ψ, (nonlocalDerivative t s k i (test t ψ)).dist =
    (forward k i (test 1 ψ) : 𝓢'(R n, ℂ))
  compatible : ∀ u, (nonlocalDerivative t s k i u).dist = (nonlocalDerivative t 1 k i u).dist

theorem scale_bounds (P : Normalized n ε φ) (i : Fin n)
    (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : IntegrableOn (fun z : R n => φ ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε))
    (t : ℝ) : ScaleBounds (restrictProfile ε φ) i s t := by
  have K := P.second (Fin.pos i)
  have b := order_norm K.measurable K.nonneg i hs hs' (P.moment hm) t
  exact ⟨b, by rw [norm_neg]; exact b, test_action K i hs hs' (P.moment hm) t,
    order_identity K.measurable K.nonneg i hs hs' (P.moment hm) K.order_one⟩

structure ComponentRows (ε : ℝ) (φ : ℝ → ℝ) (i : Fin n) (u : H n 1) : Prop where
  input : (physicalInput n u : 𝓢'(R n, ℂ)) = u.dist
  value : ∀ᵐ x, PrincipalRow ε (sumRow φ i (physicalInput n u) x)
        (forward (restrictProfile ε φ) i u x) ∧
      IntegrableOn (diffRow φ i (physicalInput n u) x) (ball 0 ε) ∧
      -(∫ z in ball 0 ε, diffRow φ i (physicalInput n u) x z) =
        reverseMap (restrictProfile ε φ) i u x
  ordinary : ∀ᵐ x, IntegrableOn (sumRow φ i (physicalInput n u) x) (ball 0 ε) →
        (∫ z in ball 0 ε, sumRow φ i (physicalInput n u) x z) =
        forward (restrictProfile ε φ) i u x

theorem component_rows (P : Normalized n ε φ) (i : Fin n) (u : H n 1) :
    ComponentRows ε φ i u := by
  refine ⟨input_dist u, ?_, ?_⟩
  · filter_upwards [integral_rows P i u, Lp.coeFn_neg (forward (restrictProfile ε φ) i u)]
      with x hx h
    exact ⟨hx.1,hx.2.1,hx.2.2.trans h.symm⟩
  · filter_upwards [integral_rows P i u] with x hx
    exact fun hi => hx.1.ordinary hi (by simp [sumRow])

-- claim: C2-P5.6@2
/-- Proposition 5.6, (5.10), (5.13a–c). For any positive radius,
the centered row and the symmetric principal value give bounded
maps H¹ → L², with the ordinary interpretation wherever the sum
row exists. The limits in L² are to the positive and negative
weak derivatives. The finite (1+s)-moment also yields bounded
Hᵗ → Hᵗ⁻ˢ extensions. No convergence rate is asserted. -/
theorem component_theorem (P : ∀ ε > 0, Normalized n ε (Φ ε)) (i : Fin n) :
    (∀ ε > 0, (∀ u, ComponentRows ε (Φ ε) i u) ∧
        ‖forward (family Φ ε) i‖ ≤ (n:ℝ)*(2*π) ∧
        ‖reverseMap (family Φ ε) i‖ ≤ (n:ℝ)*(2*π) ∧
        (∀ u v, inner ℂ (forward (family Φ ε) i u) (physicalInput n v) =
          inner ℂ (physicalInput n u) (reverseMap (family Φ ε) i v)) ∧
        (∀ s : ℝ, 0 ≤ s → s ≤ 1 →
          IntegrableOn (fun z : R n => Φ ε ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε) →
          ∀ t : ℝ, ScaleBounds (family Φ ε) i s t)) ∧
      (∀ u : H n 1, (localDerivative i u : 𝓢'(R n, ℂ)) = ∂_{frame n i} u.dist ∧
        Tendsto (fun ε => ‖forward (family Φ ε) i u - localDerivative i u‖)
          (𝓝[>] 0) (𝓝 0) ∧
        Tendsto (fun ε => ‖reverseMap (family Φ ε) i u + localDerivative i u‖)
          (𝓝[>] 0) (𝓝 0)) := by
  constructor
  · intro ε hε
    have K := (P ε hε).second (Fin.pos i)
    have b := forward_bound K i
    exact ⟨component_rows (P ε hε) i, b, by rw [reverseMap, norm_neg]; exact b,
      adjoint_sign K i, fun _ hs hs' hm => scale_bounds (P ε hε) i hs hs' hm⟩
  · intro u
    have ht := forward_limit (shrinking (Fin.pos i) P) i u
    refine ⟨local_dist u i, ?_, ?_⟩
    · simpa only [sub_self, norm_zero, family] using
        (ht.sub (tendsto_const_nhds (x := localDerivative i u))).norm
    · change Tendsto (fun ε => ‖-(forward (family Φ ε) i u) + localDerivative i u‖)
        (𝓝[>] 0) (𝓝 0)
      simpa only [neg_add_cancel, norm_zero, family]
        using (ht.neg.add (tendsto_const_nhds (x := localDerivative i u))).norm

#print axioms component_theorem

end NonLocalLib.Application.C2Complete.Sobolev
