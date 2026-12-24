module

public import NonLocalLib.Application.C2CompleteFields
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · The six first order limits

Du, Gunzburger, Lehoucq and Zhou, (5.14), PDF pp. 29–30.
We use Proposition 5.6 componentwise. The pointwise plus
integrals have the interpretation proved in component_rows.
This file also proves the three adjoint identities in the
physical L² products of the fields.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k φ : ℝ → ℝ} {Φ Ψ : ℝ → ℝ → ℝ} {ε s : ℝ}

/-- The first four bounded operators, assembled from a family
of directional components. -/
def FieldBounds (n : ℕ) (k : ℝ → ℝ) (s t : ℝ) : Prop :=
  let A := nonlocalDerivative (n := n) t s k
  let b := cost (R n) k s
  ‖gradient A‖ ≤ b ∧ ‖-gradient A‖ ≤ b ∧
    ‖divergence A‖ ≤ (n:ℝ)*b ∧ ‖-divergence A‖ ≤ (n:ℝ)*b

theorem field_bounds (hn : 0 < n) (P : Normalized n ε φ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : IntegrableOn (fun z : R n => φ ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε)) (t : ℝ) :
    FieldBounds n (restrictProfile ε φ) s t := by
  have h (i : Fin n) := (scale_bounds P i hs hs' hm t).direct
  exact gradient_bounds ((norm_nonneg _).trans (h ⟨0,hn⟩)) h

theorem curl_bound (P : Normalized 3 ε φ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hm : IntegrableOn (fun z : R 3 => φ ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε)) (t : ℝ) :
    ‖rotation (nonlocalDerivative t s (restrictProfile ε φ))‖ ≤
      2 * cost (R 3) (restrictProfile ε φ) s := by
  have h (i : Fin 3) := (scale_bounds P i hs hs' hm t).direct
  exact rotation_bound ((norm_nonneg _).trans (h 0)) h

theorem adjoint_grad_div (K : SecondMoment n k) (u : H n 1) (v : Fin n → H n 1) :
    (∑ i, inner ℂ (gradient (forward k) u i) (physicalInput n (v i))) =
      inner ℂ (physicalInput n u) (-(divergence (forward k) v)) ∧
    inner ℂ (divergence (forward k) v) (physicalInput n u) =
      ∑ i, inner ℂ (physicalInput n (v i)) (-(gradient (forward k) u i)) := by
  rw [divergence_apply, inner_neg_right, inner_sum, ← Finset.sum_neg_distrib, sum_inner]
  constructor
  · apply Finset.sum_congr rfl
    intro i _
    rw [← inner_neg_right]
    exact adjoint_sign K i u (v i)
  · exact Finset.sum_congr rfl fun i _ => adjoint_sign K i (v i) u

theorem adjoint_rotation (K : SecondMoment 3 k) (v w : Fin 3 → H 3 1) :
    (∑ i, inner ℂ (rotation (forward k) v i) (physicalInput 3 (w i))) =
      ∑ i, inner ℂ (physicalInput 3 (v i)) (rotation (forward k) w i) := by
  have hs (i j l : Fin 3) :
      inner ℂ (forward k i (v j)) (physicalInput 3 (w l)) =
        -inner ℂ (physicalInput 3 (v j)) (forward k i (w l)) := by
    rw [← inner_neg_right]
    exact adjoint_sign K i (v j) (w l)
  simp only [Fin.sum_univ_three, rotation_apply, inner_sub_left, inner_sub_right, hs]
  let I := fun i j l => inner ℂ (physicalInput 3 (v i)) (forward k j (w l))
  change (-I 2 1 0 - -I 1 2 0) + (-I 0 2 1 - -I 2 0 1) + (-I 1 0 2 - -I 0 1 2) =
    (I 0 1 2 - I 0 2 1) + (I 1 2 0 - I 1 0 2) + (I 2 0 1 - I 2 1 0)
  ring

/-- Strong convergence in physical L² even for a strongly
convergent family of H¹ inputs. -/
theorem first_moving (P : ∀ ε > 0, Normalized n ε (Φ ε)) :
    Moving (fun ε => forward (n := n) (family Φ ε)) localDerivative := by
  intro i u v hu
  have h := shrinking (Fin.pos i) P
  have ht := moving_limit h ((frame n).orthonormal.1 i)
    (((coord n 1).continuous.tendsto v).comp hu)
  refine (((fourierInvCLM ℂ (Data (R n))).continuous.tendsto _).comp ht).congr' ?_
  filter_upwards [h] with δ hδ
  change 𝓕⁻ (component (family Φ δ) _ _) = 𝓕⁻ (orderMap (family Φ δ) _ _ _)
  unfold family
  rw [RadialDerivative.order_one hδ.1]
  rfl

structure FieldLimits (Φ : ℝ → ℝ → ℝ) (u : H n 1) (v : Fin n → H n 1) : Prop where
  D : Tendsto (fun ε => divergence (forward (family Φ ε)) v)
    (𝓝[>] 0) (𝓝 (divergence localDerivative v))
  Dstar : Tendsto (fun ε => -(gradient (forward (family Φ ε)) u))
    (𝓝[>] 0) (𝓝 (-(gradient localDerivative u)))
  G : Tendsto (fun ε => gradient (forward (family Φ ε)) u)
    (𝓝[>] 0) (𝓝 (gradient localDerivative u))
  Gstar : Tendsto (fun ε => -(divergence (forward (family Φ ε)) v))
    (𝓝[>] 0) (𝓝 (-(divergence localDerivative v)))

/-- Both curl operators use the same cyclic combination, by
the physical self-adjoint pairing above. -/
def CurlLimit (Ψ : ℝ → ℝ → ℝ) (w : Fin 3 → H 3 1) : Prop :=
  Tendsto (fun ε => rotation (forward (family Ψ ε)) w)
    (𝓝[>] 0) (𝓝 (rotation localDerivative w))

theorem field_limits (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (u : H n 1) (v : Fin n → H n 1) : FieldLimits Φ u v := by
  have hd := (first_moving P).divergence (tendsto_const_nhds (x := v))
  have hg := (first_moving P).gradient (tendsto_const_nhds (x := u))
  exact ⟨hd,hg.neg,hg,hd.neg⟩

theorem curl_limit (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε)) (w : Fin 3 → H 3 1) :
    CurlLimit Ψ w := (first_moving Q).rotation tendsto_const_nhds

-- claim: C2-C5.4@2
/-- Corollary 5.4, (5.14). For normalized radial profiles,
all six bounded maps converge on each H¹ input in the L² norm.
The curl and its adjoint coincide. The orders in (5.13c) give
bounded Hᵗ → Hᵗ⁻ˢ maps. As in component_theorem, a symmetric
principal value is used for sum rows and it coincides with
the ordinary integral wherever the latter exists. -/
theorem first_order (hn : 0 < n) (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε)) :
    (∀ (u : H n 1) (v : Fin n → H n 1), FieldLimits Φ u v) ∧
    (∀ w, CurlLimit Ψ w) ∧
    (∀ ε > 0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      IntegrableOn (fun z : R n => Φ ε ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε) →
      ∀ t, FieldBounds n (family Φ ε) s t) ∧
    (∀ ε > 0, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      IntegrableOn (fun z : R 3 => Ψ ε ‖z‖ * ‖z‖^((1:ℝ)+s)) (ball 0 ε) →
      ∀ t, ‖rotation (nonlocalDerivative t s (family Ψ ε))‖ ≤
      2 * cost (R 3) (family Ψ ε) s) ∧
    (∀ ε > 0, ∀ v w, (∑ i, inner ℂ (rotation (forward (family Ψ ε)) v i)
      (physicalInput 3 (w i))) =
      ∑ i, inner ℂ (physicalInput 3 (v i)) (rotation (forward (family Ψ ε)) w i)) :=
  ⟨field_limits P, curl_limit Q, fun ε hε _ hs hs' hm => field_bounds hn (P ε hε) hs hs' hm,
    fun ε hε _ hs hs' hm => curl_bound (Q ε hε) hs hs' hm,
    fun ε hε => adjoint_rotation ((Q ε hε).second (by decide))⟩

#print axioms adjoint_grad_div
#print axioms first_order

end NonLocalLib.Application.C2Complete.Sobolev
