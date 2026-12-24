module

public import NonLocalLib.Application.C13
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C13

variable {n : ℕ}

/-- Component of the fractional gradient, in the increment convention of C13. -/
def component (c s : ℝ) (v : Space n) (u : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ z : Space n, ⟪v, kernel c s z⟫ * (u (x + z) - u x)

def mixedDiff (c s : ℝ) (v w : Space n) (u : Space n → ℝ) (x z t : Space n) : ℝ :=
  ⟪v, kernel c s z⟫ * (⟪w, kernel c s t⟫ *
    ((u ((x+z)+t) - u (x+z)) - (u (x+t) - u x)))

def goodRows (c s : ℝ) (v : Space n) (u : Space n → ℝ) : Prop :=
  ∀ x, Integrable (fun z : Space n => ⟪v, kernel c s z⟫ * (u (x + z) - u x))

theorem componentCommute {c s : ℝ} {v w : Space n} {u : Space n → ℝ} {x : Space n}
    (hv : goodRows c s v u) (hw : goodRows c s w u)
    (hi : Integrable (Function.uncurry (mixedDiff c s v w u x)) (volume.prod volume)) :
    component c s v (component c s w u) x = component c s w (component c s v u) x := by
  have expand (a b : Space n) (hb : goodRows c s b u) :
      component c s a (component c s b u) x =
        ∫ z, ∫ t, mixedDiff c s a b u x z t := by
    unfold component mixedDiff
    apply integral_congr_ae
    filter_upwards with z
    rw [← integral_sub (hb (x+z)) (hb x), ← integral_const_mul]
    simp only [mul_sub]
  rw [expand v w hw, expand w v hv, integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with z
  rw [mixedDiff, mixedDiff, add_right_comm x t z]
  ring

theorem componentNeg (c s : ℝ) (v : Space n) (u : Space n → ℝ) (x : Space n) :
    component c s v (fun y => -u y) x = -component c s v u x := by
  unfold component
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  ring

-- claim: C13-t4-2@1
/-- Theorem 4.2 for an arbitrary two-row, two-column minor. Write the
two nonzero rows of the embedded cofactor as signed pairs. Fubini and
commutation of the actual increment kernels give zero divergence in
each row. Absolute integrability of the first and mixed differences is
assumed. The higher minors and principal-value formulation are separate. -/
theorem piolaTwo {c s : ℝ} {v w : Space n} {u b : Space n → ℝ} {x : Space n}
    (huv : goodRows c s v u) (huw : goodRows c s w u)
    (hbv : goodRows c s v b) (hbw : goodRows c s w b)
    (hi : Integrable (Function.uncurry (mixedDiff c s v w u x)) (volume.prod volume))
    (hj : Integrable (Function.uncurry (mixedDiff c s v w b x)) (volume.prod volume)) :
    component c s v (component c s w b) x + component c s w (fun y => -component c s v b y) x = 0 ∧
    component c s v (fun y => -component c s w u y) x + component c s w (component c s v u) x = 0 := by
  rw [componentNeg, componentNeg, componentCommute huv huw hi, componentCommute hbv hbw hj]
  simp

#print axioms piolaTwo

-- claim: C13-t6-2@1
/-- Theorem 6.2, derivation of the weak identity for an admissible test.
The paths U+tV and A+tB represent the state and its fractional derivative.
Assume minimality along this path, the two pointwise partial derivatives
and an integrable local bound for their pairings. The differentiation of
the integral and cancellation of both terms are proved here. Verifying
the majorant from the growth hypotheses remains separate. -/
theorem weakEquation {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    (U V : Space n → Space n) (A B : Space n → M)
    (W : Space n → Space n → M → ℝ)
    (Wu : Space n → Space n → M → Space n) (Wa : Space n → Space n → M → M)
    (F : ℝ → Space n → ℝ) (he : ∀ t x, F t x = W x (U x + t • V x) (A x + t • B x))
    (hmin : ∀ t : ℝ, (∫ x, F 0 x) ≤ ∫ x, F t x)
    (hm : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) volume)
    (hi : Integrable (F 0))
    (h₁ : Integrable (fun x => ⟪Wu x (U x) (A x), V x⟫))
    (h₂ : Integrable (fun x => ⟪Wa x (U x) (A x), B x⟫))
    (hd : ∀ᵐ x ∂volume, ∀ u a,
      HasFDerivAt (Function.uncurry (W x))
        ((innerSL ℝ (Wu x u a)).coprod (innerSL ℝ (Wa x u a))) (u,a))
    {m : Space n → ℝ} (him : Integrable m)
    (hb : ∀ᵐ x ∂volume, ∀ t : ℝ, t ∈ Ioo (-1) 1 →
      ‖⟪Wu x (U x + t • V x) (A x + t • B x), V x⟫ +
        ⟪Wa x (U x + t • V x) (A x + t • B x), B x⟫‖ ≤ m x) :
    (∫ x, ⟪Wa x (U x) (A x), B x⟫) = -(∫ x, ⟪Wu x (U x) (A x), V x⟫) := by
  let F' := fun t : ℝ => fun x => ⟪Wu x (U x + t • V x) (A x + t • B x), V x⟫ +
        ⟪Wa x (U x + t • V x) (A x + t • B x), B x⟫
  have hd' : ∀ᵐ x ∂volume, ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (F · x) (F' t x) t := by
    filter_upwards [hd] with x hx
    intro t _
    have hu : HasDerivAt (fun a : ℝ => U x + a • V x) (V x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (V x)).const_add (U x)
    have ha : HasDerivAt (fun a : ℝ => A x + a • B x) (B x) t := by
      simpa using ((hasDerivAt_id' t).smul_const (B x)).const_add (A x)
    simp_rw [he]
    exact (hx _ _).comp_hasDerivAt t (hu.prodMk ha)
  have hfm : AEStronglyMeasurable (F' 0) volume := by
    simpa [F', Pi.add_def] using (h₁.add h₂).1
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one) hm hi hfm hb him hd').2
  have hloc : IsLocalMin (fun t => ∫ x, F t x) 0 := Eventually.of_forall hmin
  have hz := hloc.hasDerivAt_eq_zero h
  simp only [F', zero_smul, add_zero, integral_add h₁ h₂] at hz
  linarith

#print axioms weakEquation

-- claim: C13-t5-2@1
/-- Theorem 5.2, (48) to (49) for one fixed test φ and a minor of
positive size k. The functionals Lⱼ represent the pairings against Kφ
applied to the embedded cofactor. Their uniform bound and weak limit,
the strong convergence of the selected components and the Piola identities
are inputs. This derives convergence of the tested determinants without
assuming convergence on moving test fields. -/
theorem minorLimit {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : ℕ → Z} {v : Z} (strong : Tendsto u atTop (𝓝 v))
    {L : ℕ → Z →L[ℝ] ℝ} {l : Z →L[ℝ] ℝ} {M : ℝ} (bound : ∀ j, ‖L j‖ ≤ M)
    (weak : ∀ z, Tendsto (fun j => L j z) atTop (𝓝 (l z)))
    (φ : Space n → ℝ) (d : ℕ → Space n → ℝ) (D : Space n → ℝ)
    {k : ℝ} (hk : 0 < k)
    (idj : ∀ j, k * (∫ x, d j x * φ x) = -L j (u j))
    (idL : k * (∫ x, D x * φ x) = -l v) :
    Tendsto (fun j => ∫ x, d j x * φ x) atTop (𝓝 (∫ x, D x * φ x)) := by
  have he : Tendsto (fun j => L j (u j - v)) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro j
      exact ((L j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (bound j) (norm_nonneg _))
    · simpa using (strong.sub_const v).norm.const_mul M
  have hz : Tendsto (fun j => L j (u j)) atTop (𝓝 (l v)) := by
    simpa only [map_sub,sub_add_cancel,zero_add] using he.add (weak v)
  have h := hz.neg.div_const k
  rw [← idL, mul_div_cancel_left₀ _ hk.ne'] at h
  refine h.congr' (.of_forall fun j => ?_)
  rw [← idj, mul_div_cancel_left₀ _ hk.ne']

#print axioms minorLimit

end NonLocalLib.Application.C13
