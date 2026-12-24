module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-!
# Laws of differences in Gaussian particle systems

For a Gaussian configuration with common means and a common off-diagonal
covariance, all differences have the same one- and two-neighbor laws as
independent samples from a Gaussian with the diagonal excess covariance.
The common off-diagonal part need not be positive semidefinite.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.GaussianContrasts
open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

variable {Ω W E ι : Type*}
  [NormedAddCommGroup Ω] [NormedSpace ℝ Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {P : Measure Ω} {Q : Measure W} {ν : Measure E}

/-- Equality of all projected means and variances determines the law of
a linear image of Gaussian data. -/
theorem map_eq [IsGaussian P] [IsGaussian Q] [CompleteSpace E] [SecondCountableTopology E]
    (T : Ω →L[ℝ] E) (S : W →L[ℝ] E)
    (hm : ∀ L : StrongDual ℝ E, (∫ x, L (T x) ∂P) = ∫ x, L (S x) ∂Q)
    (hv : ∀ L : StrongDual ℝ E, Var[⇑(L.comp T); P] = Var[⇑(L.comp S); Q]) :
    P.map T = Q.map S := by
  have := isGaussian_map (μ := P) T
  have := isGaussian_map (μ := Q) S
  apply Measure.ext_of_charFunDual
  funext L
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal,
    integral_complex_ofReal, integral_map T.continuous.aemeasurable L.continuous.aestronglyMeasurable,
    integral_map S.continuous.aemeasurable L.continuous.aestronglyMeasurable,
    variance_map L.continuous.aemeasurable T.continuous.aemeasurable,
    variance_map L.continuous.aemeasurable S.continuous.aemeasurable, hm L]
  rw [← ContinuousLinearMap.coe_comp, ← ContinuousLinearMap.coe_comp, hv L]

variable [DecidableEq ι]

/-- The reference law ν supplies the diagonal excess covariance. Common
means and common covariances are specified in every pair of real directions. -/
structure Profile (P : Measure Ω) (X : ι → Ω →L[ℝ] E) (ν : Measure E)
    (B : StrongDual ℝ E → StrongDual ℝ E → ℝ) : Prop where
  mean : ∀ i j (L : StrongDual ℝ E), (∫ x, L (X i x) ∂P) = ∫ x, L (X j x) ∂P
  cov : ∀ i j (L M : StrongDual ℝ E),
    cov[⇑(L.comp (X i)), ⇑(M.comp (X j)); P] =
      B L M + if i = j then cov[⇑L, ⇑M; ν] else 0

variable {X : ι → Ω →L[ℝ] E} {B : StrongDual ℝ E → StrongDual ℝ E → ℝ}
  {i j k : ι} [IsGaussian P]

omit [BorelSpace E] in
theorem Profile.centered (a : Profile P X ν B) (i j : ι) (L : StrongDual ℝ E) :
    (∫ x, L ((X i - X j) x) ∂P) = 0 := by
  have hi := IsGaussian.integrable_dual P (L.comp (X i))
  have hj := IsGaussian.integrable_dual P (L.comp (X j))
  change (∫ x, L (X i x - X j x) ∂P) = 0
  simp_rw [map_sub]
  change (∫ x, (L.comp (X i)) x - (L.comp (X j)) x ∂P) = _
  rw [integral_sub hi hj]
  exact sub_eq_zero.mpr (a.mean i j L)

omit [BorelSpace E] in
theorem Profile.mixed (a : Profile P X ν B) (hij : i ≠ j) (hik : i ≠ k)
    (L M : StrongDual ℝ E) :
    cov[⇑(L.comp (X i - X j)), ⇑(M.comp (X i - X k)); P] =
      cov[⇑L, ⇑M; ν] + if j = k then cov[⇑L, ⇑M; ν] else 0 := by
  have mem (F : StrongDual ℝ E) (m : ι) := IsGaussian.memLp_dual P (F.comp (X m)) 2 (by simp)
  have diff (F : StrongDual ℝ E) (m : ι) :
      ⇑(F.comp (X i - X m)) = ⇑(F.comp (X i)) - ⇑(F.comp (X m)) := by
    funext x
    simp
  rw [diff, diff, covariance_sub_sub (mem L i) (mem L j) (mem M i) (mem M k)]
  simp only [a.cov, ite_true, ite_eq_right hik, ite_eq_right hij.symm]
  ring

theorem Profile.variance (a : Profile P X ν B) (hij : i ≠ j) (L : StrongDual ℝ E) :
    Var[⇑(L.comp (X i - X j)); P] = Var[⇑L; ν] + Var[⇑L; ν] := by
  simpa only [ite_true, covariance_self L.continuous.aemeasurable,
    covariance_self (L.comp (X i - X j)).continuous.aemeasurable] using a.mixed hij hij L L

/-- Difference of two independent copies. -/
def pair (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E × E →L[ℝ] E :=
  ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E

/-- Differences to two independent neighbors from the same center. -/
def triple (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E × E × E →L[ℝ] E × E :=
  let A := ContinuousLinearMap.fst ℝ E (E × E)
  let BC := ContinuousLinearMap.snd ℝ E (E × E)
  (A - (ContinuousLinearMap.fst ℝ E E).comp BC).prod
    (A - (ContinuousLinearMap.snd ℝ E E).comp BC)

variable [CompleteSpace E] [SecondCountableTopology E] [IsGaussian ν]

theorem Profile.pair_law (a : Profile P X ν B) (hij : i ≠ j) :
    P.map (X i - X j) = (ν.prod ν).map (pair E) := by
  apply map_eq
  · intro L
    rw [a.centered]
    let F := L.comp (pair E)
    change 0 = ∫ x, F x ∂ν.prod ν
    rw [integral_continuousLinearMap_prod' (L := F)
      (IsGaussian.integrable_dual _ _) (IsGaussian.integrable_dual _ _)]
    change 0 = (∫ x, L (x - 0) ∂ν) + ∫ x, L (0 - x) ∂ν
    simp [integral_neg]
  · intro L
    rw [a.variance hij]
    let F := L.comp (pair E)
    rw [variance_dual_prod' (L := F) (IsGaussian.memLp_dual _ _ _ (by simp))
      (IsGaussian.memLp_dual _ _ _ (by simp))]
    have h1 : F.comp (.inl ℝ E E) = L := by
      ext x
      change L (x - 0) = _
      simp
    have h2 : F.comp (.inr ℝ E E) = -L := by
      ext x
      change L (0 - x) = _
      simp
    rw [h1, h2]
    exact congrArg (fun r => Var[⇑L; ν] + r) variance_neg.symm

/-- The pair of differences has a representation with a single shared
sample and two independent neighbors. -/
theorem Profile.triple_law (a : Profile P X ν B) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    P.map ((X i - X j).prod (X i - X k)) = (ν.prod (ν.prod ν)).map (triple E) := by
  let T := (X i - X j).prod (X i - X k)
  let A := fun L : StrongDual ℝ (E × E) => L.comp (.inl ℝ E E)
  let D := fun L : StrongDual ℝ (E × E) => L.comp (.inr ℝ E E)
  have split (L : StrongDual ℝ (E × E)) (y z : E) : L (y,z) = A L y + D L z := by
    change L (y,z) = L (y,0) + L (0,z)
    rw [← map_add]
    simp
  have hlin (L : StrongDual ℝ (E × E)) : ⇑(L.comp T) =
      ⇑((A L).comp (X i - X j)) + ⇑((D L).comp (X i - X k)) := by
    funext x
    exact split L _ _
  have hprod (L : StrongDual ℝ (E × E)) :
      (L.comp (triple E)).comp (.inl ℝ E (E × E)) = A L + D L ∧
      ((L.comp (triple E)).comp (.inr ℝ E (E × E))).comp (.inl ℝ E E) = -(A L) ∧
      ((L.comp (triple E)).comp (.inr ℝ E (E × E))).comp (.inr ℝ E E) = -(D L) := by
    refine ⟨?_, ?_, ?_⟩
    · ext x
      change L (x - 0, x - 0) = A L x + D L x
      rw [sub_zero, split]
    · ext x
      change L (0 - x, 0 - 0) = -(A L x)
      rw [split, zero_sub, sub_self, map_zero, map_neg, add_zero]
    · ext x
      change L (0 - 0, 0 - x) = -(D L x)
      rw [split, sub_self, zero_sub, map_zero, map_neg, zero_add]
  apply map_eq
  · intro L
    change (∫ x, (L.comp T) x ∂P) = ∫ x, (L.comp (triple E)) x ∂ν.prod (ν.prod ν)
    rw [hlin L]
    simp only [Pi.add_apply]
    rw [integral_add (IsGaussian.integrable_dual _ _) (IsGaussian.integrable_dual _ _),
      integral_continuousLinearMap_prod' (L := L.comp (triple E))
        (IsGaussian.integrable_dual _ _) (IsGaussian.integrable_dual _ _),
      integral_continuousLinearMap_prod' (L := (L.comp (triple E)).comp (.inr ℝ E (E × E)))
        (IsGaussian.integrable_dual _ _) (IsGaussian.integrable_dual _ _),
      (hprod L).1, (hprod L).2.1, (hprod L).2.2]
    change (∫ x, A L ((X i - X j) x) ∂P) + (∫ x, D L ((X i - X k) x) ∂P) =
      (∫ x, A L x + D L x ∂ν) + ((∫ x, -A L x ∂ν) + ∫ x, -D L x ∂ν)
    rw [a.centered, a.centered, integral_add (IsGaussian.integrable_dual _ _)
      (IsGaussian.integrable_dual _ _), integral_neg, integral_neg]
    ring
  · intro L
    change Var[⇑(L.comp T); P] = _
    rw [hlin L, variance_add (IsGaussian.memLp_dual _ _ _ (by simp))
      (IsGaussian.memLp_dual _ _ _ (by simp)), a.variance hij, a.variance hik,
      a.mixed hij hik, ite_eq_right hjk,
      variance_dual_prod' (L := L.comp (triple E)) (IsGaussian.memLp_dual _ _ _ (by simp))
        (IsGaussian.memLp_dual _ _ _ (by simp)),
      variance_dual_prod' (L := (L.comp (triple E)).comp (.inr ℝ E (E × E)))
        (IsGaussian.memLp_dual _ _ _ (by simp)) (IsGaussian.memLp_dual _ _ _ (by simp)),
      (hprod L).1, (hprod L).2.1, (hprod L).2.2]
    change _ = Var[⇑(A L) + ⇑(D L); ν] + (Var[-⇑(A L); ν] + Var[-⇑(D L); ν])
    rw [variance_add (IsGaussian.memLp_dual _ _ _ (by simp))
      (IsGaussian.memLp_dual _ _ _ (by simp)), variance_neg, variance_neg]
    ring

end NonLocalLib.Kernel.GaussianContrasts
