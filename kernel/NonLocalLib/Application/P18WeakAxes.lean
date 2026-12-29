module
public import NonLocalLib.Application.P18Copy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P18 · Recover the full scalar distributional identity from two tested coordinate identities
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.ScalarSections
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19.IntegralGeometry
open NonLocalLib.Application.P19.BoundedDeformation
variable {D J U : Set (Body 2)} {u w : Body 2 → ℝ} {q e x n : Body 2}
variable {M K a β : ℝ} {W f : ℝ → ℝ} {c : ℝ≥0∞}

variable {G N : Body 2 → Body 2} {b φ : Body 2 → ℝ}

theorem weak_axes (hi : IntegrableOn u D) (hg : IntegrableOn G D)
    (hn : Oriented 1 J N) (hb : IntegrableOn b J (surface 1 (Body 2)))
    (hc : ContDiff ℝ 1 φ) (hk : HasCompactSupport φ)
    (h : ∀ i, -(∫ x in D, u x * fderiv ℝ φ x (axes 2 i)) =
      (∫ x in D, ⟪G x,axes 2 i⟫ * φ x) +
      ∫ x in J, b x * ⟪N x,axes 2 i⟫ * φ x ∂surface 1 (Body 2)) (e : Body 2) :
    -(∫ x in D, u x * fderiv ℝ φ x e) = (∫ x in D, ⟪G x,e⟫ * φ x) +
      ∫ x in J, b x * ⟪N x,e⟫ * φ x ∂surface 1 (Body 2) := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hc.continuous
  have hd := hc.continuous_fderiv (by simp)
  obtain ⟨L,hL⟩ := (hk.fderiv ℝ).exists_bound_of_continuous hd
  have ht := Integrable.smul_bdd hi L hd.aestronglyMeasurable (Eventually.of_forall hL)
  have hv := Integrable.bdd_smul hg C hc.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hu := (Integrable.smul_bdd hb 1 hn.normal.aestronglyMeasurable
    (hn.unit_ae.mono fun _ hm => hm.le)).bdd_smul C hc.continuous.aestronglyMeasurable
      (Eventually.of_forall hC)
  let T := ∫ x in D, (u • fderiv ℝ φ) x
  let V := ∫ x in D, (φ • G) x
  let A := ∫ x in J, (φ • (b • N)) x ∂surface 1 (Body 2)
  have ht' (y : Body 2) : T y = ∫ x in D, u x * fderiv ℝ φ x y :=
    ContinuousLinearMap.integral_apply ht y
  have hv' (y : Body 2) : ⟪V,y⟫ = ∫ x in D, ⟪G x,y⟫ * φ x := by
    rw [real_inner_comm]
    dsimp only [V]
    rw [← integral_inner hv]
    apply integral_congr_ae
    filter_upwards with x
    change ⟪y,φ x • G x⟫ = _
    rw [real_inner_smul_right,real_inner_comm,mul_comm]
  have hu' (y : Body 2) :
      ⟪A,y⟫ = ∫ x in J, b x * ⟪N x,y⟫ * φ x ∂surface 1 (Body 2) := by
    rw [real_inner_comm]
    dsimp only [A]
    rw [← integral_inner hu]
    apply integral_congr_ae
    filter_upwards with x
    change ⟪y,φ x • b x • N x⟫ = _
    rw [real_inner_smul_right,real_inner_smul_right,real_inner_comm,mul_comm]
  have he : -T = innerSL ℝ V + innerSL ℝ A := by
    have heq : (-T).toLinearMap = (innerSL ℝ V + innerSL ℝ A).toLinearMap := by
      apply (axes 2).toBasis.ext
      intro i
      change -T (axes 2 i) = ⟪V,axes 2 i⟫ + ⟪A,axes 2 i⟫
      rw [ht',hv',hu']
      exact h i
    exact DFunLike.ext _ _ (fun x => DFunLike.congr_fun heq x)
  rw [← ht',← hv',← hu']
  exact DFunLike.congr_fun he e

#print axioms weak_axes

end NonLocalLib.Application.P18.ScalarSections
