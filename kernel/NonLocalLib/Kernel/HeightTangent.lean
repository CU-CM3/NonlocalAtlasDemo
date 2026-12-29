module
public import NonLocalLib.Kernel.HeightExtension
public import NonLocalLib.Kernel.RecoveryOnSet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A tangent unit normal transverse to the generating lines at graph differentiability points
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}

variable {g : Screen e → ℝ} {a b c s t M : ℝ} {y z : Screen e}

def levelGraph (e : E) (g : Screen e → ℝ) : Set E :=
  range fun z => point e z (g z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem graph_height (he : ‖e‖ = 1) (hx : point e z t ∈ levelGraph e g) : t = g z := by
  obtain ⟨u,hu⟩ := hx
  have hh := congrArg (screenMap e) hu
  rw [screen_point,screen_point] at hh
  subst u
  have ht := congrArg (fun x => ⟪e,x⟫) hu
  simpa only [height he] using ht.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem level_control (he : ‖e‖ = 1) {C : ℝ≥0} (hg : LipschitzWith C g) :
    graphControl (levelGraph e g) e (1+C) := by
  intro z y t u hx hy
  rw [graph_height he hx,graph_height he hy,dist_eq_norm,point,point,add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  rw [← sub_smul,norm_smul,he,mul_one,← dist_eq_norm,← dist_eq_norm,add_mul,one_mul]
  exact add_le_add le_rfl (hg.dist_le_mul y z)

omit [MeasurableSpace E] [BorelSpace E] in
theorem level_flat (he : ‖e‖ = 1) (hg : DifferentiableAt ℝ g z) :
    ∃ n : E, ‖n‖ = 1 ∧ 0 < ⟪n,e⟫ ∧ flatAt (levelGraph e g) (point e z (g z)) n := by
  let p := innerSL ℝ e - (fderiv ℝ g z).comp (screenMap e)
  let n := (InnerProductSpace.toDual ℝ E).symm p
  have hn (y : E) : ⟪n,y⟫ = ⟪e,y⟫ - fderiv ℝ g z (screenMap e y) :=
    InnerProductSpace.toDual_symm_apply
  have he' : screenMap e e = 0 := by simpa [point] using screen_point e 0 1
  have hne : ⟪n,e⟫ = 1 := by rw [hn,he',map_zero,sub_zero,real_inner_self_eq_norm_sq,he,one_pow]
  have ht : 0 < ‖n‖ := norm_pos_iff.mpr (fun hh => by simp [hh] at hne)
  refine ⟨‖n‖⁻¹ • n,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ ht.ne'],by rw [real_inner_smul_left,hne]; positivity,?_⟩
  intro δ hδ
  obtain ⟨ρ,hρ,hb⟩ := Metric.mem_nhds_iff.mp
    (hg.hasFDerivAt.isLittleO.bound (mul_pos ht hδ))
  refine ⟨ρ,hρ,?_⟩
  rintro _ ⟨y,rfl⟩ hy
  have hd := (ℝ ∙ e)ᗮ.norm_orthogonalProjectionOnto_apply_le
    (point e y (g y) - point e z (g z))
  change ‖screenMap e _‖ ≤ _ at hd
  rw [map_sub,screen_point,screen_point,← dist_eq_norm,← dist_eq_norm] at hd
  have hv := hb (mem_ball.mpr (hd.trans_lt hy))
  change ‖g y-g z-fderiv ℝ g z (y-z)‖ ≤ ‖n‖ * δ * ‖y-z‖ at hv
  rw [Real.norm_eq_abs,← dist_eq_norm] at hv
  rw [real_inner_smul_left,hn,inner_sub_right,height he,height he,map_sub,screen_point,screen_point,
    abs_mul,abs_inv,abs_of_pos ht,inv_mul_le_iff₀ ht]
  exact (hv.trans (mul_le_mul_of_nonneg_left hd (by positivity))).trans_eq (by ring)

#print axioms graph_height
#print axioms level_control
#print axioms level_flat

end NonLocalLib.Kernel.Slicing
