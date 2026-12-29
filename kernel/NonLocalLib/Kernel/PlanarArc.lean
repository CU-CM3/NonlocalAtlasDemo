module
public import NonLocalLib.Kernel.HeightExtension
public import NonLocalLib.Kernel.BandMass
public import NonLocalLib.Kernel.CosineMoments
public import NonLocalLib.Kernel.SliceIncidence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A planar set with nearly horizontal secants lies on an injective Lipschitz arc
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

variable {f g u v : E → ℝ} {s t a b K M : ℝ} {y z p : E}

open scoped InnerProductSpace
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem planar_distance (he : ‖e‖ = 1) (z w : Screen e) (t u : ℝ) :
    dist (point e z t) (point e w u) ≤ dist z w + |t-u| := by
  refine (dist_add_add_le z.val (t • e) w.val (u • e)).trans ?_
  rw [dist_eq_norm (t • e),← sub_smul,norm_smul,he,mul_one,Real.norm_eq_abs]
  exact le_rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem secant_arc (hd : finrank ℝ E = 2) (he : ‖e‖ = 1)
    (hh : ∀ y ∈ A, ∀ z ∈ A, |⟪e,z-y⟫| ≤ (1/2:ℝ) * dist z y) :
    ∃ γ : ℝ → E, Function.Injective γ ∧ LipschitzWith 2 γ ∧
      ∀ x ∈ A, ∃ t, |t| ≤ ‖x‖ ∧ γ t = x := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hdim : finrank ℝ ℝ = finrank ℝ (Screen e) := by
    rw [Module.finrank_self]
    have := dim_screen he
    omega
  let I : ℝ ≃ₗᵢ[ℝ] Screen e :=
    (stdOrthonormalBasis ℝ ℝ).equiv (stdOrthonormalBasis ℝ (Screen e)) (finCongr hdim)
  let T := fun t a => point e (I t) a ∈ A
  have ha (t a) (ht : T t a) (s b) (hs : T s b) (hab : a < b) :
      b-a ≤ 1 * dist t s := by
    have h := hh _ ht _ hs
    have h' := planar_distance he (I s) (I t) b a
    rw [inner_sub_right,height he,height he,abs_of_pos (sub_pos.mpr hab)] at h
    rw [I.isometry.dist_eq,dist_comm s t,abs_of_pos (sub_pos.mpr hab)] at h'
    linarith
  obtain ⟨G,hG,hT⟩ := extend_height ha
  let γ := fun t => point e (I t) (G t)
  refine ⟨γ,?_,?_,?_⟩
  · intro a b h
    exact I.injective (by simpa only [γ,screen_point] using congrArg (screenMap e) h)
  · apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := hG.dist_le_mul a b
    rw [Real.dist_eq] at h
    norm_num at h
    refine (planar_distance he (I a) (I b) (G a) (G b)).trans ?_
    rw [I.isometry.dist_eq]
    norm_num
    linarith
  intro x hx
  obtain ⟨⟨a,z⟩,rfl⟩ := (frame he).surjective x
  rw [frame_apply] at hx ⊢
  refine ⟨I.symm z,?_,?_⟩
  · rw [← Real.norm_eq_abs, I.symm.norm_map]
    have h' : ‖screenMap e (point e z a)‖ ≤ ‖point e z a‖ :=
      Submodule.norm_orthogonalProjectionOnto_apply_le (ℝ ∙ e)ᗮ (point e z a)
    rwa [screen_point] at h'
  have ht : T (I.symm z) a := by simpa [T] using hx
  simp only [γ,hT _ _ ht,I.apply_symm_apply]

#print axioms planar_distance
#print axioms secant_arc

end NonLocalLib.Kernel.Slicing
