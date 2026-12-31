module
public import NonLocalLib.Application.P2Isotropy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2, a fixed bond with two different responses

Equations (36), (39) and (40) describe the inputs to a constitutive law.
The first example uses the fluid of (83), (101). The second is an
explicit angle-sensitive example within the state formalism, with no
claim that it is an energy derivative or a particular material in P2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P2Isotropy
open NonLocalLib.Kernel.EdgeKernel MeasureTheory
open scoped RealInnerProductSpace

def configuration (y : Vec3 → Vec3) (x ξ : Vec3) := y (x+ξ) - y x

def response {A : Type*} (law : (Vec3 → Vec3) → A → Vec3 → Vec3)
    (a : A) (y : Vec3 → Vec3) (x : Vec3) :=
  law (configuration y x) a

theorem configuration_zero_iff {y : Vec3 → Vec3} (hy : Function.Injective y)
    (x ξ : Vec3) : configuration y x ξ = 0 ↔ ξ = 0 := by
  rw [configuration,sub_eq_zero,hy.eq_iff]
  simp

theorem translation {A : Type*} (law : (Vec3 → Vec3) → A → Vec3 → Vec3)
    (a : A) (y : Vec3 → Vec3) (x t : Vec3) :
    response law a (fun z => y z + t) x = response law a y x := by
  have he : configuration (fun z => y z + t) x = configuration y x := by
    funext ξ
    simp [configuration]
  rw [response,he,response]

-- claim: P2-result-1@1
/-- Increasing the weighted extension on a set of positive volume
changes the force vector on an unchanged noncollapsed bond. -/
theorem fluid_vector {δ k : ℝ} {w : ℝ → ℝ} {y z : Vec3 → Vec3} {x ξ : Vec3}
    (hk : 0 < k) (hm : 0 < mass δ w) (hξ : 0 < w ‖ξ‖ * ‖ξ‖)
    (hfix : configuration y x ξ = configuration z x ξ) (hy : Function.Injective y)
    (hY : Integrable (contribution w (configuration y x)) (bonds δ))
    (hZ : Integrable (contribution w (configuration z x)) (bonds δ))
    (h : ∀ᵐ u ∂bonds δ, contribution w (configuration y x) u ≤
      contribution w (configuration z x) u)
    (hpos : 0 < bonds δ (Function.support (contribution w (configuration z x) -
      contribution w (configuration y x)))) :
    force δ k 0 w (configuration y x) ξ ≠ force δ k 0 w (configuration z x) ξ := by
  have hd := (collective hk hm hξ hfix hY hZ h hpos).2
  have hn : ξ ≠ 0 := by intro he; simp [he] at hξ
  have hv := mt (configuration_zero_iff hy x ξ).mp hn
  have hu := smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hv
  rw [force,force,← hfix]
  exact fun he => hd.ne (smul_left_injective ℝ hu he)

def shear (a b z : Vec3) := z + ⟪z,b⟫ • a

theorem shear_inverse {a b : Vec3} (hab : ⟪a,b⟫ = 0) :
    Function.LeftInverse (fun z => z - ⟪z,b⟫ • a) (shear a b) := by
  intro z
  simp [shear,inner_add_left,real_inner_smul_left,hab]

def angleLaw (a b : Vec3) (Y : Vec3 → Vec3) (_ : Unit) (ξ : Vec3) :=
  (⟪Y a,Y b⟫ / (‖Y a‖ * ‖Y b‖)) • Y ξ

theorem angle_rigid (a b : Vec3) (Y : Vec3 → Vec3) (Q : Vec3 ≃ₗᵢ[ℝ] Vec3) :
    angleLaw a b (Q ∘ Y) () = Q ∘ angleLaw a b Y () := by
  funext ξ
  simp [angleLaw,Q.inner_map_map]

-- claim: P2-result-1@1
/-- A shear fixes the first bond but changes the angle with a second
bond. Both reference vectors may be chosen in any ball of positive
radius. The shear is injective on the entire body. -/
theorem shear_vector {a b : Vec3} (ha : a ≠ 0) (hb : b ≠ 0) (hab : ⟪a,b⟫ = 0) :
    Function.Injective (shear a b) ∧
    configuration id 0 a = configuration (shear a b) 0 a ∧
    response (angleLaw a b) () id 0 a ≠ response (angleLaw a b) () (shear a b) 0 a := by
  have hi := (shear_inverse hab).injective
  have hf : configuration (shear a b) 0 a = a := by simp [configuration,shear,hab]
  have ht : configuration (shear a b) 0 b ≠ 0 := mt (configuration_zero_iff hi 0 b).mp hb
  have hba : ⟪a,configuration (shear a b) 0 b⟫ ≠ 0 := by
    simp [configuration,shear,inner_add_right,real_inner_smul_right,
      hab,ha,hb]
  have hn := div_ne_zero hba (mul_ne_zero (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr ht))
  refine ⟨hi,by simp [configuration,shear,hab],?_⟩
  have h₀ : response (angleLaw a b) () id 0 a = 0 := by
    simp [response,configuration,angleLaw,hab]
  rw [h₀,response,angleLaw,hf]
  exact (smul_ne_zero hn ha).symm

#print axioms configuration_zero_iff
#print axioms translation
#print axioms fluid_vector
#print axioms shear_inverse
#print axioms angle_rigid
#print axioms shear_vector

end NonLocalLib.Application.P2Isotropy
