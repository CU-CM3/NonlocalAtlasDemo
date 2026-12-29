module
public import NonLocalLib.Application.P19CohesiveScale
public import NonLocalLib.Application.P19TestRegion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The profile derivative and the signed square-root scaling
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.IntegralGeometry
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Application.P19Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {d k : ℕ} {D U O : Set (Body d)} {w u : Body d → Body d}
variable {q e : Body d} {W f : ℝ → ℝ} {K a β M ε : ℝ} {δ : ℕ → ℝ}
open NonLocalLib.Application.P19.BoundedDeformation NonLocalLib.Application.P19
open NonLocalLib.Application.P18P19.BondFlow NonLocalLib.Kernel.Trajectory
variable {x u₀ v₀ : SliceField U (Body d)} {ρ T B C : ℝ} {load dload y : ℝ → SliceField U (Body d)}
variable {l : Radial} {p : Profile} {g : ℕ → Radial} {X V : ℕ → ℝ → SliceField U (Body d)}
open NonLocalLib.Kernel.BondPassage
variable {ξ : Body d} {L : Body d → ℝ} {μ : Measure (Body d)}
    {φ : Body d → Body d} {df : ℝ → ℝ}
variable {z : ℕ → SliceField U (Body d)} {t : ℝ}

theorem profile_coefficient (H : Law f df a β) (hp : ∀ r, p.value r = f (r^2)) (r : ℝ) :
    p.d r = df (r^2) * (2*r) := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa only [Pi.pow_def,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] using
      (hasDerivAt_id' r).pow 2
  have h' := (H.derivative _ (sq_nonneg r)).comp_hasDerivAt (h := fun x : ℝ => x^2) r h
    (.of_forall fun _ => sq_nonneg _)
  have he := p.derivative r
  rw [show p.value = f ∘ (fun x => x^2) from funext hp] at he
  exact he.unique h'

theorem offset_signed (dim : 2 ≤ d) (l : Radial) (hq : ‖q‖ = 1) (y : Pair d) (hy : y.1 ≠ 0)
    (v : SliceField U (Body d)) :
    (Cohesive.bonds dim l).strain v (l.ε • y.1,y.2) =
      Real.sqrt (l.ε * radius y.1) *
        NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) l.ε (zeroOutside v) y := by
  have e : Cohesive.direction (l.ε • y.1) = direction q y.1 := by
    rw [Cohesive.direction,norm_smul,Real.norm_of_nonneg l.radius.le,smul_smul,
      mul_inv_rev,mul_assoc,inv_mul_cancel₀ l.radius.ne',mul_one,direction,ite_eq_right hy]
  change ⟪Cohesive.direction (l.ε • y.1),zeroOutside v (y.2+l.ε • y.1)-zeroOutside v y.2⟫ /
    Real.sqrt ‖l.ε • y.1‖ = _
  rw [e,real_inner_comm,norm_smul,Real.norm_of_nonneg l.radius.le,
    NonLocalLib.Kernel.BondPassage.chord,longitudinal_increment,radius,ite_eq_right hy]
  have hs := mul_pos l.radius (norm_pos_iff.mpr hy)
  have ht := Real.sqrt_pos.mpr hs
  rw [div_eq_iff ht.ne',mul_assoc,mul_left_comm,Real.mul_self_sqrt hs.le,
    div_mul_cancel₀ _ hs.ne']

theorem offset_product (dim : 2 ≤ d) (H : Law f df a β) (hp : ∀ r, p.value r = f (r^2))
    (l : Radial) (hq : ‖q‖ = 1) (y : Pair d) (hy : y.1 ≠ 0)
    (u v : SliceField U (Body d)) :
    p.d ((Cohesive.bonds dim l).strain u (l.ε • y.1,y.2)) *
      (Cohesive.bonds dim l).strain v (l.ε • y.1,y.2) / (l.ε * radius y.1) =
      forceAt (longitudinal hq) df l.ε (zeroOutside u) y *
      NonLocalLib.Kernel.BondPassage.chord (longitudinal hq) l.ε (zeroOutside v) y := by
  have ht := mul_pos l.radius (radius_pos y.1)
  rw [profile_coefficient H hp,offset_signed dim l hq y hy,offset_signed dim l hq y hy,
    mul_pow,Real.sq_sqrt ht.le,forceAt,stress]
  rw [div_eq_iff ht.ne']
  generalize l.ε * radius y.1 = r at *
  ring_nf
  rw [Real.sq_sqrt ht.le]
  ring

#print axioms profile_coefficient
#print axioms offset_signed
#print axioms offset_product

end NonLocalLib.Application.P19.IntegralGeometry
