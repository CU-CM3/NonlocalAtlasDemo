module
public import NonLocalLib.Application.P19TraceCarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The finitely many normalized pairwise sums control the norm of a jump
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

def jumpForm (y n : Body d) : Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun p q : Body d => (⟪y,p⟫ * ⟪n,q⟫ + ⟪y,q⟫ * ⟪n,p⟫) / 2)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [real_inner_smul_right,smul_eq_mul]; ring)
    (by intros; simp only [inner_add_right]; ring)
    (by intros; simp only [real_inner_smul_right,smul_eq_mul]; ring)

theorem jump_form_self (y n e : Body d) :
    jumpForm y n e e = ⟪y,e⟫ * ⟪n,e⟫ := by
  rw [jumpForm,LinearMap.mk₂_apply]
  ring

theorem jump_form_symm (y n p q : Body d) :
    jumpForm y n p q = jumpForm y n q p := by
  rw [jumpForm,LinearMap.mk₂_apply,LinearMap.mk₂_apply,add_comm]

theorem tensor_zero_unit (T : Body d →ₗ[ℝ] Body d →ₗ[ℝ] ℝ)
    (hs : ∀ p q, T p q = T q p)
    (B : Module.Basis (Fin d) ℝ (Body d))
    (h : ∀ i j, B i+B j ≠ 0 → T (unitRay (B i+B j)) (unitRay (B i+B j)) = 0) : T = 0 := by
  apply tensor_zero _ hs B
  intro i j hn
  have hh := h i j hn
  rw [unitRay,LinearMap.map_smul₂,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (inv_ne_zero (norm_ne_zero_iff.mpr hn)))).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hn))

def samples (B : Module.Basis (Fin d) ℝ (Body d)) (y n : Body d) :=
  ∑ i, ∑ j, |⟪y,unitRay (B i+B j)⟫ * ⟪n,unitRay (B i+B j)⟫|

theorem samples_pos (B : Module.Basis (Fin d) ℝ (Body d)) (y n : Body d)
    (hy : ‖y‖ = 1) (hn : ‖n‖ = 1) : 0 < samples B y n := by
  have hh : 0 ≤ samples B y n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply lt_of_le_of_ne hh
  intro hz
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)).mp hz.symm
  have hf : jumpForm y n = 0 := by
    apply tensor_zero_unit _ (jump_form_symm y n) B
    intro i j _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp
      (he i (Finset.mem_univ _)) j (Finset.mem_univ _)
    rw [jump_form_self]
    exact abs_eq_zero.mp hi
  have hp : jumpForm y n y n = 0 := by rw [hf]; rfl
  rw [jumpForm,LinearMap.mk₂_apply,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,hy,hn,real_inner_comm n y] at hp
  nlinarith [sq_nonneg ⟪y,n⟫]

theorem positive_min_pair {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (f : E → E → ℝ) (hc : Continuous (fun p : E × E => f p.1 p.2))
    (hp : ∀ y n, ‖y‖ = 1 → ‖n‖ = 1 → 0 < f y n)
    (a : E) (ha : ‖a‖ = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ y n : E, ‖y‖ = 1 → ‖n‖ = 1 → C ≤ f y n := by
  let S := sphere (0:E) 1
  have hk : IsCompact S := isCompact_sphere _ _
  have hu (x : E) : x ∈ S ↔ ‖x‖ = 1 := by simp [S]
  have hx := (hu a).mpr ha
  have hz : (a,a) ∈ S ×ˢ S := ⟨hx,hx⟩
  obtain ⟨p,h,hm⟩ := (hk.prod hk).exists_isMinOn ⟨(a,a),hz⟩ hc.continuousOn
  have hf := hp p.1 p.2 ((hu p.1).mp h.1) ((hu p.2).mp h.2)
  refine ⟨f p.1 p.2,hf,fun y n hy hn => ?_⟩
  exact hm (show (y,n) ∈ S ×ˢ S from ⟨(hu y).mpr hy,(hu n).mpr hn⟩)

theorem samples_min [NeZero d] (B : Module.Basis (Fin d) ℝ (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y n : Body d, ‖y‖ = 1 → ‖n‖ = 1 → C ≤ samples B y n := by
  apply positive_min_pair (samples B) _ (samples_pos B) (axes d 0) ((axes d).norm_eq_one 0)
  unfold samples
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    ((continuous_fst.inner continuous_const).mul (continuous_snd.inner continuous_const)).abs

theorem samples_scale (B : Module.Basis (Fin d) ℝ (Body d)) (y n : Body d) :
    samples B (unitRay y) n = ‖y‖⁻¹ * samples B y n := by
  simp only [samples,unitRay,real_inner_smul_left,mul_assoc,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),Finset.mul_sum]

theorem samples_lower [NeZero d] (B : Module.Basis (Fin d) ℝ (Body d)) :
    ∃ C : ℝ, 0 < C ∧ ∀ y n : Body d, ‖n‖ = 1 → ‖y‖ ≤ C * samples B y n := by
  obtain ⟨C,hf,hm⟩ := samples_min B
  refine ⟨C⁻¹,inv_pos.mpr hf,fun y n hn => ?_⟩
  by_cases hy : y = 0
  · simp [hy,samples]
  have hq := hm _ n (normalized_norm hy) hn
  rw [samples_scale] at hq
  exact (le_inv_mul_iff₀ hf).mpr (by
    rw [mul_comm]
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hy)).mp hq)

#print axioms positive_min_pair
#print axioms samples_min
#print axioms samples_scale
#print axioms jump_form_self
#print axioms jump_form_symm
#print axioms tensor_zero_unit
#print axioms samples_pos
#print axioms samples_lower

end NonLocalLib.Application.P19.BoundedDeformation
