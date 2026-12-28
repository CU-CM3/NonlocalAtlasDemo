module

public import NonLocalLib.Kernel.SliceGriffith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Annihilation of all zero-mean tests determines a constant -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {t : ℝ}

theorem normalized_test (ht : t ∈ Ioo A B) :
    ∃ v : ℝ → ℝ, Continuous v ∧ (∀ x ∉ Ioo A B, v x = 0) ∧
      (∫ x in Ioo A B, v x) = 1 := by
  obtain ⟨q,hq,_⟩ := isolate ∅ isOpen_Ioo ht
  let p (x : ℝ) := q.φ x * q.φ x
  have hc : Continuous p := q.cont.mul q.cont
  have hz (x : ℝ) (hx : x ∉ Ioo A B) : p x = 0 := by simp [p,q.zero hx]
  have hp : 0 < ∫ x in Ioo A B, p x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := t)
      (q.compact.mul_right) (fun x => mul_self_nonneg _) (by simp [p,hq])
  refine ⟨fun x => p x / (∫ y in Ioo A B, p y),hc.div_const _,
    fun x hx => by simp [hz x hx],?_⟩
  rw [integral_div,div_self hp.ne']

theorem constant_of_tests (ht : t ∈ Ioo A B) (hu : IntegrableOn u (Ioo A B))
    (h : ∀ v : ℝ → ℝ, Continuous v → (∀ x ∉ Ioo A B, v x = 0) →
      (∫ x in Ioo A B, v x) = 0 → (∫ x in Ioo A B, u x*v x) = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂volume.restrict (Ioo A B), u x = c := by
  obtain ⟨w,hw,hw₀,hw₁⟩ := normalized_test ht
  let c := ∫ x in Ioo A B, u x*w x
  have hi (v : ℝ → ℝ) (hv : Continuous v) :
      IntegrableOn (fun x => u x*v x) (Ioo A B) :=
    hu.mul_continuousOn_of_subset hv.continuousOn measurableSet_Ioo isCompact_Icc Ioo_subset_Icc_self
  have hj {v : ℝ → ℝ} (hv : Continuous v) : IntegrableOn v (Ioo A B) :=
    (hv.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨c,?_⟩
  have hr : ∀ᵐ x ∂volume, x ∈ Ioo A B → u x-c = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (f := fun x => u x-c) (hu.sub (integrableOn_const measure_Ioo_lt_top.ne)).locallyIntegrableOn
    intro v hv hc hs
    have hz (x : ℝ) (hx : x ∉ Ioo A B) : v x = 0 :=
      by_contra fun hn => hx (hs (subset_closure (show x ∈ Function.support v from hn)))
    let r := ∫ x in Ioo A B, v x
    have hk := h (fun x => v x-r*w x) (hv.continuous.sub (continuous_const.mul hw))
      (fun x hx => by simp [hz x hx,hw₀ x hx]) (by
        rw [integral_sub ((hj hv.continuous)) ((hj hw).const_mul r),
          integral_const_mul,hw₁,mul_one]
        exact sub_self r)
    simp_rw [mul_sub,mul_left_comm (u _) r] at hk
    rw [integral_sub (hi _ hv.continuous) ((hi _ hw).const_mul _),integral_const_mul] at hk
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo A B)
      (fun x hx => by rw [hz x hx,zero_smul])]
    simp_rw [smul_eq_mul,mul_sub,show ∀ x, v x*u x = u x*v x from fun _ => mul_comm _ _]
    rw [integral_sub (hi _ hv.continuous) ((hj hv.continuous).mul_const _),
      integral_mul_const]
    exact hk
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact hr.mono fun x hx hy => sub_eq_zero.mp (hx hy)

#print axioms normalized_test
#print axioms constant_of_tests
end NonLocalLib.Kernel.SliceLimit
