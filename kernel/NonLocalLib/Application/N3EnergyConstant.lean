module

public import NonLocalLib.Application.N3EnergyFlat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · What constant spatial solutions imply

Tao, Tian and Du (2017), pp. 289–291. The ordinary
equation beyond the reflected layer makes every constant
solution impose zero forcing in the interior. For zero
forcing, sampling near the right endpoint and using the
unit second moment forces this constant itself to be zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ x c : ℝ} {v f : ℝ → ℝ} {k : ℝ → ℝ≥0}

theorem constant_integral (p : Radial k δ) (eq : MixedEquation δ k v f J)
    (h : ∀ t ∈ J, v t = c) (zero : ∀ y ∈ Icc 1 (1+δ), v y = 0)
    (hx : x ∈ J) (hd : δ ≤ x) :
    Integrable (fun s => if 1 ≤ x+s then c else 0) (increments k) ∧
      (∫ s, if 1 ≤ x+s then c else 0 ∂increments k) = f x := by
  have he := eq.to_increments p Ioo_subset_Ico_self
  have e : (fun s => jump v x s + correction f x s) =ᵐ[increments k]
      fun s => if 1 ≤ x+s then c else 0 := by
    filter_upwards [p.horizon.range,p.avoid x] with s hs hne
    have h₁ := hs.2.trans hd
    have h₂ : x-s ∈ J :=
      ⟨sub_pos.mpr (lt_of_le_of_ne h₁ hne), (sub_le_self _ hs.1).trans_lt hx.2⟩
    simp only [jump,correction,ite_eq_left h₁,h x hx,h (x-s) h₂,sub_self,add_zero]
    split
    next h₃ => rw [zero _ ⟨h₃,add_le_add hx.2.le hs.2⟩,sub_zero]
    next h₃ => rw [h _ ⟨add_pos_of_pos_of_nonneg hx.1 hs.1,lt_of_not_ge h₃⟩,sub_self]
  exact ⟨(he.finite x hx).congr e,(integral_congr_ae e).symm.trans (he.body x hx)⟩

theorem constant_interior (p : Radial k δ) (eq : MixedEquation δ k v f J)
    (h : ∀ t ∈ J, v t = c) (zero : ∀ y ∈ Icc 1 (1+δ), v y = 0)
    (hx : x ∈ J) (hd : δ ≤ x) (hr : x+δ < 1) : f x = 0 := by
  rw [← (constant_integral p eq h zero hx hd).2]
  apply integral_eq_zero_of_ae
  filter_upwards [p.horizon.range] with s hs
  exact ite_eq_right (not_le.mpr (lt_of_le_of_lt (add_le_add_right hs.2 x) hr))

theorem constant_zero (p : Radial k δ) (eq : MixedEquation δ k v f J)
    (h : ∀ t ∈ J, v t = c) (zero : ∀ y ∈ Icc 1 (1+δ), v y = 0)
    (hf : ∀ t ∈ J, f t = 0) (hd : δ ≤ 1/2) : c = 0 := by
  by_contra hn
  have tail (x : ℝ) (hx : x ∈ J) (he : δ ≤ x) :
      ∀ᵐ s ∂increments k, x+s < 1 := by
    obtain ⟨hi,hv⟩ := constant_integral p eq h zero hx he
    rw [hf _ hx] at hv
    let m (s : ℝ) := if 1 ≤ x+s then c else 0
    have h0 : (∫ s, c*m s ∂increments k) = 0 := by
      rw [integral_const_mul,show (∫ s, m s ∂increments k) = 0 from hv,mul_zero]
    have hpos : 0 ≤ᵐ[increments k] (fun s => c*m s) := by
      filter_upwards with s
      change 0 ≤ c*m s
      unfold m
      split
      · exact mul_self_nonneg c
      · simp
    have hz := (integral_eq_zero_iff_of_nonneg_ae hpos (hi.const_mul c)).mp h0
    filter_upwards [hz] with s hs
    by_contra! h'
    change c * (if 1 ≤ x+s then c else 0) = 0 at hs
    rw [ite_eq_left h'] at hs
    exact mul_ne_zero hn hn hs
  have a (n : ℕ) : ∀ᵐ s ∂increments k, 1-1/((n:ℝ)+2)+s < 1 := by
    have hp : 0 < 1/((n:ℝ)+2) := by positivity
    have le : 1/((n:ℝ)+2) ≤ 1/2 := by
      gcongr; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact tail _ ⟨by linarith,by linarith⟩ (by linarith)
  have h0 : (∫ s, s^2 ∂increments k) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_all_iff.mpr a,p.horizon.range] with s hs hr
    change s^2 = 0
    rcases hr.1.eq_or_lt with he | he
    · rw [← he];norm_num
    obtain ⟨n,hn'⟩ := exists_nat_gt (1/s)
    have h1 : 1/((n:ℝ)+2) < s := by
      have ht : 1/s < (n:ℝ)+2 := by linarith
      rw [div_lt_iff₀ he] at ht
      rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+2),mul_comm]
      exact ht
    linarith [hs n]
  exact zero_ne_one (h0.symm.trans p.horizon.unit)

#print axioms constant_zero

end NonLocalLib.Application.N3.Mixed
