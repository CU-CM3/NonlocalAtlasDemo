module

public import NonLocalLib.Application.F10Density
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F10 · Ordered zero-flux modes in the weak formulation

Work directly with the compact Gram map of the energy graph. For a
positive Gram eigenvalue μ the PDE eigenvalue is (c/2)(1/μ − 1).
The interior orthogonality test is phrased with zero-extended L² data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Modes

open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5
open NonLocalLib.Application.F10Graph NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Density
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s c : ℝ}

local notation "R" => Space n
local notation "X" => Lp ℝ 2 (volume : Measure R)

omit [NeZero n] in
theorem pairing (u v : space Ω s) :
    ⟪u,v⟫ = ⟪state Ω s u,state Ω s v⟫ + ⟪field Ω s u,field Ω s v⟫ :=
  WithLp.prod_inner_apply u.val v.val

omit [NeZero n] in
theorem mode {u : space Ω s} {a : ℝ} (ha : 0 < a)
    (he : ∀ v, ⟪state Ω s u,state Ω s v⟫ = a*⟪u,v⟫) (v : space Ω s) :
    form Ω s c u v = c/2 * (a⁻¹-1) * ⟪state Ω s u,state Ω s v⟫ := by
  change c/2 * ⟪field Ω s u,field Ω s v⟫ = _
  have h := he v
  rw [pairing] at h
  have heq : ⟪field Ω s u,field Ω s v⟫ = (a⁻¹-1)*⟪state Ω s u,state Ω s v⟫ := by
    field_simp
    linarith
  rw [heq,mul_assoc]

omit [NeZero n] in
theorem constant_of_zero (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hp : 0 < volume.real Ω) (hc : 0 < c)
    {one : space Ω s} (h1 : represents Ω s one.val (fun _ => 1))
    (u : space Ω s) (h : form Ω s c u u = 0) :
    u = mean Ω s one u • one := by
  obtain ⟨m,hm,hco⟩ := coercivity hs ho hb hp h1 hc
  let z := u - mean Ω s one u • one
  have hz : mean Ω s one z = 0 := by
    rw [show z = _ from rfl,map_sub,map_smul,smul_eq_mul,mean_one ho hp h1,mul_one,sub_self]
  have e : form Ω s c z z = 0 := by
    change c/2 * ⟪field Ω s z,field Ω s z⟫ = 0
    unfold z
    rw [map_sub,map_smul,constant_field h1,smul_zero,sub_zero]
    exact h
  have H := hco z hz
  have H : ‖z‖ ^ 2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_zero,← e]
    exact H
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm H (sq_nonneg _))))


omit [NeZero n] in
theorem first (hs : 0 < s) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) (hp : 0 < volume.real Ω) (hc : 0 < c)
    {u : ℕ → space Ω s} {l : ℕ → ℝ} (hl : Monotone l) (hn : ∀ i, 0 ≤ l i)
    (hnz : ∀ i, state Ω s (u i) ≠ 0)
    (he : ∀ i v, form Ω s c (u i) v = l i * ⟪state Ω s (u i),state Ω s v⟫)
    (hort : ⟪state Ω s (u 0),state Ω s (u 1)⟫ = 0)
    (hd : ∀ w : X, Supported Ω w → (∀ i, ⟪state Ω s (u i),w⟫ = 0) → w = 0) :
    l 0 = 0 ∧ 0 < l 1 := by
  obtain ⟨one,h1⟩ := constant s ho hb.measure_lt_top.ne
  have h1ne : state Ω s one ≠ 0 := by
    intro hz
    have h := mean_one ho hp h1
    change (volume.real Ω)⁻¹ * ⟪state Ω s one,state Ω s one⟫ = 1 at h
    simp [hz] at h
  have zero : l 0 = 0 := by
    by_contra hne
    apply h1ne
    apply hd
    · filter_upwards [h1.2.1] with x hx
      intro h
      exact hx.trans (indicator_of_notMem h _)
    intro i
    have hi : 0 < l i := (lt_of_le_of_ne (hn 0) (Ne.symm hne)).trans_le (hl (Nat.zero_le i))
    apply (mul_eq_zero.mp _).resolve_left hi.ne'
    rw [← he]
    change c/2 * ⟪field Ω s (u i),field Ω s one⟫ = 0
    rw [constant_field h1,inner_zero_right,mul_zero]
  refine ⟨zero,lt_of_le_of_ne (hn 1) (fun e => ?_)⟩
  have H (i : ℕ) (hz : l i = 0) : state Ω s (u i) =
      mean Ω s one (u i) • state Ω s one := by
    have e' := congrArg (state Ω s) (constant_of_zero hs ho hb hp hc h1 (u i)
      (by rw [he,hz,zero_mul]))
    exact e'.trans (map_smul _ _ _)
  have H' (i : ℕ) (hz : l i = 0) : mean Ω s one (u i) ≠ 0 := by
    intro h
    apply hnz i
    rw [H i hz,h,zero_smul]
  rw [H 0 zero,H 1 e.symm,real_inner_smul_left,real_inner_smul_right] at hort
  exact h1ne (inner_self_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp hort).resolve_left (H' 0 zero))).resolve_left (H' 1 e.symm)))

theorem modes (hs : 0 < s) (h1 : s < 1) (hc : 0 < c) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (l : ℕ → ℝ) (u : ℕ → space Ω s),
      l 0 = 0 ∧ 0 < l 1 ∧ Monotone l ∧ (∀ i, 0 ≤ l i) ∧
      (∀ i, state Ω s (u i) ≠ 0) ∧
      (∀ i v, form Ω s c (u i) v = l i * ⟪state Ω s (u i),state Ω s v⟫) ∧
      (∀ i j, i ≠ j → ⟪state Ω s (u i),state Ω s (u j)⟫ = 0) ∧
      (∀ w : X, Supported Ω w → (∀ i, ⟪state Ω s (u i),w⟫ = 0) → w = 0) := by
  have hp := ho.measure_pos volume hne
  have hm := ho.measurableSet
  have hr : 0 < volume.real Ω := ENNReal.toReal_pos hp.ne' hb.measure_lt_top.ne
  let _ : CompleteSpace (space Ω s) := (closed hm hp s).completeSpace_coe
  obtain ⟨ι,μ,U,hU,hμ,he,hd,hf⟩ := F10Spectral.family (state Ω s)
    (F10Compact.compact hs hm hb hr)
  have sep (w : X) (hw : Supported Ω w) (h : ∀ i, ⟪state Ω s (U i),w⟫ = 0) :
      w = 0 := dense hs h1 hm hb hw (hd w h)
  have hi : Infinite ι := F10Density.infinite ho hp hb _ sep
  obtain ⟨p,hm'⟩ := F10Spectral.sort μ hμ hf
  let u (i : ℕ) := U (p i)
  let l (i : ℕ) := c/2 * ((μ (p i))⁻¹-1)
  have hd' (w : X) (hw : Supported Ω w) (h : ∀ i, ⟪state Ω s (u i),w⟫ = 0) :
      w = 0 := by
    apply sep w hw
    intro j
    obtain ⟨i,rfl⟩ := p.surjective j
    exact h i
  have ho' (i j : ℕ) (h : i ≠ j) : ⟪state Ω s (u i),state Ω s (u j)⟫ = 0 := by
    unfold u
    rw [he,hU.inner_eq_zero (p.injective.ne h),mul_zero]
  have norm (i : ℕ) : ‖state Ω s (u i)‖^2 = μ (p i) := by
    unfold u
    rw [← real_inner_self_eq_norm_sq,he,real_inner_self_eq_norm_sq,hU.norm_eq_one,one_pow,mul_one]
  have hnz (i : ℕ) : state Ω s (u i) ≠ 0 := by
    intro eq
    have h := norm i
    rw [eq,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h
    exact (hμ _).ne h
  have hn (i : ℕ) : 0 ≤ l i := by
    have h := F10Graph.norm_eq (u i)
    rw [norm,show ‖u i‖ = 1 from hU.norm_eq_one _,one_pow] at h
    have hle : μ (p i) ≤ 1 := by linarith [sq_nonneg (‖field Ω s (u i)‖)]
    have e := (inv_le_inv₀ one_pos (hμ (p i))).mpr hle
    rw [inv_one] at e
    exact mul_nonneg (by positivity) (sub_nonneg.mpr e)
  have hl : Monotone l := fun i j hij => mul_le_mul_of_nonneg_left
    (sub_le_sub ((inv_le_inv₀ (hμ _) (hμ _)).mpr (hm' hij)) le_rfl) (by positivity)
  have he' (i : ℕ) (v : space Ω s) :
      form Ω s c (u i) v = l i * ⟪state Ω s (u i),state Ω s v⟫ :=
    mode (hμ _) (he _) v
  have h := first hs hm hb hr hc hl hn hnz he' (ho' 0 1 (by norm_num)) hd'
  exact ⟨l,u,h.1,h.2,hl,hn,hnz,he',ho',hd'⟩

#print axioms modes

end NonLocalLib.Application.F10Modes
