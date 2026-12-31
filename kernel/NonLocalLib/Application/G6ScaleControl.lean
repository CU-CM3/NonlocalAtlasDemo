module

public import NonLocalLib.Application.G6PairEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, control at every resolution from a single interaction scale
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open NonLocalLib.Kernel.BondScale
variable {κ r : ℝ}

/-- Averaging a difference over a common interior cell compares it
with two oscillation integrals. No segment condition is needed here. -/
theorem short_pixel (H : Regular D D κ) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2) (x : E) :
    κ * r ^ finrank ℝ E * increment D u h x ^ 2 ≤
      2 * (oscillation D u r x + oscillation D u r (x+h)) := by
  by_cases hb : x ∈ D ∧ x+h ∈ D
  · let A := tests D r x
    have ht : MeasurableSet A := H.region.inter measurableSet_ball
    have hs : A ⊆ D := inter_subset_left
    have h1 : A ⊆ closedBall x r :=
      fun _ hy => mem_closedBall.mpr ((mem_ball.mp hy.2).le.trans (half_le_self hr.1.le))
    have h2 : A ⊆ closedBall (x+h) r := by
      intro y hy
      apply mem_closedBall.mpr
      refine (dist_triangle y x (x+h)).trans ?_
      rw [dist_self_add_right]
      linarith only [mem_ball.mp hy.2,hh]
    have hf : volume A ≠ ⊤ := tests_finite _ _ _
    have hi := hu.sub_const hf (u x)
    have hj := hu.sub_const hf (u (x+h))
    have hp : (∫ _y in A, (u (x+h) - u x)^2) ≤
        ∫ y in A, 2*((u y - u x)^2+(u y-u (x+h))^2) := by
      refine integral_mono (integrableOn_const hf) ((hi.add hj).const_mul _) (fun y => ?_)
      change (u (x+h) - u x)^2 ≤ 2*((u y-u x)^2+(u y-u (x+h))^2)
      linarith only [sq_nonneg (u y-u x+(u y-u (x+h)))]
    rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add hi hj] at hp
    rw [increment,ite_eq_left hb]
    exact (mul_le_mul_of_nonneg_right (H.thick x hb.1 r hr) (sq_nonneg _)).trans
      (hp.trans (mul_le_mul_of_nonneg_left (add_le_add
        (cell hu H.region ht hb.1 hs h1) (cell hu H.region ht hb.2 hs h2)) (by norm_num)))
  · rw [increment,ite_eq_right hb,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (oscillation_nonneg _ _ _ _)
      (oscillation_nonneg _ _ _ _))

theorem short_shift (H : Regular D D κ) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2) :
    κ * r ^ finrank ℝ E * shift D u h ≤ 4 * scatter D u r := by
  have hi := oscillation_integrable hu H.region r
  have hj := hi.comp_add_right h
  have hb : (∫ x, κ * r ^ finrank ℝ E * increment D u h x ^ 2) ≤
      ∫ x, 2 * (oscillation D u r x + oscillation D u r (x+h)) :=
    integral_mono ((hu.integrable H.region h).const_mul _) ((hi.add hj).const_mul _)
      (short_pixel H hu hr hh)
  rw [integral_const_mul,integral_const_mul,integral_add hi hj,
    integral_add_right_eq_self] at hb
  rw [scatter_eq hu H.region,shift]
  linarith only [hb]

#print axioms short_pixel
#print axioms short_shift

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open NonLocalLib.Kernel.BondScale
variable {κ r : ℝ}
variable {m : ℕ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem increment_mono {D A : Set E} (hs : A ⊆ D) (u : E → ℝ) (k x : E) :
    increment A u k x ^ 2 ≤ increment D u k x ^ 2 := by
  by_cases h : x ∈ A ∧ x+k ∈ A
  · have hd : x ∈ D ∧ x+k ∈ D := ⟨hs h.1,hs h.2⟩
    simp [increment,h,hd]
  rw [increment,ite_eq_right h,zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem along_line (hm : 0 < m) (u : E → ℝ)
    (hx : x ∈ strip D (m • h)) :
    (u (x + m • h) - u x)^2 ≤
      m * ∑ i ∈ Finset.range m, increment D u h (x + i • h)^2 := by
  have hs : segment ℝ x (x + m • h) ⊆ D := by
    rintro _ ⟨a,b,ha,hb,he,rfl⟩
    rw [smul_add,← add_assoc,← add_smul,he,one_smul]
    exact hx b ⟨hb,by linarith⟩
  have hh := chain (convex_segment x (x + m • h)) hm u h x
  rw [increment,ite_eq_left ⟨left_mem_segment ℝ _ _,right_mem_segment ℝ _ _⟩] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun _ _ => increment_mono hs _ _ _) (by positivity))

theorem chain_strip (hd : IsOpen D) (hu : Square u) (hm : 0 < m) (h : E) :
    (∫ x in strip D (m • h), remSq u 0 (m • h) x) ≤ (m:ℝ)^2 * shift D u h := by
  let F (i : ℕ) (x : E) := increment D u h (x+i • h)^2
  have hi (i : ℕ) : Integrable (F i) := (hu.integrable hd.measurableSet h).comp_add_right (i • h)
  have hj : Integrable (fun x => ∑ i ∈ Finset.range m, F i x) :=
    integrable_finsetSum _ fun i _ => hi i
  have he : (∫ x in strip D (m • h), remSq u 0 (m • h) x) ≤
      ∫ x, (m:ℝ) * ∑ i ∈ Finset.range m, F i x := by
    rw [← integral_indicator (open_strip hd _).measurableSet]
    refine integral_mono ((rem_integrable hu.memLp (show MemLp (0 : E → E) 2 volume from MemLp.zero') _).indicator
      (open_strip hd _).measurableSet) (hj.const_mul _) (fun x => ?_)
    by_cases hx : x ∈ strip D (m • h)
    · rw [indicator_of_mem hx]
      simpa only [remSq,Pi.zero_apply,inner_zero_right,sub_zero,F] using along_line hm u hx
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)] at he
  have eq (i : ℕ) : (∫ x, F i x) = shift D u h :=
    integral_add_right_eq_self (fun x => increment D u h x ^ 2) _
  simp_rw [eq] at he
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,sq,mul_assoc] using he

#print axioms increment_mono
#print axioms along_line
#print axioms chain_strip

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open NonLocalLib.Kernel.BondScale
variable {κ r : ℝ}

theorem bound_step (H : Regular D D κ) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2)
    (hB : scatter D u r ≤ B*r^(finrank ℝ E+2)) :
    shift D u h ≤ (4*B/κ)*r^2 := by
  have hp := H.pos
  have hs := hr.1
  apply le_of_mul_le_mul_left _ (mul_pos hp (pow_pos hs (finrank ℝ E)))
  refine (short_shift H hu hr hh).trans ((mul_le_mul_of_nonneg_left hB
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  rw [pow_add]
  field_simp

theorem long_strip (H : Regular D D κ) (hd : IsOpen D) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hL : 1 ≤ L) (hk : ‖k‖ ≤ L*R)
    (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+2)) :
    (∫ x in strip D k, remSq u 0 k x) ≤ (4*B/κ)*(2*L+1)^2*R^2 := by
  let m := ⌈2*L*R/r⌉₊
  have hp := hr.1
  have hq := hp.trans_le hR
  have hs := H.pos
  have h0 := (zero_lt_one.trans_le hL)
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h1 : 2*L*R ≤ (m:ℝ)*r := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have h2 : (m:ℝ)*r ≤ (2*L+1)*R := by
    have h := (lt_div_iff₀ hp).mp (show (m:ℝ)-1 < 2*L*R/r from
      sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one (by positivity)))
    linarith
  let z := (m:ℝ)⁻¹ • k
  have he : m • z = k := by
    unfold z
    rw [← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hm'.ne']
  have hz : ‖z‖ ≤ r/2 := by
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹),
      inv_mul_le_iff₀ hm']
    linarith
  have hx := chain_strip hd hu hm z
  rw [he] at hx
  refine hx.trans ((mul_le_mul_of_nonneg_left (bound_step H hu hr hz hB) (sq_nonneg _)).trans ?_)
  calc
    _ = (4*B/κ) * ((m:ℝ)*r)^2 := by ring
    _ ≤ (4*B/κ) * ((2*L+1)*R)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
    _ = _ := by ring

theorem shift_mismatch (hd : IsOpen D) (u : E → ℝ) (h : E) :
    shift D u h = mismatch D u 0 h := by
  rw [mismatch,← integral_indicator (open_both hd h).measurableSet]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D ∧ x+h ∈ D <;> simp [indicator,both,remSq,increment,hx]

theorem long_shift (H : Regular D D κ) (J : Detours D V δ L) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hs : R ≤ δ) (hh : ‖h‖ ≤ R)
    (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+2)) :
    shift D u h ≤ (V.card:ℝ) * 6 * (4*B/κ) * (2*L+1)^2 * R^2 := by
  rw [shift_mismatch J.openSet]
  have ht : (∫ x, turn (0 : E → E) h x) ≤ 0 := by simp [turn]
  have hx := J.compare hu.memLp MemLp.zero' ⟨hr.1.trans_le hR,hs⟩ hh
    (fun _ hk => long_strip H J.openSet hu hr hR J.speed hk hb hB) ht
  exact hx.trans_eq (by ring)

#print axioms bound_step
#print axioms long_strip
#print axioms shift_mismatch
#print axioms long_shift

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open NonLocalLib.Kernel.BondScale
variable {κ r : ℝ}

theorem scatter_bound (hd : MeasurableSet D) (hu : Square u) (hr : 0 < R)
    (hb : ∀ h : E, ‖h‖ ≤ R → shift D u h ≤ B) :
    scatter D u R ≤ volume.real (closedBall (0:E) 1) * R ^ finrank ℝ E * B := by
  have hf : volume (closedBall (0:E) R) ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hi : IntegrableOn (shift D u) (closedBall (0:E) R) :=
    (integrableOn_const (C:=B) hf).mono' (hu.meas_shift hd).aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
        rw [Real.norm_of_nonneg (shift_nonneg _ _ _)]
        exact hb z (by simpa using hz))
  have hx : (∫ h in closedBall (0:E) R, shift D u h) ≤
      ∫ _h in closedBall (0:E) R, B := by
    apply setIntegral_mono_on hi (integrableOn_const hf) measurableSet_closedBall
    intro h hh
    exact hb h (by simpa using hh)
  rw [← integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul] at hx
  have he : volume.real (closedBall (0:E) R) =
      volume.real (closedBall (0:E) 1) * R ^ finrank ℝ E := by
    rw [Measure.real,Measure.real,Measure.addHaar_closedBall' volume 0 hr.le,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),mul_comm]
  rw [he] at hx
  simpa only [indicator,mem_closedBall,dist_zero_right,scatter] using hx

theorem all_resolutions (H : Regular D D κ) (J : Detours D V δ L) (hu : Square u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hM : NonLocalLib.Kernel.BondScale.mass u ≤ M)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+2)) :
    scatter D u R ≤ volume.real (closedBall (0:E) 1) *
      ((V.card:ℝ) * 6 * (4*B/κ) * (2*L+1)^2 + 4*M / δ^2) * R^(finrank ℝ E+2) := by
  have hp := hr.1.trans_le hR
  let C := (V.card:ℝ) * 6 * (4*B/κ) * (2*L+1)^2
  have h (z : E) (hz : ‖z‖ ≤ R) : shift D u z ≤ (C + 4*M / δ^2)*R^2 := by
    rw [add_mul]
    by_cases hs : R ≤ δ
    · exact le_add_of_le_of_nonneg (long_shift H J hu hr hR hs hz hb hB) (by positivity)
    have hd := J.radius
    have hc : 0 ≤ C := by have := H.pos; unfold C; positivity
    refine le_add_of_nonneg_of_le (by positivity)
      ((shift_bound hu H.region z).trans ((mul_le_mul_of_nonneg_left hM
        (by norm_num : (0:ℝ) ≤ 4)).trans ?_))
    have he : 4*M = (4*M/δ^2)*δ^2 := (div_mul_cancel₀ _ (by positivity)).symm
    exact he.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hd.le (le_of_not_ge hs) 2) (by positivity))
  exact (scatter_bound H.region hu hp h).trans_eq (by unfold C; rw [pow_add]; ring)

#print axioms scatter_bound
#print axioms all_resolutions

end NonLocalLib.Application.G6.Physical
