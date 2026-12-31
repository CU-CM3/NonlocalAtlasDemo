module

public import NonLocalLib.Application.G5FirstDifferences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, localized bounds along broken segments

Join nearby points by a pair of interior legs. Localization allows the same construction to be used for compactness and the boundary term in recovery.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

theorem short_pixel (H : Regular D D κ) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2) (x : E) :
    κ * r ^ finrank ℝ E * |increment D u h x| ≤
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
    have hp : (∫ _y in A, |u (x+h) - u x|) ≤
        ∫ y in A, 2*(|u y - u x|+|u y-u (x+h)|) := by
      refine integral_mono (integrableOn_const hf) ((hi.add hj).const_mul _) (fun y => ?_)
      change |u (x+h) - u x| ≤ 2*(|u y-u x|+|u y-u (x+h)|)
      have h₀ := abs_sub_le (u (x+h)) (u y) (u x)
      rw [abs_sub_comm (u (x+h)) (u y)] at h₀
      linarith only [h₀,abs_nonneg (u y - u x),abs_nonneg (u y-u (x+h))]
    rw [setIntegral_const,smul_eq_mul,integral_const_mul,integral_add hi hj] at hp
    rw [increment,ite_eq_left hb]
    exact (mul_le_mul_of_nonneg_right (H.thick x hb.1 r hr) (abs_nonneg _)).trans
      (hp.trans (mul_le_mul_of_nonneg_left (add_le_add
        (cell hu H.region ht hb.1 hs h1) (cell hu H.region ht hb.2 hs h2)) (by norm_num)))
  · rw [increment,ite_eq_right hb,abs_zero,mul_zero]
    exact mul_nonneg (by norm_num) (add_nonneg (oscillation_nonneg _ _ _ _)
      (oscillation_nonneg _ _ _ _))

theorem short_shift (H : Regular D D κ) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2) :
    κ * r ^ finrank ℝ E * shift D u h ≤ 4 * scatter D u r := by
  have hi := oscillation_integrable hu H.region r
  have hj := hi.comp_add_right h
  have hb : (∫ x, κ * r ^ finrank ℝ E * |increment D u h x|) ≤
      ∫ x, 2 * (oscillation D u r x + oscillation D u r (x+h)) :=
    integral_mono ((hu.integrable H.region h).const_mul _) ((hi.add hj).const_mul _)
      (short_pixel H hu hr hh)
  rw [integral_const_mul,integral_const_mul,integral_add hi hj,
    integral_add_right_eq_self] at hb
  rw [scatter_eq hu H.region,shift]
  linarith only [hb]

variable {m : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem split_bond (hs : Convex ℝ S) {m : ℕ} (hm : 0 < m) (u : E → ℝ) (z x : E) :
    |increment S u (m • z) x| ≤
      ∑ i ∈ Finset.range m, |increment S u z (x + i • z)| := by
  by_cases both : x ∈ S ∧ x + m • z ∈ S
  · have step (i : ℕ) (hi : i ≤ m) : x + i • z ∈ S := by
      have pos : 0 < (m : ℝ) := by exact_mod_cast hm
      have frac : (i : ℝ) / m ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one pos).mpr (by exact_mod_cast hi)⟩
      have mem := hs.lineMap_mem both.1 both.2 frac
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, ← Nat.cast_smul_eq_nsmul ℝ m,
        smul_smul, div_mul_cancel₀ _ pos.ne', Nat.cast_smul_eq_nsmul, add_comm] at mem
      exact mem
    have telescope : (∑ i ∈ Finset.range m, increment S u z (x + i • z)) =
        increment S u (m • z) x := by
      calc
        _ = ∑ i ∈ Finset.range m, (u (x + (i + 1) • z) - u (x + i • z)) := by
          apply Finset.sum_congr rfl
          intro i hi
          have lt := Finset.mem_range.mp hi
          have next := step (i + 1) lt
          rw [add_smul, one_smul, ← add_assoc] at next ⊢
          simp only [increment, step i lt.le, next, and_self, ↓reduceIte]
        _ = _ := by
          rw [Finset.sum_range_sub (fun i => u (x + i • z))]
          simp only [zero_smul, add_zero, increment, both, and_self, ↓reduceIte]
    rw [← telescope]
    exact Finset.abs_sum_le_sum_abs _ _
  · rw [increment, ite_eq_right both, abs_zero]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem abs_mono {D A : Set E} (hs : A ⊆ D) (u : E → ℝ) (k x : E) :
    |increment A u k x| ≤ |increment D u k x| := by
  by_cases h : x ∈ A ∧ x+k ∈ A
  · have hd : x ∈ D ∧ x+k ∈ D := ⟨hs h.1,hs h.2⟩
    simp [increment,h,hd]
  rw [increment,ite_eq_right h,abs_zero]
  exact abs_nonneg _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem along_line (hm : 0 < m) (u : E → ℝ)
    (hx : x ∈ strip D (m • h)) :
    |u (x + m • h) - u x| ≤
      ∑ i ∈ Finset.range m, |increment D u h (x + i • h)| := by
  have hs : segment ℝ x (x + m • h) ⊆ D := by
    rintro _ ⟨a,b,ha,hb,he,rfl⟩
    rw [smul_add,← add_assoc,← add_smul,he,one_smul]
    exact hx b ⟨hb,by linarith⟩
  have hh := split_bond (convex_segment x (x + m • h)) hm u h x
  rw [increment,ite_eq_left ⟨left_mem_segment ℝ _ _,right_mem_segment ℝ _ _⟩] at hh
  exact hh.trans (Finset.sum_le_sum fun _ _ => abs_mono hs _ _ _)

def rawJump (u : E → ℝ) (k x : E) := |u (x+k) - u x|

theorem int_jump (hu : SummableField u) (k : E) :
    Integrable (rawJump u k) := ((hu.finite.comp_add_right k).sub hu.finite).abs

theorem chain_strip (hd : IsOpen D) (hu : SummableField u) (hm : 0 < m) (h : E) :
    (∫ x in strip D (m • h), rawJump u (m • h) x) ≤ (m:ℝ) * shift D u h := by
  let F (i : ℕ) (x : E) := |increment D u h (x+i • h)|
  have hi (i : ℕ) : Integrable (F i) := (hu.integrable hd.measurableSet h).comp_add_right (i • h)
  have hj : Integrable (fun x => ∑ i ∈ Finset.range m, F i x) :=
    integrable_finsetSum _ fun i _ => hi i
  have he : (∫ x in strip D (m • h), rawJump u (m • h) x) ≤
      ∫ x, ∑ i ∈ Finset.range m, F i x := by
    rw [← integral_indicator (open_strip hd _).measurableSet]
    refine integral_mono ((int_jump hu _).indicator (open_strip hd _).measurableSet) hj (fun x => ?_)
    by_cases hx : x ∈ strip D (m • h)
    · rw [indicator_of_mem hx]
      exact along_line hm u hx
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [integral_finsetSum _ (fun i _ => hi i)] at he
  have eq (i : ℕ) : (∫ x, F i x) = shift D u h :=
    integral_add_right_eq_self (fun x => |increment D u h x|) _
  simp_rw [eq] at he
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using he

theorem bound_step (H : Regular D D κ) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r/2)
    (hB : scatter D u r ≤ B*r^(finrank ℝ E+1)) :
    shift D u h ≤ (4*B/κ)*r := by
  have hp := H.pos
  have hs := hr.1
  apply le_of_mul_le_mul_left _ (mul_pos hp (pow_pos hs (finrank ℝ E)))
  refine (short_shift H hu hr hh).trans ((mul_le_mul_of_nonneg_left hB
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_)
  rw [pow_succ]
  field_simp

theorem long_strip (H : Regular D D κ) (hd : IsOpen D) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hL : 1 ≤ L) (hk : ‖k‖ ≤ L*R)
    (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+1)) :
    (∫ x in strip D k, rawJump u k x) ≤ (4*B/κ)*(2*L+1)*R := by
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
  refine hx.trans ((mul_le_mul_of_nonneg_left (bound_step H hu hr hz hB) hm'.le).trans ?_)
  calc
    _ = (4*B/κ) * ((m:ℝ)*r) := by ring
    _ ≤ (4*B/κ) * ((2*L+1)*R) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

#print axioms short_pixel
#print axioms short_shift
#print axioms split_bond
#print axioms abs_mono
#print axioms along_line
#print axioms int_jump
#print axioms chain_strip
#print axioms bound_step
#print axioms long_strip

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

/-- A localized comparison. For a boundary layer S one may use a
slightly larger layer A containing both endpoints. -/
theorem paths (H : Detours D V δ L) (hu : SummableField u)
    (hR : R ∈ Ioc (0:ℝ) δ) (hh : ‖h‖ ≤ R) (hs : MeasurableSet S)
    (ha : MeasurableSet A) (hsa : ∀ x ∈ S, x ∈ A ∧ x+h ∈ A)
    (hseg : ∀ k : E, ‖k‖ ≤ L*R → (∫ x in strip D k ∩ A, rawJump u k x) ≤ B) :
    (∫ x in S, |increment D u h x|) ≤ (V.card:ℝ) * (B+B) := by
  let F := fun k => (strip D k ∩ A).indicator (rawJump u k)
  let P (w : E) (x : E) := F (R • w) x + F (R • w-h) (x+h)
  have hF (k : E) : Integrable (F k) volume :=
    (int_jump hu k).indicator ((open_strip H.openSet k).measurableSet.inter ha)
  have hp (k y : E) : 0 ≤ F k y := indicator_nonneg (fun _ _ => abs_nonneg _) _
  have hP (w : E) : Integrable (P w) volume :=
    (hF _).add ((hF _).comp_add_right h)
  have hP' (w : E) (x : E) : 0 ≤ P w x := add_nonneg (hp _ _) (hp _ _)
  have hi : (∫ x in S, |increment D u h x|) ≤ ∫ x, ∑ w ∈ V, P w x := by
    rw [← integral_indicator hs]
    refine integral_mono ((hu.integrable H.openSet.measurableSet h).indicator hs)
      (integrable_finsetSum V fun w _ => hP w) (fun x => ?_)
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      by_cases hd : x ∈ D ∧ x+h ∈ D
      · obtain ⟨w,hw,hx₁,hx₂⟩ := H.legs R hR h hh x hd.1 hd.2
        refine le_trans ?_ (Finset.single_le_sum (f:=fun w => P w x) (fun _ _ => hP' _ _) hw)
        have h₁ : x ∈ strip D (R • w) ∩ A := ⟨hx₁,(hsa x hx).1⟩
        have h₂ : x+h ∈ strip D (R • w - h) ∩ A := ⟨hx₂,(hsa x hx).2⟩
        unfold P F
        rw [indicator_of_mem h₁,indicator_of_mem h₂,increment,ite_eq_left hd,rawJump,rawJump,
          show x+h+(R • w-h) = x+R • w by abel,add_comm |u (x+R • w)-u x|,
          abs_sub_comm (u (x+R • w)) (u (x+h))]
        exact abs_sub_le _ _ _
      rw [increment,ite_eq_right hd,abs_zero]
      exact Finset.sum_nonneg fun _ _ => hP' _ _
    rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun _ _ => hP' _ _
  refine hi.trans ?_
  rw [integral_finsetSum V (fun w _ => hP w)]
  have hB (k : E) (hk : ‖k‖ ≤ L*R) : ∫ x, F k x ≤ B := by
    unfold F
    rw [integral_indicator ((open_strip H.openSet _).measurableSet.inter ha)]
    exact hseg k hk
  calc
    _ ≤ ∑ _w ∈ V, (B+B) := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨hs₁,hs₂⟩ := H.sizes hR.1.le hh hw
      unfold P
      rw [integral_add (hF _) ((hF _).comp_add_right h),integral_add_right_eq_self]
      exact add_le_add (hB _ hs₁) (hB _ hs₂)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

theorem long_shift (H : Regular D D κ) (J : Detours D V δ L) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hs : R ≤ δ) (hh : ‖h‖ ≤ R)
    (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+1)) :
    shift D u h ≤ (V.card:ℝ) * 2 * (4*B/κ) * (2*L+1) * R := by
  have hx := paths J hu ⟨hr.1.trans_le hR,hs⟩ hh MeasurableSet.univ MeasurableSet.univ
    (fun _ _ => ⟨trivial,trivial⟩)
    (B:=(4*B/κ)*(2*L+1)*R) (fun k hk => by
      rw [inter_univ]
      exact long_strip H J.openSet hu hr hR J.speed hk hb hB)
  rw [setIntegral_univ] at hx
  exact hx.trans_eq (by ring)

theorem scatter_bound (hd : MeasurableSet D) (hu : SummableField u) (hr : 0 < R)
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

theorem all_resolutions (H : Regular D D κ) (J : Detours D V δ L) (hu : SummableField u)
    (hr : r ∈ Ioc (0:ℝ) 1) (hR : r ≤ R) (hM : total u ≤ M)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (hB : scatter D u r ≤ B*r^(finrank ℝ E+1)) :
    scatter D u R ≤ volume.real (closedBall (0:E) 1) *
      ((V.card:ℝ) * 2 * (4*B/κ) * (2*L+1) + 2*M / δ) * R^(finrank ℝ E+1) := by
  have hp := hr.1.trans_le hR
  let C := (V.card:ℝ) * 2 * (4*B/κ) * (2*L+1)
  have h (z : E) (hz : ‖z‖ ≤ R) : shift D u z ≤ (C + 2*M / δ)*R := by
    rw [add_mul]
    have hd := J.radius
    have hl := zero_lt_one.trans_le J.speed
    by_cases hs : R ≤ δ
    · exact le_add_of_le_of_nonneg (long_shift H J hu hr hR hs hz hb hB) (by positivity)
    have hc : 0 ≤ C := by have := H.pos; unfold C; positivity
    refine le_add_of_nonneg_of_le (by positivity)
      ((shift_bound hu H.region z).trans ((mul_le_mul_of_nonneg_left hM
        (by norm_num : (0:ℝ) ≤ 2)).trans ?_))
    have he : 2*M = (2*M/δ)*δ := (div_mul_cancel₀ _ (by positivity)).symm
    exact he.trans_le (mul_le_mul_of_nonneg_left
      (le_of_not_ge hs) (by positivity))
  exact (scatter_bound H.region hu hp h).trans_eq (by unfold C; rw [pow_succ]; ring)

#print axioms paths
#print axioms long_shift
#print axioms scatter_bound
#print axioms all_resolutions

end NonLocalLib.Application.G5.Variation
