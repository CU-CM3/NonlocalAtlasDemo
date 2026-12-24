module

public import NonLocalLib.Application.F10
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set Function Metric Filter Topology Module
open scoped RealInnerProductSpace NNReal ENNReal Classical

namespace NonLocalLib.Application.F10

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {s r : ℝ} {u : Space n → ℝ} {Ω : Set (Space n)}
local notation "R" => Space n

def height (a : R) (b : R → ℝ) (y : R) := ⟪a,y⟫ - b (y - ⟪a,y⟫ • a)

/-- Local epigraph charts, in coordinates with upward axis a.
The height function b is evaluated on the orthogonal projection. -/
def LipschitzBoundary (Ω : Set R) : Prop :=
  ∀ z ∈ frontier Ω, ∃ a : R, ‖a‖ = 1 ∧ ∃ (b : R → ℝ) (L : ℝ≥0), LipschitzWith L b ∧
    ∀ᶠ y in 𝓝 z, y ∈ Ω ↔ 0 < height a b y

theorem height_axis {a : R} (ha : ‖a‖ = 1) (b : R → ℝ) (z : R) (t : ℝ) :
    height a b (z + t • a) = height a b z + t := by
  unfold height
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,ha,one_pow,mul_one,
    add_smul,add_sub_add_right_eq_sub]
  ring

theorem height_estimate {a : R} (ha : ‖a‖ = 1) {b : R → ℝ} {L : ℝ≥0}
    (hb : LipschitzWith L b) (x y : R) :
    height a b x - height a b y ≤ (1+2*(L:ℝ)) * dist x y := by
  have d : |⟪a,x⟫ - ⟪a,y⟫| ≤ ‖x-y‖ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [ha,one_mul])
  have dp : ‖(x-⟪a,x⟫ • a) - (y-⟪a,y⟫ • a)‖ ≤ 2 * ‖x-y‖ := by
    rw [sub_sub_sub_comm,← sub_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,ha,mul_one,Real.norm_eq_abs,two_mul]
    exact add_le_add le_rfl d
  have q := (hb.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left dp (by positivity))
  rw [Real.norm_eq_abs] at q
  unfold height
  rw [dist_eq_norm]
  linarith [(abs_le.mp q).1,(abs_le.mp d).2]

/-- At each boundary point an exterior sequence can be paired with
interior balls of proportional radius. -/
theorem cones (o : IsOpen Ω) (lip : LipschitzBoundary Ω)
    {z : R} (hz : z ∈ frontier Ω) :
    ∃ (a : R) (c : ℝ), ‖a‖ = 1 ∧ 0 < c ∧ c ≤ 1 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), z + (-t) • a ∉ closure Ω ∧ ball (z+t • a) (c*t) ⊆ Ω := by
  obtain ⟨a,ha,b,L,hb,loc⟩ := lip z hz
  obtain ⟨ε,hε,e⟩ := Metric.mem_nhds_iff.mp loc
  have H (y : R) (hy : y ∈ ball z ε) : y ∈ Ω ↔ 0 < height a b y := e hy
  have cl : closure Ω ⊆ (ball z ε)ᶜ ∪ {y | 0 ≤ height a b y} := by
    apply closure_minimal
    · intro y hy
      by_cases t : y ∈ ball z ε
      · exact Or.inr ((H y t).mp hy).le
      exact Or.inl t
    · have m : Continuous (fun y => ⟪a,y⟫) := continuous_const.inner continuous_id
      have v : Continuous (height a b) :=
        m.sub (hb.continuous.comp (continuous_id.sub (m.smul continuous_const)))
      exact isOpen_ball.isClosed_compl.union (isClosed_le continuous_const v)
  have zero : height a b z = 0 := by
    have low : 0 ≤ height a b z := (cl hz.1).resolve_left
      (not_not.mpr (mem_ball_self hε))
    exact le_antisymm (le_of_not_gt fun p => hz.2
      (o.interior_eq.symm ▸ (H _ (mem_ball_self hε)).mpr p)) low
  set K := 1 + 2 * (L:ℝ)
  have kp : 0 < K := by unfold K; positivity
  have one : 1 ≤ K := by unfold K; simp
  have small : K⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one
  refine ⟨a,K⁻¹,ha,inv_pos.mpr kp,small,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (half_pos hε))] with t ht hε'
  have pos : 0 < t := ht
  have half : t < ε/2 := hε'
  constructor
  · intro hx
    have near : z + (-t) • a ∈ ball z ε := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,ha,mul_one,norm_neg,
        Real.norm_of_nonneg pos.le]
      linarith
    have low : 0 ≤ height a b (z + (-t) • a) :=
      (cl hx).resolve_left (not_not.mpr near)
    rw [height_axis ha,zero] at low
    linarith
  intro y hy
  have d := mem_ball.mp hy
  have near : y ∈ ball z ε := by
    apply mem_ball.mpr
    refine (dist_triangle _ (z+t • a) _).trans_lt ?_
    rw [dist_eq_norm (z+t • a) z,add_sub_cancel_left,norm_smul,ha,mul_one,
      Real.norm_of_nonneg pos.le]
    linarith [mul_le_mul_of_nonneg_right small pos.le]
  apply (H y near).mpr
  have est := height_estimate ha hb (z+t • a) y
  rw [height_axis ha,zero,dist_comm] at est
  have bd := mul_lt_mul_of_pos_left d kp
  rw [mul_inv_cancel_left₀ kp.ne'] at bd
  linarith

def interaction (s : ℝ) (x y : R) := ‖x-y‖ ^ (-((n:ℝ)+2*s))

/-- The quotient (3.8) after canceling the common normalization of
the Neumann operator and the interaction weight. -/
def normalizedFlux (s : ℝ) (Ω : Set R) (u : R → ℝ) (x : R) :=
  (∫ y in Ω, (u x - u y) / ‖x-y‖ ^ ((n:ℝ)+2*s)) /
    ∫ y in Ω, 1 / ‖x-y‖ ^ ((n:ℝ)+2*s)

theorem to_row (s : ℝ) (Ω : Set R) (u : R → ℝ) (x : R) (hx : u x = 0) :
    normalizedFlux s Ω u x =
      -((∫ y in Ω, interaction s x y * u y) / ∫ y in Ω, interaction s x y) := by
  simp only [normalizedFlux,hx,zero_sub,integral_neg,interaction,
    Real.rpow_neg (norm_nonneg _),div_eq_mul_inv,one_mul,neg_mul]
  simp only [mul_comm (u _)]

theorem row_nonneg (s : ℝ) (x y : R) : 0 ≤ interaction s x y := by
  unfold interaction
  positivity

theorem row_continuous {x : R} (hx : x ∉ closure Ω) :
    ContinuousOn (interaction s x) (closure Ω) := by
  have m : Continuous (fun y => ‖x-y‖) := (continuous_const.sub continuous_id).norm
  exact m.continuousOn.rpow_const (fun y hy => Or.inl
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (fun e => hx (e.symm ▸ hy)))))

theorem row_integrable (bounded : Bornology.IsBounded Ω) {x : R} (hx : x ∉ closure Ω) :
    IntegrableOn (interaction s x) Ω :=
  ((row_continuous hx).integrableOn_compact bounded.isCompact_closure).mono_set subset_closure

def massConstant (n : ℕ) (s c : ℝ) :=
  c ^ n * volume.real (ball (0:Space n) 1) * 3 ^ (-((n:ℝ)+2*s))

theorem mass_pos (s : ℝ) {c : ℝ} (hp : 0 < c) : 0 < massConstant n s c := by
  have b : 0 < volume.real (ball (0:R) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold massConstant
  positivity

theorem lower_mass (bounded : Bornology.IsBounded Ω) (hs : 0 < s)
    {z a : R} (ha : ‖a‖ = 1) {c t : ℝ} (cp : 0 < c) (small : c ≤ 1) (ht : 0 < t)
    (out : z + (-t) • a ∉ closure Ω) (inside : ball (z+t • a) (c*t) ⊆ Ω) :
    massConstant n s c * t ^ (-(2*s)) ≤ ∫ y in Ω, interaction s (z+(-t) • a) y := by
  let x := z + (-t) • a
  let w := z + t • a
  let B := ball w (c*t)
  have i : IntegrableOn (interaction s x) Ω := row_integrable bounded out
  have hj : IntegrableOn (fun _ : R => (3*t) ^ (-((n:ℝ)+2*s))) B :=
    integrableOn_const measure_ball_lt_top.ne
  have h (y : R) (hy : y ∈ B) : (3*t) ^ (-((n:ℝ)+2*s)) ≤ interaction s x y := by
    have p : 0 < ‖x-y‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => out (show x ∈ closure Ω from e.symm ▸ subset_closure (inside hy))))
    apply Real.rpow_le_rpow_of_nonpos p _ (by exact neg_nonpos.mpr (by positivity))
    rw [← dist_eq_norm]
    have d : dist x z = t := by
      rw [dist_eq_norm,show x = z+(-t) • a from rfl,add_sub_cancel_left,norm_smul,norm_neg,
        ha,mul_one,Real.norm_of_nonneg ht.le]
    have b : dist z w = t := by
      rw [dist_comm,dist_eq_norm,show w = z+t • a from rfl,add_sub_cancel_left,norm_smul,
        ha,mul_one,Real.norm_of_nonneg ht.le]
    linarith [dist_triangle x z y, dist_triangle z w y, dist_comm y w,
      mem_ball.mp hy,mul_le_mul_of_nonneg_right small ht.le]
  calc
    _ = ∫ _ : R in B, (3*t) ^ (-((n:ℝ)+2*s)) := by
      have frac : 0 < c*t := mul_pos cp ht
      rw [setIntegral_const,smul_eq_mul,Measure.real_def,volume.addHaar_ball_of_pos _ frac,
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),
        show finrank ℝ R = n by simp [Space],mul_pow,Real.mul_rpow (by norm_num) ht.le,
        ← Real.rpow_natCast t n]
      have pow : t ^ (-(2*s)) = t ^ (n:ℝ) * t ^ (-((n:ℝ)+2*s)) := by
        rw [← Real.rpow_add ht]
        congr 1
        ring
      rw [pow,massConstant,Measure.real_def]
      ring
    _ ≤ ∫ y in B, interaction s x y :=
      setIntegral_mono_on hj (i.mono_set inside) measurableSet_ball h
    _ ≤ _ := setIntegral_mono_set i (Eventually.of_forall (row_nonneg _ _))
      (Eventually.of_forall (fun _ h => inside h))

theorem mass_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω) (lip : LipschitzBoundary Ω)
    (hs : 0 < s) {z : R} (hz : z ∈ frontier Ω) :
    ∃ x : ℕ → R, (∀ j, x j ∉ closure Ω) ∧ Tendsto x atTop (𝓝 z) ∧
      Tendsto (fun j => ∫ y in Ω, interaction s (x j) y) atTop atTop := by
  obtain ⟨a,c,ha,cp,small,event⟩ := cones o lip hz
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨N,good⟩ := eventually_atTop.mp (ht.eventually (pos.and event))
  let w := fun j => t (j+N)
  have l : Tendsto w atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat N)
  refine ⟨fun j => z + (-(w j)) • a, fun j => (good _ (Nat.le_add_left N j)).2.1,?_,?_⟩
  · have m := tendsto_nhdsWithin_iff.mp l
    simpa using (tendsto_const_nhds (x:=z)).add
      (m.1.neg.smul (tendsto_const_nhds (x:=a)))
  refine tendsto_atTop_mono' atTop ?_ (Tendsto.const_mul_atTop (mass_pos (n:=n) s cp)
    ((tendsto_rpow_neg_nhdsGT_zero (by linarith : -(2*s) < 0)).comp l))
  filter_upwards with j
  obtain ⟨jpos,out,inside⟩ := good _ (Nat.le_add_left N j)
  exact lower_mass bounded hs ha cp small jpos out inside

theorem away_bound (hs : 0 < s) {z : R} {x : ℕ → R} (lim : Tendsto x atTop (𝓝 z))
    (V : Set R) (hv : V ∈ 𝓝 z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, ∀ y ∉ V, interaction s (x j) y ≤ C := by
  obtain ⟨ε,ep,hε⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨(ε/2) ^ (-((n:ℝ)+2*s)),by positivity,?_⟩
  filter_upwards [lim.eventually (ball_mem_nhds z (half_pos ep))] with j hj
  intro y hy
  have b : ε ≤ dist y z := le_of_not_gt (fun h => hy (hε (mem_ball.mpr h)))
  apply Real.rpow_le_rpow_of_nonpos (half_pos ep) _ (by exact neg_nonpos.mpr (by positivity))
  rw [← dist_eq_norm,dist_comm]
  linarith [dist_triangle y (x j) z,mem_ball.mp hj]

-- claim: F10-t6-1@1
/-- Dipierro, Ros-Oton and Valdinoci, Theorem 6.1 (2017), pp. 409–411.
For a bounded Lipschitz open set the exterior data (6.1) are
incompatible with continuity. The stronger absolute-value version
also excludes the opposite sign convention for the flux. No equation
inside Ω and no derivative regularity of u are assumed. -/
theorem impossible [NeZero n] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (lip : LipschitzBoundary Ω) (hs : 0 < s) :
    ¬ ∃ u : R → ℝ, Continuous u ∧ (∀ x ∉ Ω, u x = 0) ∧
      ∀ x ∉ closure Ω, |normalizedFlux s Ω u x| = 1 := by
  rintro ⟨u,hu,zero,flux⟩
  rcases Ω.eq_empty_or_nonempty with e | ne
  · have h := flux 0 (by simp [e])
    simp [e,normalizedFlux] at h
  have proper : Ω ≠ univ := by
    intro h
    have c := bounded.isCompact_closure
    rw [h,closure_univ] at c
    exact noncompact_univ _ c
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨ne,proper⟩
  have hz0 : u z = 0 := zero _ (by rw [← o.interior_eq]; exact hz.2)
  obtain ⟨x,out,lim,large⟩ := mass_limit o bounded lip hs hz
  have finite : IntegrableOn u Ω :=
    (hu.continuousOn.integrableOn_compact bounded.isCompact_closure).mono_set subset_closure
  have pos (j) := row_nonneg s (x j)
  have i (j) : IntegrableOn (interaction s (x j)) Ω := row_integrable bounded (out j)
  have w (j) : IntegrableOn (fun y => interaction s (x j) y * u y) Ω :=
    (((row_continuous (s:=s) (out j)).mul hu.continuousOn).integrableOn_compact
      bounded.isCompact_closure).mono_set subset_closure
  apply incompatible u z hz0 hu.continuousAt finite _ pos i w large (away_bound hs lim)
  intro j
  have h := flux _ (out j)
  rw [to_row _ _ _ _ (zero _ (fun h => out j (subset_closure h))),abs_neg] at h
  exact h

#print axioms impossible

end NonLocalLib.Application.F10
