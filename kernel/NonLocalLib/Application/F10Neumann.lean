module

public import NonLocalLib.Application.F10Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# F10 · weighted tests and truncation

Definition 3.6 tests in H(Ω,g), whereas solutions need only be in
H(Ω,0). Truncating an arbitrary finite-energy function yields legal
tests and controls the passage to the limit on each pairing.
-/

namespace NonLocalLib.Application.F10Tests
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Cuts
open NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Edges NonLocalLib.Application.F7Charts
open scoped ENNReal

variable {n : ℕ} {Ω : Set (Space n)} {s : ℝ} {g u v : Space n → ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def test (Ω : Set R) (s : ℝ) (g v : R → ℝ) :=
  admissible Ω s v ∧ IntegrableOn (fun y => |g y| * (v y)^2) Ωᶜ

def trunc (m : ℕ) (v : R → ℝ) (x : R) := min (m:ℝ) (max (-(m:ℝ)) (v x))

theorem bounded (m : ℕ) (v : R → ℝ) (x : R) : |trunc m v x| ≤ (m:ℝ) := by
  rw [abs_le, trunc]
  exact ⟨le_min (by linarith [Nat.cast_nonneg (α := ℝ) m]) (le_max_left _ _),min_le_left _ _⟩

theorem le_original (m : ℕ) (v : R → ℝ) (x : R) : |trunc m v x| ≤ |v x| := by
  rw [abs_le, trunc]
  exact ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans (by positivity))
    ((neg_abs_le _).trans (le_max_right _ _)), (min_le_right _ _).trans
    (max_le ((neg_nonpos.mpr (by positivity)).trans (abs_nonneg _)) (le_abs_self _))⟩

theorem lip (m : ℕ) (v : R → ℝ) (x y : R) :
    |trunc m v x - trunc m v y| ≤ |v x - v y| := by
  unfold trunc
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]

theorem stable (v : R → ℝ) (x : R) : ∀ᶠ m in atTop, trunc m v x = v x := by
  obtain ⟨k,hk⟩ := exists_nat_gt |v x|
  filter_upwards [eventually_ge_atTop k] with m hm
  have h := abs_le.mp (hk.le.trans (show (k:ℝ) ≤ m by exact_mod_cast hm))
  rw [trunc, max_eq_right h.1, min_eq_right h.2]

theorem measurable_trunc (hv : Measurable v) (m : ℕ) : Measurable (trunc m v) := by
  unfold trunc
  fun_prop

theorem gradient_le (m : ℕ) (v : R → ℝ) (Ω : Set R) (s : ℝ) (z : R × R) :
    ‖gradient Ω s (trunc m v) z‖ ≤ ‖gradient Ω s v z‖ := by
  rw [gradient,gradient,norm_mul,norm_mul,Real.norm_eq_abs (_ - _),Real.norm_eq_abs (_ - _)]
  exact mul_le_mul_of_nonneg_left (lip m v _ _) (norm_nonneg _)

theorem trunc_test (ho : MeasurableSet Ω) (hg : IntegrableOn g Ωᶜ)
    (hv : admissible Ω s v) (m : ℕ) : test Ω s g (trunc m v) := by
  have hm := measurable_trunc hv.1 m
  refine ⟨⟨hm,hv.2.1.mono (hm.indicator ho).aestronglyMeasurable ?_,
    hv.2.2.mono (gradient_meas ho hm).aestronglyMeasurable
      (Eventually.of_forall (gradient_le m v Ω s))⟩,?_⟩
  · filter_upwards with x
    by_cases hx : x ∈ Ω
    · simpa [hx] using le_original m v x
    simp [hx]
  exact hg.abs.mul_bdd (c := (m:ℝ)^2) (hm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bounded m v y) 2)

theorem test_load (hg : IntegrableOn g Ωᶜ) (hv : test Ω s g v) :
    IntegrableOn (fun y => g y * v y) Ωᶜ := by
  refine (hg.abs.add hv.2).mono' (hg.aestronglyMeasurable.mul
    hv.1.1.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  change _ ≤ |g y| + |g y| * (v y)^2
  have h : |v y| ≤ 1 + (v y)^2 := by nlinarith [sq_nonneg (|v y|-1),sq_abs (v y)]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans (le_of_eq (by ring))

theorem load_limit {μ : Measure R} (hg : AEStronglyMeasurable g μ) (hv : Measurable v)
    (hi : Integrable (fun y => g y * v y) μ) :
    Tendsto (fun m => ∫ y, g y * trunc m v y ∂μ) atTop (𝓝 (∫ y, g y * v y ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun y => ‖g y * v y‖)
    (fun m => hg.mul (measurable_trunc hv m).aestronglyMeasurable) hi.norm
    (fun m => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (le_original m v y) (abs_nonneg _)
  apply tendsto_const_nhds.congr'
  filter_upwards [stable v y] with m hm
  rw [hm]

theorem pair_limit (ho : MeasurableSet Ω) (hu : admissible Ω s u) (hv : admissible Ω s v) :
    Tendsto (fun m => ∫ z, paired Ω s u (trunc m v) z ∂ν) atTop
      (𝓝 (∫ z, paired Ω s u v z ∂ν)) := by
  have hi : Integrable (paired Ω s u v) ν := hu.2.2.integrable_mul hv.2.2
  refine tendsto_integral_of_dominated_convergence (fun z => ‖paired Ω s u v z‖)
    (fun m => hu.2.2.aestronglyMeasurable.mul
      (gradient_meas ho (measurable_trunc hv.1 m)).aestronglyMeasurable)
    hi.norm (fun m => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [paired,paired,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (gradient_le m v _ _ _) (norm_nonneg _)
  apply tendsto_const_nhds.congr'
  filter_upwards [stable v z.1,stable v z.2] with m hx hy
  simp only [paired,gradient,hx,hy]

end NonLocalLib.Application.F10Tests

/-!
# F10 · realizing the Neumann load in the dual energy space

The load is first constructed using the smooth lift and an interior
L² density. The identity with the two volume integrals is then proved
on the weighted test space by bounded truncations.
-/

namespace NonLocalLib.Application.F10Load
open MeasureTheory Set Filter Topology NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Cuts
open NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Edges NonLocalLib.Application.F10Tests
open NonLocalLib.Application.F7Charts
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} {Ω : Set (Space n)} {s c M : ℝ} {f g ψ u v : Space n → ℝ}
    {U V : space Ω s}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

def energy (Ω : Set R) (s c : ℝ) (u v : R → ℝ) :=
  (c/2) * ∫ z, paired Ω s u v z ∂ν

def source (Ω : Set R) (f g v : R → ℝ) :=
  (∫ x in Ω, f x * v x) + (∫ y in Ωᶜ, g y * v y)

def reduced (Ω : Set R) (s c : ℝ) (f ψ v : R → ℝ) :=
  (∫ x in Ω, f x * v x) - c/2 * (∫ x in Ω, lap s ψ x * v x) + energy Ω s c ψ v

/-- Equation (3.10), using all weighted energy tests. -/
def weak (Ω : Set R) (s c : ℝ) (f g u : R → ℝ) :=
  admissible Ω s u ∧ ∀ v, test Ω s g v → energy Ω s c u v = source Ω f g v

theorem admissible_rep (hu : represents Ω s U.val u) : admissible Ω s u :=
  ⟨hu.1,(Lp.memLp (state Ω s U)).ae_eq hu.2.1,(Lp.memLp (field Ω s U)).ae_eq hu.2.2⟩

theorem form_eq (hu : represents Ω s U.val u) (hv : represents Ω s V.val v) :
    form Ω s c U V = energy Ω s c u v := by
  change c/2 * ⟪field Ω s U,field Ω s V⟫ = _
  rw [L2.inner_def, energy]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [hu.2.2,hv.2.2] with z h₁ h₂
  change field Ω s U z = _ at h₁
  change field Ω s V z = _ at h₂
  rw [h₁,h₂,Real.inner_apply]
  rfl

theorem interior (s : ℝ) (ho : MeasurableSet Ω) (hf : MemLp f 2 (volume.restrict Ω)) :
    ∃ L : StrongDual ℝ (space Ω s), ∀ V : space Ω s, ∀ v : R → ℝ,
      represents Ω s V.val v → L V = ∫ x in Ω, f x * v x := by
  have hi := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hf
  let F := hi.toLp (Ω.indicator f)
  refine ⟨NonLocalLib.Kernel.Variational.pivotLoad (state Ω s) F, fun V v hv => ?_⟩
  change ⟪F,state Ω s V⟫ = _
  rw [L2.inner_def, ← integral_indicator ho]
  apply integral_congr_ae
  filter_upwards [hi.coeFn_toLp,hv.2.1] with x hx hy
  change F x = _ at hx
  change state Ω s V x = _ at hy
  rw [Real.inner_apply, hx, hy]
  by_cases h : x ∈ Ω <;> simp [h]

theorem construct (c : ℝ) (ho : MeasurableSet Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hψ : admissible Ω s ψ) (hl : MemLp (lap s ψ) 2 (volume.restrict Ω)) :
    ∃ L : StrongDual ℝ (space Ω s), ∀ V : space Ω s, ∀ v : R → ℝ,
      represents Ω s V.val v → L V = reduced Ω s c f ψ v := by
  obtain ⟨F,hF⟩ := interior s ho hf
  obtain ⟨P,hP⟩ := interior s ho hl
  obtain ⟨W,hW⟩ := lift hψ
  refine ⟨F - (c/2) • P + form Ω s c W,fun V v hv => ?_⟩
  change F V - (c/2) * P V + form Ω s c W V = _
  rw [hF _ _ hv,hP _ _ hv,form_eq hW hv]
  rfl

theorem reduced_limit (c : ℝ) (ho : MeasurableSet Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hψ : admissible Ω s ψ) (hl : MemLp (lap s ψ) 2 (volume.restrict Ω))
    (hv : admissible Ω s v) :
    Tendsto (fun m => reduced Ω s c f ψ (trunc m v)) atTop (𝓝 (reduced Ω s c f ψ v)) := by
  have hv' := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mp hv.2.1
  have hF := load_limit hf.aestronglyMeasurable hv.1 (hf.integrable_mul hv')
  have hP := load_limit hl.aestronglyMeasurable hv.1 (hl.integrable_mul hv')
  exact (hF.sub (hP.const_mul (c/2))).add ((pair_limit ho hψ hv).const_mul (c/2))

theorem source_limit (ho : MeasurableSet Ω) (hf : MemLp f 2 (volume.restrict Ω))
    (hg : IntegrableOn g Ωᶜ) (hv : test Ω s g v) :
    Tendsto (fun m => source Ω f g (trunc m v)) atTop (𝓝 (source Ω f g v)) := by
  have hv' := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mp hv.1.2.1
  have hF := load_limit hf.aestronglyMeasurable hv.1.1 (hf.integrable_mul hv')
  exact hF.add (load_limit hg.aestronglyMeasurable hv.1.1 (test_load hg hv))

theorem test_eq [NeZero n] (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (hΩ : LipschitzBoundary Ω) (hψ : Bounds Ω ψ M) (hf : MemLp f 2 (volume.restrict Ω))
    (hg : IntegrableOn g Ωᶜ) (hflux : ∀ᵐ y ∂volume.restrict Ωᶜ, g y = c * flux Ω s ψ y)
    (hv : test Ω s g v) : reduced Ω s c f ψ v = source Ω f g v := by
  have ho := hΩ.1.measurableSet
  have hl := F10Green.lap_mem hs h1 hb ho hψ
  have hW := admissible_smooth hs h1 hb ho hψ
  refine tendsto_nhds_unique (reduced_limit c ho hf hW hl hv.1)
    ((source_limit ho hf hg hv).congr' (Eventually.of_forall fun m => ?_))
  have hT := trunc_test ho hg hv.1 m
  have H := F10Green.bounded hs h1 hb hΩ hψ hT.1 (bounded m v)
  have he : (∫ y in Ωᶜ, g y * trunc m v y) =
      c * ∫ y in Ωᶜ, flux Ω s ψ y * trunc m v y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hflux] with y hy
    rw [hy,mul_assoc]
  change source Ω f g (trunc m v) = reduced Ω s c f ψ (trunc m v)
  rw [source,reduced,energy,H,he]
  ring

theorem iff_solve [NeZero n] (hs : 0 < s) (h1 : s < 1) (hb : Bornology.IsBounded Ω)
    (hΩ : LipschitzBoundary Ω) (hψ : Bounds Ω ψ M) (hf : MemLp f 2 (volume.restrict Ω))
    (hg : IntegrableOn g Ωᶜ) (hflux : ∀ᵐ y ∂volume.restrict Ωᶜ, g y = c * flux Ω s ψ y)
    {L : StrongDual ℝ (space Ω s)}
    (hL : ∀ V : space Ω s, ∀ v : R → ℝ, represents Ω s V.val v → L V = reduced Ω s c f ψ v)
    (hu : represents Ω s U.val u) :
    weak Ω s c f g u ↔ ∀ V, form Ω s c U V = L V := by
  have ho := hΩ.1.measurableSet
  have hl := F10Green.lap_mem hs h1 hb ho hψ
  have hW := admissible_smooth hs h1 hb ho hψ
  have H {w : R → ℝ} (hw : test Ω s g w) := test_eq hs h1 hb hΩ hψ hf hg hflux hw
  constructor
  · intro hw V
    obtain ⟨v,hv⟩ := V.property
    rw [form_eq hu hv, hL _ _ hv]
    have hv' := admissible_rep (U := V) hv
    refine tendsto_nhds_unique ((pair_limit ho hw.1 hv').const_mul (c/2))
      ((reduced_limit c ho hf hW hl hv').congr' (Eventually.of_forall fun m => ?_))
    have hT := trunc_test ho hg hv' m
    exact (H hT).trans (hw.2 _ hT).symm
  intro h
  refine ⟨admissible_rep hu,fun v hv => ?_⟩
  obtain ⟨V,hV⟩ := lift hv.1
  rw [← form_eq hu hV,h,hL _ _ hV]
  exact H hv

end NonLocalLib.Application.F10Load

/-!
# F10 · compatibility and uniqueness in the Neumann problem

The normalization c is arbitrary positive. The exterior operator is the
integral against Ω with the boundary point in the first difference slot.
The boundedness of the C² lifting is the explicit Atlas @2 repair.
-/

namespace NonLocalLib.Application.F10Neumann
open MeasureTheory Set Filter NonLocalLib.Application.F5 NonLocalLib.Application.F10Graph
open NonLocalLib.Application.F10Smooth NonLocalLib.Application.F10BoundaryCost NonLocalLib.Application.F10Cuts
open NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10Edges NonLocalLib.Application.F10Tests
open NonLocalLib.Application.F7Charts NonLocalLib.Application.F10Load
open scoped ENNReal RealInnerProductSpace

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s c : ℝ} {f g ψ u w : Space n → ℝ}

local notation "R" => Space n
local notation "ν" => Measure.prod (volume : Measure R) (volume : Measure R)

theorem unique_field {U W : space Ω s} (hp : 0 < volume Ω)
    (hu : represents Ω s U.val u) (hw : represents Ω s W.val w)
    (he : field Ω s U = field Ω s W) :
    ∃ C : ℝ, ∀ᵐ x ∂volume, u x - w x = C := by
  have hg : gradient Ω s u =ᵐ[ν] gradient Ω s w := by
    refine hu.2.2.symm.trans (EventuallyEq.trans ?_ hw.2.2)
    change ⇑(field Ω s U) =ᵐ[ν] ⇑(field Ω s W)
    rw [he]
  obtain ⟨x,hx,hr⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hp.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hg))
  refine ⟨u x-w x,?_⟩
  filter_upwards [hr,Measure.ae_ne _ x] with y hy hn
  have hr' : u x-u y = w x-w y := mul_left_cancel₀ (rate_positive (s := s) hx hn).ne' hy
  linarith

-- claim: F10-t3-9@2
/-- Theorem 3.9, p. 391, with a bounded C² lift. The solution has
interior L² mass and finite incident energy. Tests additionally have
finite squared mass weighted by |g| on the exterior, as in Definition
3.6. Uniqueness up to constants holds a.e. in the whole space. -/
theorem neumann (hs : 0 < s) (hs' : s < 1) (hc : 0 < c)
    (hne : Ω.Nonempty) (hb : Bornology.IsBounded Ω) (hΩ : LipschitzBoundary Ω)
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : IntegrableOn g Ωᶜ)
    (hψ : ContDiff ℝ 2 ψ) (hval : ∃ B, ∀ x, |ψ x| ≤ B)
    (hflux : ∀ᵐ y ∂volume.restrict Ωᶜ, g y = c * flux Ω s ψ y) :
    ((∃ u, weak Ω s c f g u) ↔ (∫ x in Ω, f x) = -(∫ y in Ωᶜ, g y)) ∧
    (∀ u w, weak Ω s c f g u → weak Ω s c f g w → ∃ C : ℝ, ∀ᵐ x, u x - w x = C) := by
  have ho := hΩ.1.measurableSet
  have hp := hΩ.1.measure_pos volume hne
  have hr : 0 < volume.real Ω := ENNReal.toReal_pos hp.ne' hb.measure_lt_top.ne
  let _ : CompleteSpace (space Ω s) := (closed ho hp s).completeSpace_coe
  obtain ⟨M,hM⟩ := smooth hψ hval hb
  have hl := F10Green.lap_mem hs hs' hb ho hM
  obtain ⟨L,hL⟩ := construct c ho hf (admissible_smooth hs hs' hb ho hM) hl
  obtain ⟨one,h1⟩ := constant s ho hb.measure_lt_top.ne
  have hz := constant_field h1
  have left (V : space Ω s) : form Ω s c one V = 0 := by
    change c/2 * ⟪field Ω s one,field Ω s V⟫ = 0
    rw [hz,inner_zero_left,mul_zero]
  have right (V : space Ω s) : form Ω s c V one = 0 := by
    change c/2 * ⟪field Ω s V,field Ω s one⟫ = 0
    rw [hz,inner_zero_right,mul_zero]
  have hT : test Ω s g (fun _ => 1) := by
    refine ⟨admissible_rep h1,?_⟩
    simpa [IntegrableOn] using hg.abs
  have he : L one = (∫ x in Ω, f x) + ∫ y in Ωᶜ, g y := by
    rw [hL _ _ h1,test_eq hs hs' hb hΩ hM hf hg hflux hT]
    simp [source]
  obtain ⟨m,hm,hb'⟩ := coercivity hs ho hb hr h1 hc
  obtain ⟨sol,uniq⟩ := F10.compatibility volume Ω f g (form Ω s c) (mean Ω s one)
    L one (mean_one ho hr h1) left right he hm hb'
  have link {U : space Ω s} {u : R → ℝ} (hu : represents Ω s U.val u) :=
    iff_solve hs hs' hb hΩ hM hf hg hflux hL hu
  constructor
  · rw [← sol]
    constructor
    · rintro ⟨u,hu⟩
      obtain ⟨U,hU⟩ := lift hu.1
      exact ⟨U,(link hU).mp hu⟩
    rintro ⟨U,hU⟩
    obtain ⟨u,hu⟩ := U.property
    exact ⟨u,(link (U := U) hu).mpr hU⟩
  intro u w hu hw
  obtain ⟨U,hU⟩ := lift hu.1
  obtain ⟨W,hW⟩ := lift hw.1
  obtain ⟨t,ht⟩ := uniq U W ((link hU).mp hu) ((link hW).mp hw)
  refine unique_field hp hU hW ?_
  have H := congrArg (field Ω s) ht
  rwa [map_sub,map_smul,hz,smul_zero,sub_eq_zero] at H

#print axioms neumann

end NonLocalLib.Application.F10Neumann
