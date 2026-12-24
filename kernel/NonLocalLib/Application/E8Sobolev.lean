module

public import NonLocalLib.Application.E8Collar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E8 · Critical embedding and duality by increments

Bonforte, Sire and Vázquez (2015), (93), (101), (123)–(124),
PDF pp. 29, 30 and 35. The critical exponent needs d > 2s.
The proof uses no Green potential estimate. A level-set argument
bounds the whole-space critical moment first for truncations.
Fatou then supplies critical integrability. Restriction to a
finite-volume domain gives every smaller positive exponent.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Sobolev
open Real MeasureTheory Filter Set Metric Module E12Energy E6Coercivity E8Collar
open scoped ENNReal Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {u v : X → ℝ} {p q r K b : ℝ}

def momentNorm (ν : Measure X) (q : ℝ) (u : X → ℝ) := powerMass ν q u ^ q⁻¹

def Member (ν : Measure X) (q : ℝ) (u : X → ℝ) : Prop :=
  Measurable u ∧ Integrable (fun x => |u x|^q) ν

theorem mass_nn (ν : Measure X) (q : ℝ) (u : X → ℝ) : 0 ≤ powerMass ν q u :=
  integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) _

theorem norm_nn (ν : Measure X) (q : ℝ) (u : X → ℝ) : 0 ≤ momentNorm ν q u :=
  rpow_nonneg (mass_nn _ _ _) _

theorem norm_power (hq : 0 < q) (ν : Measure X) (u : X → ℝ) :
    momentNorm ν q u ^ q = powerMass ν q u := by
  rw [momentNorm,← rpow_mul (mass_nn _ _ _),inv_mul_cancel₀ hq.ne',rpow_one]

theorem scale_bound {x t : ℝ} (hq : 0 < q) (hr : q ≤ r) (ht : 0 < t) :
    |x|^q ≤ t^q * (1 + |x|^r / t^r) := by
  have h0 : 0 < t^q := rpow_pos_of_pos ht _
  rw [← div_le_iff₀' h0,← div_rpow (abs_nonneg _) ht.le,← div_rpow (abs_nonneg _) ht.le]
  rcases le_total (|x|/t) 1 with h|h
  · exact (rpow_le_one (by positivity) h hq.le).trans (le_add_of_nonneg_right (by positivity))
  · exact (rpow_le_rpow_of_exponent_le h hr).trans (le_add_of_nonneg_left zero_le_one)

def volumeFactor (ν : Measure X) (q : ℝ) := (ν.real univ + 1)^q⁻¹

theorem lower_exponent [IsFiniteMeasure ν] (hq : 0 < q) (hr : q ≤ r)
    (hu : Member ν r u) :
    Member ν q u ∧ momentNorm ν q u ≤ volumeFactor ν q * momentNorm ν r u := by
  have hr' := hq.trans_le hr
  have hm : Measurable (fun x => |u x|^q) :=
    (continuous_abs.measurable.comp hu.1).pow_const _
  have hi : Integrable (fun x => |u x|^q) ν := by
    refine ((integrable_const (1:ℝ)).add hu.2).mono' hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]
    simpa only [Pi.add_apply,one_rpow,one_mul,div_one] using scale_bound (x := u x) hq hr one_pos
  refine ⟨⟨hu.1,hi⟩,?_⟩
  let t := momentNorm ν r u
  have h0 : 0 ≤ t := norm_nn _ _ _
  have he : t^r = powerMass ν r u := norm_power hr' _ _
  rcases h0.eq_or_lt with hz|ht
  · have hw : powerMass ν r u = 0 := he.symm.trans (by rw [← hz,zero_rpow hr'.ne'])
    have hx := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
      rpow_nonneg (abs_nonneg _) _) hu.2).mp hw
    have hq' : powerMass ν q u = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ =>
        rpow_nonneg (abs_nonneg _) _) hi).mpr ?_
      filter_upwards [hx] with x h
      change |u x|^q = 0
      change |u x|^r = 0 at h
      rw [(rpow_eq_zero (abs_nonneg _) hr'.ne').mp h,zero_rpow hq.ne']
    rw [momentNorm,hq',zero_rpow (inv_pos.mpr hq).ne']
    exact mul_nonneg (rpow_nonneg (by positivity) _) (norm_nn _ _ _)
  have h1 := rpow_pos_of_pos ht r
  have hb : powerMass ν q u ≤ (ν.real univ + 1) * t^q := by
    have hh := integral_mono hi (((integrable_const (1:ℝ)).add
      (hu.2.div_const (t^r))).const_mul (t^q)) (fun x => scale_bound (x := u x) hq hr ht)
    simp only [Pi.add_apply] at hh
    unfold powerMass at he
    rw [integral_const_mul,integral_add (integrable_const _) (hu.2.div_const _),
      integral_const,smul_eq_mul,mul_one,integral_div,← he,div_self h1.ne',mul_comm] at hh
    exact hh
  apply (rpow_le_rpow (mass_nn _ _ _) hb (inv_nonneg.mpr hq.le)).trans_eq
  rw [mul_rpow (by positivity) (by positivity),← rpow_mul ht.le,mul_inv_cancel₀ hq.ne',rpow_one]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {f : E → ℝ} {σ a : ℝ}

/-- Critical Lebesgue exponent, with σ = 2s. -/
def critical (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (σ : ℝ) :=
  2 * (finrank ℝ E:ℝ) / ((finrank ℝ E:ℝ) - σ)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem quadratic (σ : ℝ) (f : E → ℝ) :
    Lower f (density 2 ((finrank ℝ E:ℝ)+σ) f) 2 σ 4 := by
  refine ⟨dens_nn _ _ _,?_⟩
  intro x y hxy
  have h : x ≠ y := by rintro rfl; linarith [abs_nonneg (f x)]
  have ht := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hb : |f x| ≤ 2*|f x-f y| := by linarith [abs_sub_abs_le_abs_sub (f x) (f y)]
  have he := rpow_le_rpow (abs_nonneg _) hb (show (0:ℝ) ≤ 2 by norm_num)
  apply he.trans_eq
  simp only [density,radial,rpow_neg ht.le,rpow_two]
  field_simp
  ring

def truncate (n : ℕ) (f : E → ℝ) (x : E) := min |f x| ((n:ℝ)+1)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] in
theorem truncate_abs (n : ℕ) (f : E → ℝ) (x : E) :
    |truncate n f x| ≤ |f x| ∧ |truncate n f x| ≤ (n:ℝ)+1 := by
  have h : 0 ≤ truncate n f x := le_min (abs_nonneg _) (by positivity)
  rw [abs_of_nonneg h]
  exact ⟨min_le_left _ _, min_le_right _ _⟩

omit [Nontrivial E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] in
theorem truncate_density (n : ℕ) (a : ℝ) (f : E → ℝ) (z : E × E) :
    density 2 a (truncate n f) z ≤ density 2 a f z := by
  unfold density
  apply mul_le_mul_of_nonneg_left _ (rad_nn _ _)
  have h (x y c : ℝ) : |min x c - min y c| ≤ |x-y| := by
    simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using
      abs_min_sub_min_le_max x c y c
  exact rpow_le_rpow (abs_nonneg _) ((h _ _ _).trans
    (abs_abs_sub_abs_le_abs_sub _ _)) (by norm_num)

omit [Nontrivial E] [μ.IsAddHaarMeasure] in
theorem truncate_int (hf : Space μ 2 a f) (hr : 2 ≤ r) (n : ℕ) :
    Integrable (fun x => |truncate n f x|^r) μ ∧
    Integrable (density 2 a (truncate n f)) (μ.prod μ) := by
  have hm := hf.measurable
  have ht : Measurable (truncate n f) := by unfold truncate; fun_prop
  have h1 : Measurable (fun x => |truncate n f x|^r) := by fun_prop
  have h2 : Measurable (density 2 a (truncate n f)) := by unfold density radial; fun_prop
  constructor
  · refine (hf.finite.mul_const (((n:ℝ)+1)^(r-2))).mono' h1.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have hd := sub_nonneg.mpr hr
    have he := rpow_add_of_nonneg (abs_nonneg (truncate n f x))
      (show (0:ℝ) ≤ 2 by norm_num) hd
    rw [show (2:ℝ)+(r-2)=r by ring] at he
    rw [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _),he]
    exact mul_le_mul (rpow_le_rpow (abs_nonneg _) (truncate_abs n f x).1 (by norm_num))
      (rpow_le_rpow (abs_nonneg _) (truncate_abs n f x).2 hd) (by positivity) (by positivity)
  · refine hf.seminorm.mono' h2.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (dens_nn _ _ _ _)]
    exact truncate_density n a f z

def sobolevFactor (μ : Measure E) (σ : ℝ) := coeff μ (critical E σ) σ 4 ^ (2:ℝ)⁻¹

omit [Nontrivial E] [BorelSpace E] in
theorem factor_positive (μ : Measure E) [μ.IsAddHaarMeasure] (σ : ℝ) :
    0 < sobolevFactor μ σ :=
  rpow_pos_of_pos (coeff_pos μ _ _ (by norm_num)) _

theorem whole (hσ : 0 < σ) (hN : σ < (finrank ℝ E:ℝ))
    (hf : Space μ 2 ((finrank ℝ E:ℝ)+σ) f) :
    Member μ (critical E σ) f ∧
    momentNorm μ (critical E σ) f ≤ sobolevFactor μ σ *
      part μ 2 ((finrank ℝ E:ℝ)+σ) f ^ (2:ℝ)⁻¹ := by
  let r := critical E σ
  let b := 1 - σ/(finrank ℝ E:ℝ)
  let a := (finrank ℝ E:ℝ) + σ
  let T := part μ 2 a f
  let C := coeff μ r σ 4
  have hn := hσ.trans hN
  have hgap := sub_pos.mpr hN
  have hb : 0 < b := sub_pos.mpr ((div_lt_one hn).mpr hN)
  have hr : 2 < r := by
    unfold r critical
    rw [lt_div_iff₀ hgap]
    linarith
  have hr' := zero_lt_two.trans hr
  have hT : 0 ≤ T := integral_nonneg (dens_nn _ _ _)
  have hC : 0 < C := coeff_pos μ _ _ (by norm_num)
  have he : r-2 = r*(σ/(finrank ℝ E:ℝ)) := by
    unfold r critical
    field_simp
    ring
  have hx : r⁻¹ = b * (2:ℝ)⁻¹ := by
    unfold r critical b
    field_simp
  have h (n : ℕ) := truncate_int hf hr.le n
  have h1 (n : ℕ) : powerMass μ r (truncate n f) ≤ (C*T)^b⁻¹ := by
    have hy := (quadratic σ (truncate n f)).coercive hr' hσ hN
      (by norm_num) he (h n).1 (h n).2
    have ht : powerMass μ r (truncate n f) ^ b ≤ C*T :=
      hy.trans (mul_le_mul_of_nonneg_left
        (integral_mono (h n).2 hf.seminorm (truncate_density n a f)) hC.le)
    have hz := rpow_le_rpow (rpow_nonneg (mass_nn _ _ _) _) ht (inv_nonneg.mpr hb.le)
    rwa [← rpow_mul (mass_nn _ _ _),mul_inv_cancel₀ hb.ne',rpow_one] at hz
  have hl (x : E) : Tendsto (fun n => |truncate n f x|^r) atTop (𝓝 (|f x|^r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |f x|)] with n hn'
    simp [truncate,min_eq_left (hn'.trans (le_add_of_nonneg_right zero_le_one))]
  have hm : Measurable (fun x => |f x|^r) :=
    (continuous_abs.measurable.comp hf.measurable).pow_const _
  obtain ⟨hi,_⟩ := bounded_limit (fun n => (h n).1) (fun _ _ => rpow_nonneg (abs_nonneg _) _)
    h1 tendsto_const_nhds hm hl
  refine ⟨⟨hf.measurable,hi⟩,?_⟩
  have hy := (quadratic σ f).coercive hr' hσ hN (by norm_num) he hi hf.seminorm
  change powerMass μ r f ^ r⁻¹ ≤ C^(2:ℝ)⁻¹ * T^(2:ℝ)⁻¹
  rw [hx,rpow_mul (mass_nn _ _ _),← mul_rpow hC.le hT]
  exact rpow_le_rpow (rpow_nonneg (mass_nn _ _ _) _) hy (by norm_num)

theorem Member.memLp (hu : Member ν q u) (hq : 0 < q) : MemLp u (ENNReal.ofReal q) ν := by
  rw [← integrable_norm_rpow_iff hu.1.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top]
  simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq.le] using hu.2

theorem holder (hq : q.HolderConjugate r) (hu : Member ν q u) (hv : Member ν r v) :
    Integrable (fun x => u x * v x) ν ∧
    |∫ x, u x * v x ∂ν| ≤ momentNorm ν q u * momentNorm ν r v := by
  constructor
  · refine ((hu.2.div_const q).add (hv.2.div_const r)).mono'
      (hu.1.mul hv.1).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact Real.young_inequality_of_nonneg (abs_nonneg _) (abs_nonneg _) hq
  · rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    simp only [norm_mul]
    simpa only [momentNorm,powerMass,Real.norm_eq_abs,one_div] using
      integral_mul_norm_le_Lp_mul_Lq hq (hu.memLp hq.pos) (hv.memLp hq.symm.pos)

def witness (q : ℝ) (u : X → ℝ) (x : X) :=
  if u x < 0 then -|u x|^(q-1) else |u x|^(q-1)

theorem witness_meas (hu : Measurable u) (q : ℝ) : Measurable (witness q u) := by
  unfold witness
  exact Measurable.ite (measurableSet_lt hu measurable_const)
    (((continuous_abs.measurable.comp hu).pow_const _).neg)
      ((continuous_abs.measurable.comp hu).pow_const _)

omit [MeasurableSpace X] in
theorem witness_abs (u : X → ℝ) (q : ℝ) (x : X) :
    |witness q u x| = |u x|^(q-1) := by
  unfold witness
  split <;> simp only [abs_neg,abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)]

omit [MeasurableSpace X] in
theorem witness_identity (hq : 1 ≤ q) (u : X → ℝ) (x : X) :
    u x * witness q u x = |u x|^q := by
  have ht := rpow_add_of_nonneg (abs_nonneg (u x))
    (show (0:ℝ) ≤ 1 by norm_num) (sub_nonneg.mpr hq)
  rw [show (1:ℝ)+(q-1)=q by ring,rpow_one] at ht
  rw [witness,ht]
  split
  next h => rw [abs_of_neg h,mul_neg,neg_mul]
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

theorem witness_integral (hq : 1 ≤ q) (ν : Measure X) (u : X → ℝ) :
    |∫ x, u x * witness q u x ∂ν| = powerMass ν q u := by
  simp_rw [witness_identity hq]
  exact abs_of_nonneg (mass_nn ν q u)

theorem witness_pair (hq : q.HolderConjugate r) (hu : Member ν q u) :
    Member ν r (witness q u) ∧ momentNorm ν r (witness q u) = powerMass ν q u ^ r⁻¹ := by
  have he : (fun x => |witness q u x|^r) = fun x => |u x|^q := by
    funext x
    rw [witness_abs,← rpow_mul (abs_nonneg _),hq.sub_one_mul_conj]
  refine ⟨⟨witness_meas hu.1 q,by rw [he]; exact hu.2⟩,?_⟩
  unfold momentNorm powerMass
  rw [he]

/-- Define the dual norm bound by the action on energy vectors, so the
realization of a negative Sobolev space by a spectral operator is separate. -/
def Functional (ν : Measure X) (H : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ)
    (v : X → ℝ) (D : ℝ) : Prop :=
  ∀ u, H u → Integrable (fun x => u x * v x) ν ∧
    |∫ x, u x * v x ∂ν| ≤ D * N u

def Primal (ν : Measure X) (H : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ) (q K : ℝ) : Prop :=
  ∀ u, H u → momentNorm ν q u ≤ K * N u

def Dual (ν : Measure X) (H : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ) (r K : ℝ) : Prop :=
  ∀ v, Member ν r v → Functional ν H N v (K * momentNorm ν r v)

/-- Testing every essential bound B is the endpoint r = ∞ estimate. -/
def DualBounded (ν : Measure X) (H : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ) (K : ℝ) : Prop :=
  ∀ v, Measurable v → ∀ B : ℝ, 0 ≤ B → (∀ᵐ x ∂ν, |v x| ≤ B) → Functional ν H N v (K*B)

variable {H : (X → ℝ) → Prop} {N : (X → ℝ) → ℝ}

theorem duality (hq : q.HolderConjugate r)
    (h : ∀ u, H u → Member ν q u) (hN : ∀ u, H u → 0 ≤ N u) (hK : 0 ≤ K) :
    Primal ν H N q K ↔ Dual ν H N r K := by
  constructor
  · intro hp v hv u hu
    obtain ⟨hi,he⟩ := holder hq (h u hu) hv
    refine ⟨hi,he.trans ?_⟩
    exact (mul_le_mul_of_nonneg_right (hp _ hu) (norm_nn _ _ _)).trans_eq (by ring)
  · intro hd u hu
    obtain ⟨hv,he⟩ := witness_pair hq (h u hu)
    have hh := (hd _ hv u hu).2
    rw [witness_integral hq.lt.le,he] at hh
    rcases (mass_nn ν q u).eq_or_lt with hz|hz
    · rw [momentNorm,← hz,zero_rpow (inv_ne_zero hq.pos.ne')]
      exact mul_nonneg hK (hN u hu)
    apply (mul_le_mul_iff_left₀ (rpow_pos_of_pos hz r⁻¹)).mp
    rw [momentNorm,← rpow_add hz,hq.inv_add_inv_eq_one,rpow_one]
    exact hh.trans_eq (by ring)

theorem endpoint (h : ∀ u, H u → Member ν 1 u) (K : ℝ) :
    Primal ν H N 1 K ↔ DualBounded ν H N K := by
  constructor
  · intro hp v hv B hB hb u hu
    have hi : Integrable (fun x => |u x|) ν := by simpa using (h u hu).2
    have h1 : ∀ᵐ x ∂ν, ‖u x * v x‖ ≤ |u x| * B := by
      filter_upwards [hb] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    refine ⟨(hi.mul_const _).mono' ((h u hu).1.mul hv).aestronglyMeasurable h1,?_⟩
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le (hi.mul_const B) h1).trans
    rw [integral_mul_const]
    have ht : (∫ x, |u x| ∂ν) ≤ K*N u := by
      simpa [momentNorm,powerMass] using hp _ hu
    exact (mul_le_mul_of_nonneg_right ht hB).trans_eq (by ring)
  · intro hd u hu
    have h1 : ∀ᵐ x ∂ν, |witness 1 u x| ≤ 1 := Eventually.of_forall fun x => by
      simp [witness_abs]
    have hh := (hd _ (witness_meas (h u hu).1 1) 1 zero_le_one h1 _ hu).2
    rw [witness_integral le_rfl,mul_one] at hh
    simpa only [momentNorm,inv_one,rpow_one] using hh

/-- The energy norm of a Dirichlet realization supplies an extension
with controlled difference energy. For the restricted operator this
can be the zero extension. -/
structure Energy (μ : Measure E) (Ω : Set E) (σ B : ℝ)
    (H : (E → ℝ) → Prop) (N : (E → ℝ) → ℝ) : Prop where
  constant : 0 < B
  positive : ∀ u, H u → 0 ≤ N u
  measurable : ∀ u, H u → Measurable u
  realize : ∀ u, H u → ∃ v, v =ᵐ[μ.restrict Ω] u ∧
    Space μ 2 ((finrank ℝ E:ℝ)+σ) v ∧
    part μ 2 ((finrank ℝ E:ℝ)+σ) v ^ (2:ℝ)⁻¹ ≤ B * N u

structure Estimates (ν : Measure X) (H : (X → ℝ) → Prop) (N : (X → ℝ) → ℝ)
    (q K : ℝ) : Prop where
  positive : 0 < K
  member : ∀ u, H u → Member ν q u
  primal : Primal ν H N q K
  dual : ∀ r, q.HolderConjugate r → Dual ν H N r K
  endpoint : q = 1 → DualBounded ν H N K
  equivalence : ∀ A, 0 ≤ A → ∀ r, q.HolderConjugate r →
    (Primal ν H N q A ↔ Dual ν H N r A)
  atOne : q = 1 → ∀ A, Primal ν H N q A ↔ DualBounded ν H N A

variable {Ω : Set E} {B : ℝ} {H₀ : (E → ℝ) → Prop} {N₀ : (E → ℝ) → ℝ}

omit [Nontrivial E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E]
    [NormedSpace ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
theorem restrict_norm {v : E → ℝ} (hq : 0 < q) (hv : Member μ q v)
    (hu : Measurable f) (he : v =ᵐ[μ.restrict Ω] f) :
    Member (μ.restrict Ω) q f ∧ momentNorm (μ.restrict Ω) q f ≤ momentNorm μ q v := by
  have hm : μ.restrict Ω ≤ μ := Measure.restrict_le_self
  have hh : (fun x => |v x|^q) =ᵐ[μ.restrict Ω] (fun x => |f x|^q) := by
    filter_upwards [he] with x hx
    exact congrArg (fun z : ℝ => |z|^q) hx
  refine ⟨⟨hu,(hv.2.mono_measure hm).congr hh⟩,?_⟩
  unfold momentNorm powerMass
  rw [← integral_congr_ae hh]
  exact rpow_le_rpow (mass_nn _ _ _) (integral_mono_measure hm
    (Eventually.of_forall fun x => rpow_nonneg (abs_nonneg (v x)) q) hv.2) (inv_nonneg.mpr hq.le)

-- claim: E8-t7-5@2
/-- Critical embedding for d > σ = 2s and every lower positive
exponent. The same-constant equivalence only uses Banach duality
when q ≥ 1, including q = 1 with its essential-supremum dual. -/
theorem embedding (hσ : 0 < σ) (hN : σ < (finrank ℝ E:ℝ))
    (hΩ : μ Ω ≠ ⊤) (h : Energy μ Ω σ B H₀ N₀) :
    ∀ q : ℝ, 0 < q → q ≤ critical E σ →
      ∃ K, Estimates (μ.restrict Ω) H₀ N₀ q K := by
  intro q hq hr
  let ν := μ.restrict Ω
  have : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr hΩ⟩
  let K := volumeFactor ν q * (sobolevFactor μ σ * B)
  have hk : 0 < K := mul_pos (rpow_pos_of_pos (by positivity) _)
    (mul_pos (factor_positive _ _) h.constant)
  have hp (u : E → ℝ) (hu : H₀ u) : Member ν q u ∧ momentNorm ν q u ≤ K * N₀ u := by
    obtain ⟨v,hv,hv',hB⟩ := h.realize u hu
    obtain ⟨hw,hw'⟩ := whole hσ hN hv'
    obtain ⟨hm,hm'⟩ := restrict_norm (hq.trans_le hr) hw (h.measurable u hu) hv
    obtain ⟨hi,hi'⟩ := lower_exponent hq hr hm
    refine ⟨hi,hi'.trans ?_⟩
    have h0 := hw'.trans (mul_le_mul_of_nonneg_left hB (factor_positive _ _).le)
    have h1 := hm'.trans h0
    have h2 : 0 ≤ volumeFactor ν q := rpow_nonneg (by positivity) _
    exact (mul_le_mul_of_nonneg_left h1 h2).trans_eq (by unfold K; ring)
  have hr' : ∀ u, H₀ u → Member ν q u := fun u hu => (hp u hu).1
  have hq' : Primal ν H₀ N₀ q K := fun u hu => (hp u hu).2
  refine ⟨K,hk,hr',hq',fun _ hs => (duality hs hr' h.positive hk.le).mp hq',?_,
    fun _ ha _ hs => duality hs hr' h.positive ha,?_⟩
  · rintro rfl
    exact (endpoint hr' K).mp hq'
  · rintro rfl A
    exact endpoint hr' A

/-- A sufficient condition for the extension premise expressed solely
in terms of the intrinsic Sobolev norm and the domain geometry. -/
theorem by_fold (hΩ : MeasurableSet Ω) {U : Set E} {r : E → E} {d L C s : ℝ}
    (h : Fold μ Ω U r d L C) (hs : s ∈ Ioo (0:ℝ) 1) (hB : 0 < B)
    (hN : ∀ u, H₀ u → 0 ≤ N₀ u)
    (hu : ∀ u, H₀ u → Space (μ.restrict Ω) 2 (order E s 2) u ∧
      magnitude (μ.restrict Ω) 2 (order E s 2) u ≤ B * N₀ u) :
    ∃ D, Energy μ Ω (s*2) D H₀ N₀ := by
  obtain ⟨A,hA,ha⟩ := extension h hs one_lt_two
  refine ⟨A*B,mul_pos hA hB,hN,fun u hx => (hu u hx).1.measurable,?_⟩
  intro u hx
  obtain ⟨hb,hc⟩ := hu u hx
  obtain ⟨v,hv,h1,h2⟩ := ha u hb
  refine ⟨v,(ae_restrict_mem hΩ).mono fun _ h' => hv h',h1,?_⟩
  have hd := h2.trans (mul_le_mul_of_nonneg_left hc hA.le)
  rw [mul_assoc]
  exact le_trans (rpow_le_rpow (integral_nonneg (dens_nn _ _ _))
    (le_add_of_nonneg_left (mass_nn _ _ _)) (by norm_num)) hd


/-- The restricted energy realization, using the zero extension as
the representative. No extension constant or domain inequality is
required for this specialization. -/
theorem restricted (hσ : 0 < σ) (hN : σ < (finrank ℝ E:ℝ))
    (hΩ : μ Ω ≠ ⊤) :
    let a := (finrank ℝ E:ℝ) + σ
    let H := fun u : E → ℝ => Space μ 2 a u ∧ ∀ᵐ x ∂μ.restrict Ωᶜ, u x = 0
    let N := fun u => part μ 2 a u ^ (2:ℝ)⁻¹
    ∀ q : ℝ, 0 < q → q ≤ critical E σ →
      ∃ K, Estimates (μ.restrict Ω) H N q K := by
  intro a H N
  refine embedding hσ hN hΩ (B := 1) ⟨one_pos,?_,fun _ h => h.1.measurable,?_⟩
  · intro u _
    exact rpow_nonneg (integral_nonneg (dens_nn _ _ _)) _
  · intro u h
    exact ⟨u,EventuallyEq.rfl,h.1,by simpa only [one_mul] using (le_refl (N u))⟩

/-- With a fold, the whole embedding holds in the intrinsic space. -/
theorem intrinsic (hΩ : MeasurableSet Ω) (hfin : μ Ω ≠ ⊤)
    {U : Set E} {r : E → E} {d L C s : ℝ}
    (h : Fold μ Ω U r d L C) (hs : s ∈ Ioo (0:ℝ) 1)
    (hn : s*2 < (finrank ℝ E:ℝ)) :
    let a := order E s 2
    ∀ q : ℝ, 0 < q → q ≤ critical E (s*2) →
      ∃ K, Estimates (μ.restrict Ω) (Space (μ.restrict Ω) 2 a)
        (magnitude (μ.restrict Ω) 2 a) q K := by
  intro a
  obtain ⟨D,hd⟩ := by_fold (H₀ := Space (μ.restrict Ω) 2 a)
    (N₀ := magnitude (μ.restrict Ω) 2 a) hΩ h hs (B := 1) one_pos
    (fun _ _ => rpow_nonneg (total_nonneg _ _ _ _) _)
    (fun _ hu => ⟨hu,by rw [one_mul]⟩)
  exact embedding (mul_pos hs.1 zero_lt_two) hn hfin hd

#print axioms restricted
#print axioms intrinsic
#print axioms embedding
#print axioms by_fold

end NonLocalLib.Application.E8Sobolev
