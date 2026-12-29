module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import NonLocalLib.Application.P4
public import NonLocalLib.Kernel.MultiplierPassage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · The normalized second moment on the body

Appendix A.2, Lemma 3 in Du, Gunzburger, Lehoucq and Zhou (2013).
Use (4), (10), (13a) and (13b) on the open body and its interaction
region together. A continuous minorant of the influence yields a
uniform lower bound without requiring continuity of the influence.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Uniform lower mass without cone-moment continuity -/

section

/-- The physical space of the linear elastic body. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- A continuous minorant of the radial second moment on short bonds.
The influence field need not be continuous. -/
def floorWeight (r : ℝ) (x y : V) : ℝ := min (dist x y ^ 2) (max (r - dist x y) 0)

theorem floor_nonneg (r : ℝ) (x y : V) : 0 ≤ floorWeight r x y :=
  le_min (sq_nonneg _) (le_max_right ..)

theorem floor_bound {r : ℝ} (hr : 0 < r) (x y : V) : ‖floorWeight r x y‖ ≤ r := by
  rw [Real.norm_eq_abs, abs_of_nonneg (floor_nonneg ..)]
  exact (min_le_right ..).trans (max_le (sub_le_self _ dist_nonneg) hr.le)

theorem floor_cont (r : ℝ) (x : V) : Continuous (floorWeight r x) := by
  unfold floorWeight
  fun_prop

theorem floor_integrable {s : Set V} (hb : Bornology.IsBounded s)
    {r : ℝ} (hr : 0 < r) (x : V) : IntegrableOn (floorWeight r x) s := by
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  exact (integrable_const r).mono' (floor_cont r x).aestronglyMeasurable
    (ae_of_all _ (floor_bound hr x))

theorem neighborhood_mass {s : Set V} (ho : IsOpen s) (hb : Bornology.IsBounded s)
    {r : ℝ} (hr : 0 < r) {x : V} (hx : x ∈ closure s) :
    0 < ∫ y in s, floorWeight r x y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (floor_nonneg r x)) (floor_integrable hb hr x)).mpr
  have op : IsOpen (Function.support (floorWeight r x) ∩ s) :=
    (isOpen_ne_fun (floor_cont r x) continuous_const).inter ho
  apply op.measure_pos volume
  obtain ⟨z, hz, hd⟩ := Metric.mem_closure_iff.mp hx r hr
  have hl : 0 < volume (ball x r ∩ s) :=
    (isOpen_ball.inter ho).measure_pos volume ⟨z, mem_ball.mpr ((dist_comm z x).trans_lt hd), hz⟩
  by_contra hn
  have hs : ball x r ∩ s ⊆ {x} := by
    intro y hy
    change y = x
    by_contra hxy
    have hpos : 0 < dist x y := dist_pos.mpr (Ne.symm hxy)
    have hlt : dist x y < r := (dist_comm x y).trans_lt (mem_ball.mp hy.1)
    have hf : 0 < floorWeight r x y :=
      lt_min (by positivity) (lt_max_of_lt_left (sub_pos.mpr hlt))
    exact hn ⟨y, hf.ne', hy.2⟩
  exact (not_lt_of_ge ((measure_mono hs).trans_eq (measure_singleton _))) hl

/-- Uniform positive mass up to the boundary, using the closed body only
as the compact set of centres. The integral is over the open body itself. -/
theorem floor_uniform {s : Set V} (ho : IsOpen s) (hb : Bornology.IsBounded s)
    {r : ℝ} (hr : 0 < r) :
    ∃ c > 0, ∀ x ∈ s, c ≤ ∫ y in s, floorWeight r x y := by
  have : CompactSpace (closure s) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have : IsFiniteMeasure (volume.restrict s) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have h : Continuous (fun x : closure s => ∫ y in s, floorWeight r x y) := by
    apply continuous_of_dominated
      (F := fun x : closure s => floorWeight r x)
      (fun x => (floor_cont r x).aestronglyMeasurable)
      (fun x => ae_of_all _ (floor_bound hr x)) (integrable_const r)
    filter_upwards with y
    unfold floorWeight
    fun_prop
  obtain ⟨c, hc, hlow⟩ := Kernel.Coercivity.uniform_positive h
    (fun x => neighborhood_mass ho hb hr x.property)
  exact ⟨c, hc, fun x hx => hlow ⟨x, subset_closure hx⟩⟩

#print axioms floor_nonneg
#print axioms floor_bound
#print axioms floor_cont
#print axioms floor_integrable
#print axioms neighborhood_mass
#print axioms floor_uniform

end

/-! ## Uniform row control from the influence law -/

section

variable {s : Set V} {w : V → V → ℝ}
variable {r l M : ℝ}

/-- Conditions on one row at a time. These use only bounded openness
and the nonnegative, nondegenerate L² row hypothesis of Assumptions 1–4.
There is no continuity in the first variable. -/
structure Rows (s : Set V) (w : V → V → ℝ) (r l M : ℝ) : Prop where
  opened : IsOpen s
  bounded : Bornology.IsBounded s
  range_pos : 0 < r
  lower_pos : 0 < l
  cap_pos : 0 < M
  nn : ∀ x ∈ s, ∀ y ∈ s, 0 ≤ w x y
  strong : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ r → l ≤ w x y
  square : ∀ x ∈ s, MemLp (w x) 2 (volume.restrict s)
  cap : ∀ x ∈ s, (∫ y in s, w x y ^ 2) ≤ M

/-- Cauchy–Schwarz written in terms of the actual row moment. -/
theorem row_mass {μ : Measure V} [IsFiniteMeasure μ] {p : V → ℝ}
    (h : MemLp p 2 μ) (hm : (∫ y, p y ^ 2 ∂μ) ≤ M) :
    (∫ y, p y ∂μ) ≤ Real.sqrt (μ.real univ) * Real.sqrt M := by
  have hc : MemLp (fun _ : V => (1 : ℝ)) 2 μ := memLp_const 1
  let u := hc.toLp (fun _ => (1:ℝ))
  let v := h.toLp p
  have hu : (u : V → ℝ) =ᵐ[μ] fun _ => 1 := hc.coeFn_toLp
  have hv : (v : V → ℝ) =ᵐ[μ] p := h.coeFn_toLp
  have ii : (∫ y, p y ∂μ) = ⟪u,v⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu,hv] with y hy hz
    simp [hy,hz]
  have h₁ : ‖u‖ ^ 2 = μ.real univ := by
    rw [← Kernel.BondPassage.l2_square]
    calc
      _ = ∫ _ : V, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hu] with y hy
        simp [hy]
      _ = _ := by simp
  have h₂ : ‖v‖ ^ 2 ≤ M := by
    rw [← Kernel.BondPassage.l2_square]
    apply le_trans _ hm
    exact le_of_eq (integral_congr_ae (hv.pow_const 2))
  rw [ii,← h₁,Real.sqrt_sq (norm_nonneg u)]
  apply (real_inner_le_norm u v).trans
  exact mul_le_mul_of_nonneg_left (by simpa using Real.sqrt_le_sqrt h₂) (norm_nonneg _)

theorem Rows.finite (H : Rows s w r l M) : IsFiniteMeasure (volume.restrict s) :=
  isFiniteMeasure_restrict.mpr H.bounded.measure_lt_top.ne

theorem Rows.mass (H : Rows s w r l M) {x : V} (hx : x ∈ s) :
    (∫ y in s, w x y) ≤ Real.sqrt (volume.real s) * Real.sqrt M := by
  have := H.finite
  simpa [Measure.real] using row_mass (H.square x hx) (H.cap x hx)

theorem Rows.second (H : Rows s w r l M) {x : V} (hx : x ∈ s) :
    IntegrableOn (momentDensity w x) s := by
  have := H.finite
  obtain ⟨D,hD⟩ := Metric.isBounded_iff.mp H.bounded
  refine ((H.square x hx).integrable (by norm_num)).bdd_mul (c := D ^ 2)
    (show Continuous (fun y => dist x y ^ 2) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ:=volume) H.opened.measurableSet] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ dist_nonneg (hD hx hy) _

#print axioms row_mass
#print axioms Rows.finite
#print axioms Rows.mass
#print axioms Rows.second

end

/-! ## Nondegenerate second moment and bounded normalized coefficients -/

section

variable {s : Set V} {w : V → V → ℝ}
variable {r l M : ℝ}

/-- Uniform upper bound in Lemma 3, with the factor 1/3 from (10). -/
def upper (s : Set V) (M : ℝ) : ℝ :=
  diam s ^ 2 * (Real.sqrt (volume.real s) * Real.sqrt M) / 3

theorem Rows.upper (H : Rows s w r l M) {x : V} (hx : x ∈ s) :
    moment (volume.restrict s) w x ≤ upper s M := by
  have := H.finite
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 3)
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.mass hx) (sq_nonneg _))
  rw [← integral_const_mul]
  apply integral_mono_ae (H.second hx)
    (((H.square x hx).integrable (by norm_num)).const_mul _)
  filter_upwards [ae_restrict_mem (μ:=volume) H.opened.measurableSet] with y hy
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem H.bounded hx hy) 2)
    (H.nn x hx y hy)

theorem Rows.lower (H : Rows s w r l M) :
    ∃ c > 0, ∀ x ∈ s, c ≤ moment (volume.restrict s) w x := by
  obtain ⟨b,hb,h⟩ := floor_uniform H.opened H.bounded H.range_pos
  refine ⟨b * l / 3, div_pos (mul_pos hb H.lower_pos) (by norm_num), fun x hx => ?_⟩
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 3)
  apply (mul_le_mul_of_nonneg_right (h x hx) H.lower_pos.le).trans
  rw [← integral_mul_const]
  apply integral_mono_ae ((floor_integrable H.bounded H.range_pos x).mul_const l) (H.second hx)
  filter_upwards [ae_restrict_mem (μ:=volume) H.opened.measurableSet] with y hy
  unfold momentDensity
  by_cases hr : dist x y ≤ r
  · exact mul_le_mul (min_le_left ..) (H.strong x hx y hy hr) H.lower_pos.le (sq_nonneg _)
  · have hz : floorWeight r x y = 0 := by
      rw [floorWeight, max_eq_right (sub_nonpos.mpr (le_of_not_ge hr)),
        min_eq_right (sq_nonneg _)]
    rw [hz,zero_mul]
    exact mul_nonneg (sq_nonneg _) (H.nn x hx y hy)

variable {κ η : V → ℝ} {K A : ℝ}

/-- The coefficient of the squared dilatation trace, (13a). -/
def sigma (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x : V) : ℝ :=
  κ x - η x * moment (volume.restrict s) w x / 3

/-- The normalization is by the square, as in (13b). -/
def tau (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (x : V) : ℝ :=
  sigma s w κ η x / moment (volume.restrict s) w x ^ 2

theorem row_coefficients (H : Rows s w r l M) (hk : ∀ x ∈ s, κ x ∈ Icc 0 K)
    (ha : ∀ x ∈ s, η x ∈ Icc 0 A) {c : ℝ} (hc : 0 < c)
    {x : V} (hx : x ∈ s) (hm : c ≤ moment (volume.restrict s) w x) :
    |sigma s w κ η x| ≤ K + A * upper s M / 3 ∧
    |tau s w κ η x| ≤ (K + A * upper s M / 3) / c ^ 2 := by
  have hp : 0 < moment (volume.restrict s) w x := hc.trans_le hm
  have hkx := hk x hx
  have hax := ha x hx
  have he : |sigma s w κ η x| ≤ K + A * upper s M / 3 := by
    unfold sigma
    have h₀ := mul_nonneg hax.1 hp.le
    have h₁ := mul_le_mul hax.2 (H.upper hx) hp.le (hax.1.trans hax.2)
    exact abs_le.mpr ⟨by linarith [hkx.1,hkx.2],by linarith [hkx.2]⟩
  refine ⟨he, ?_⟩
  rw [tau,abs_div,abs_of_nonneg (sq_nonneg (moment (volume.restrict s) w x))]
  exact div_le_div₀ ((abs_nonneg _).trans he) he (sq_pos_of_pos hc)
    (pow_le_pow_left₀ hc.le hm 2)

-- claim: P4-result-3@1
/-- P4, Appendix A.2, Lemma 3, the two uniform bounds in the registered
statement. We prove these without assuming continuity of a moving cone.
The quantitative estimate for (13b) divides by the square of the lower
bound. The following bound uses (13b) directly. -/
theorem uniform_normalization (H : Rows s w r l M)
    (hk : ∀ x ∈ s, κ x ∈ Icc 0 K) (ha : ∀ x ∈ s, η x ∈ Icc 0 A) :
    ∃ c > 0, ∀ x ∈ s, c ≤ moment (volume.restrict s) w x ∧
      moment (volume.restrict s) w x ≤ upper s M ∧
      |tau s w κ η x| ≤ (K + A * upper s M / 3) / c ^ 2 := by
  obtain ⟨c,hc,h⟩ := H.lower
  exact ⟨c,hc,fun x hx => ⟨h x hx,H.upper hx,(row_coefficients H hk ha hc hx (h x hx)).2⟩⟩

#print axioms Rows.upper
#print axioms Rows.lower
#print axioms row_coefficients
#print axioms uniform_normalization

end

/-! ## A common scale for the two uniform estimates -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

variable {r l M K A : ℝ}

-- claim: P4-result-3@1
/-- Appendix A.2, Lemma 3, as registered. One body-wide lower bound
for φ and one absolute bound for τ. The common constant is chosen
after using (13b) with its squared denominator. No particular
numerical value of the paper's moving-cone minimum is assumed. -/
theorem normalization_bounds (H : Rows s w r l M)
    (hk : ∀ x ∈ s, κ x ∈ Icc 0 K) (ha : ∀ x ∈ s, η x ∈ Icc 0 A) :
    ∃ c > 0, ∀ x ∈ s, c ≤ moment (volume.restrict s) w x ∧
      moment (volume.restrict s) w x ≤ upper s M ∧
      |tau s w κ η x| ≤ (K + A * upper s M / 3) / c := by
  obtain ⟨d,hd,h⟩ := uniform_normalization H hk ha
  have hc := lt_min hd (sq_pos_of_pos hd)
  refine ⟨min d (d ^ 2),hc,fun x hx => ?_⟩
  obtain ⟨hm,hu,ht⟩ := h x hx
  have hs := (row_coefficients H hk ha hd hx hm).1
  exact ⟨(min_le_left ..).trans hm,hu,
    ht.trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans hs) hc (min_le_right ..))⟩

#print axioms normalization_bounds

end

end NonLocalLib.Application.P4.Body
