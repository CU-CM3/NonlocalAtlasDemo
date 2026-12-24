module

public import NonLocalLib.Application.P19SpatialLimit
public import NonLocalLib.Application.P19Compact
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

open NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

/-!
# P19 · A tested force estimate independent of the horizon

Upper-bound increments of the cohesive energy in a test direction
by the current energy and the quadratic bond energy of the test.
Differentiation gives a force estimate without differentiating an
integral or assuming a common Lipschitz constant for the force.
-/

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    {p : Law} {K : ℝ}

theorem Law.dilate (p : Law) {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) :
    p.f ((1+t)*x) ≤ (1+t) * p.f x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,mul_zero,p.zero,mul_zero]
  have y : 0 < 1+t := by positivity
  have q := p.ratio hx (mul_pos y h) (le_mul_of_one_le_left hx
    (le_add_of_nonneg_right ht))
  have i : (1+t) * (x / ((1+t)*x)) = 1 := by field_simp
  have j := mul_le_mul_of_nonneg_left q y.le
  rw [← mul_assoc,i,one_mul] at j
  exact j

theorem Law.perturb (p : Law) (upper : ∀ x : ℝ, 0 ≤ x → p.f x ≤ K*x)
    (a b s l : ℝ) (small : |s| ≤ 1) (hl : 0 < l) :
    p.f ((a+s*b)^2/l) ≤ p.f (a^2/l) +
      |s| * (p.f (a^2/l) + 2*K*(b^2/l)) := by
  have o : (a+s*b)^2 ≤ (1+|s|)*a^2 + 2*|s| * b^2 := by
    have i := mul_nonneg (mul_nonneg (abs_nonneg s) (sub_nonneg.mpr small)) (sq_nonneg b)
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h] at i ⊢
      linarith only [i,mul_nonneg h (sq_nonneg (a-b))]
    rw [abs_of_nonpos h] at i ⊢
    linarith only [i,mul_nonneg (neg_nonneg.mpr h) (sq_nonneg (a+b))]
  have q : (a+s*b)^2/l ≤ (1+|s|)*(a^2/l) + 2*|s| * (b^2/l) := by
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right o hl.le
  have c := p.increasing (div_nonneg (sq_nonneg _) hl.le) (by rw [mem_Ici]; positivity) q
  refine c.trans ((p.subadd (by positivity) (by positivity)).trans ?_)
  refine (add_le_add (p.dilate (by positivity) (abs_nonneg s))
    (upper _ (by positivity))).trans_eq ?_
  ring

def axialDifference (r : ℝ) (v : Field D) (z : Pair d) :=
  projection v (move r z) - projection v z

def quadratic (r : ℝ) (v : Field D) (z : Pair d) :=
  (axialDifference r v z)^2 / (r * ‖z.1‖)

def fullEnergy (σ : Measure (Pair d)) (p : Law) (r : ℝ) (u : Field D) :=
  (∫ z, cost p r u z ∂σ) / r

def quadraticEnergy (σ : Measure (Pair d)) (r : ℝ) (u : Field D) :=
  (∫ z, quadratic r u z ∂σ) / r

theorem Averages.linear (B : Averages D σ) (r s : ℝ) (u v : Field D) :
    ∀ᵐ z ∂σ, projection (u+s • v) (move r z) =
      projection u (move r z) + s * projection v (move r z) := by
  filter_upwards [B.formula r u,B.formula r v,B.formula r (u+s • v),
    Lp.coeFn_add (B.sample r u) (s • B.sample r v),Lp.coeFn_smul s (B.sample r v)]
      with z i j k l m
  rw [← i,← j,← k,map_add,map_smul,l,Pi.add_apply,m,Pi.smul_apply,smul_eq_mul]

theorem Averages.increments (B : Averages D σ) (r s : ℝ) (u v : Field D) :
    ∀ᵐ z ∂σ, axialDifference r (u+s • v) z =
      axialDifference r u z + s * axialDifference r v z := by
  filter_upwards [B.linear r s u v,B.linear 0 s u v] with z h j
  rw [show move 0 z = z by simp [move]] at j
  unfold axialDifference
  rw [h,j]
  ring

theorem Averages.change (B : Averages D σ)
    (upper : ∀ x : ℝ, 0 ≤ x → p.f x ≤ K*x) {r : ℝ} (pos : 0 < r)
    (i : ∀ u : Field D, Integrable (cost p r u) σ)
    (u v : Field D) (j : Integrable (quadratic r v) σ) {s : ℝ} (small : |s| ≤ 1) :
    fullEnergy σ p r (u+s • v) ≤ fullEnergy σ p r u +
      |s| * (fullEnergy σ p r u + 2*K*quadraticEnergy σ r v) := by
  let g := fun z => cost p r u z + |s| * (cost p r u z + 2*K*quadratic r v z)
  have ig := (i u).add (((i u).add (j.const_mul (2*K))).const_mul |s|)
  have h : (∫ z, cost p r (u+s • v) z ∂σ) ≤ ∫ z, g z ∂σ := by
    refine integral_mono_ae (i _) ig ?_
    filter_upwards [B.bonds.size,B.increments r s u v] with z hz he
    change p.f ((axialDifference r (u+s • v) z)^2 / (r * ‖z.1‖)) ≤ _
    rw [he]
    exact p.perturb upper _ _ _ _ small (mul_pos pos hz.1)
  have q := div_le_div_of_nonneg_right h pos.le
  unfold g at q
  have base : Integrable (fun z => cost p r u z + 2*K*quadratic r v z) σ :=
    (i u).add (j.const_mul (2*K))
  rw [integral_add (i u) (base.const_mul |s|),
    integral_const_mul,integral_add (i u) (j.const_mul (2*K)),integral_const_mul] at q
  refine q.trans_eq ?_
  unfold fullEnergy quadraticEnergy
  ring

theorem slope_estimate {F : ℝ → ℝ} {a M : ℝ} (diff : HasDerivAt F a 0)
    (inc : ∀ h : ℝ, |h| ≤ 1 → F h ≤ F 0 + |h| * M) : |a| ≤ M := by
  have q := diff.tendsto_slope_zero
  have close : ∀ᶠ s : ℝ in 𝓝 0, |s| ≤ 1 := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with s hs
    exact abs_le.mpr hs
  apply abs_le.mpr
  constructor
  · apply ge_of_tendsto (q.mono_left (nhdsLT_le_nhdsNE 0))
    filter_upwards [self_mem_nhdsWithin,close.filter_mono nhdsWithin_le_nhds] with s hs h
    have e : s < 0 := hs
    rw [zero_add,smul_eq_mul,← div_eq_inv_mul,le_div_iff_of_neg e]
    have i := inc s h
    rw [abs_of_neg e] at i
    linarith only [i]
  apply le_of_tendsto (q.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin,close.filter_mono nhdsWithin_le_nhds] with s hs h
  have e : 0 < s := hs
  rw [zero_add,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀ e]
  have i := inc s h
  rw [abs_of_pos e] at i
  linarith only [i]

theorem Averages.force (B : Averages D σ)
    (upper : ∀ x : ℝ, 0 ≤ x → p.f x ≤ K*x) {r : ℝ} (pos : 0 < r)
    (i : ∀ u : Field D, Integrable (cost p r u) σ)
    (u v g : Field D) (j : Integrable (quadratic r v) σ)
    (diff : HasFDerivAt (fullEnergy σ p r) (innerSL ℝ g) u) :
    |⟪g,v⟫| ≤ fullEnergy σ p r u + 2*K*quadraticEnergy σ r v := by
  have d : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add u
  have h : HasFDerivAt (fullEnergy σ p r) (innerSL ℝ g) (u + (0:ℝ) • v) := by simpa using diff
  apply slope_estimate (h.comp_hasDerivAt 0 d)
  intro s hs
  simp only [Function.comp_apply,zero_smul,add_zero]
  exact B.change upper pos i u v j hs

#print axioms Averages.force

end NonLocalLib.Application.P19.Steps
end
