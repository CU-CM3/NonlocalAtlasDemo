module

public import NonLocalLib.Application.P19BondSteps
public import NonLocalLib.Application.P19Translation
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

open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

/-!
# P19 · Directional averages on the zero extension

At a fixed scale r, project onto the bond, translate, then reconstruct
with the radial second-moment identity. In dimension d this is the matrix
convolution with normalized kernel J e⊗e. The input is compactness of
an ordinary fixed L¹ convolution on a bounded body. No estimate uniform
as the scale tends to zero is assumed.
-/

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}

structure Averages (D : Set (Space d)) (σ : Measure (Pair d)) where
  bonds : Bonds σ
  sample : ℝ → Field D →L[ℝ] Lp ℝ 2 σ
  formula : ∀ r u, ∀ᵐ z ∂σ, sample r u z = projection u (move r z)
  back : Lp ℝ 2 σ →L[ℝ] Field D
  reconstruct : ∀ u, back (sample 0 u) = u
  compact : ∀ r : ℝ, 0 < r → IsCompactOperator (back.comp (sample r))
  base : ∀ P : Space d → Prop, (∀ᵐ x ∂volume.restrict D, P x) →
    ∀ᵐ z ∂σ, z.2 ∈ D → P z.2

variable (B : Averages D σ) {R : ℝ} {S : Set (Field D)} {u : Field D}

include B

theorem Averages.height (rp : 0 ≤ R) (hu : u ∈ bounded S R) :
    ∀ᵐ z ∂σ, |projection u z| ≤ R := by
  filter_upwards [B.base _ hu.2,B.bonds.size] with z h hz
  unfold projection
  by_cases e' : z.2 ∈ D
  · rw [indicator_of_mem e']
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hz.1.ne',mul_one]
    exact h e'
  rw [indicator_of_notMem e',inner_zero_left,abs_zero]
  exact rp

theorem Averages.translate_bound (p : Law) (rp : 0 ≤ R) (hu : u ∈ bounded S R)
    {r : ℝ} (pos : 0 < r) (small : r ≤ 1) (i : Integrable (cost p r u) σ) :
    ‖B.sample r u - B.sample 0 u‖^2 ≤
      ((1 + 4 * R^2) / p.f 1) * ∫ z, cost p r u z ∂σ := by
  let C := (1 + 4 * R^2) / p.f 1
  let v := B.sample r u - B.sample 0 u
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) (i.const_mul C) ?_
  have b := B.height rp hu
  have j : ∀ᵐ z ∂σ, |projection u (move r z)| ≤ R :=
    (B.bonds.translate r).quasiMeasurePreserving.ae b
  filter_upwards [B.bonds.size,b,j,B.formula r u,B.formula 0 u,
    Lp.coeFn_sub (B.sample r u) (B.sample 0 u)] with z hz h t a c e'
  change ⟪v z,v z⟫ ≤ C * cost p r u z
  have o : move 0 z = z := by simp [move]
  rw [show v z = _ from e',Pi.sub_apply,a,c,o,Real.inner_apply,← sq]
  exact axial_control p.concave p.increasing p.zero p.pos (mul_pos pos hz.1)
    ((mul_le_of_le_one_right pos.le hz.2).trans small)
    ((abs_sub _ _).trans ((add_le_add t h).trans_eq (two_mul _).symm))

theorem Averages.near (p : Law) (rp : 0 ≤ R) (hu : u ∈ bounded S R)
    {k n : ℕ} (e : k ≤ n) {C : ℝ}
    (i : ∀ r : ℝ, 0 < r → Integrable (cost p r u) σ)
    (j : Integrable (body p (step n) u) σ)
    (bound : (∫ z, body p (step n) u z ∂σ) / step n ≤ C) :
    ‖u - B.back (B.sample (smoothScale k) u)‖^2 ≤
      ‖B.back‖^2 * (((1 + 4 * R^2) / p.f 1) * (2 * smoothScale k * C)) := by
  have h := B.bonds.fixedCost p e u (i _ (step_pos n)) j bound
  have g := B.translate_bound p rp hu (scale_pos k) (scale_le k) (i _ (scale_pos k))
  have h1 := p.pos
  have l := g.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have c := pow_le_pow_left₀ (norm_nonneg _)
    (B.back.le_opNorm (B.sample (smoothScale k) u - B.sample 0 u)) 2
  rw [map_sub,B.reconstruct,norm_sub_rev,mul_pow] at c
  exact c.trans (mul_le_mul_of_nonneg_left l (sq_nonneg _))

omit B in
theorem bounded_sequence [IsFiniteMeasure (volume.restrict D)] {v : ℕ → Field D}
    (hv : ∀ n, v n ∈ bounded S R) : Bornology.IsBounded (range v) := by
  let a := Real.sqrt ((volume.restrict D).real univ * R^2)
  have h (n : ℕ) : ‖v n‖ ≤ a := by
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    refine (integral_mono_ae (L2.integrable_inner _ _) (integrable_const (R^2)) ?_).trans_eq ?_
    · filter_upwards [(hv n).2] with x hx
      rw [real_inner_self_eq_norm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    rw [integral_const,smul_eq_mul]
  refine Metric.isBounded_range_iff.mpr ⟨a+a,fun n m => ?_⟩
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (h n) (h m))

theorem Averages.compactAll [IsFiniteMeasure (volume.restrict D)] (p : Law) (rp : 0 ≤ R)
    {v : ℕ → Field D} (hv : ∀ n, v n ∈ bounded S R) {C : ℝ}
    (i : ∀ n, ∀ r : ℝ, 0 < r → Integrable (cost p r (v n)) σ)
    (j : ∀ n, Integrable (body p (step n) (v n)) σ)
    (bound : ∀ n, (∫ z, body p (step n) (v n) z ∂σ) / step n ≤ C) :
    IsCompact (closure (range v)) := by
  let A := fun k => (B.back.comp (B.sample (smoothScale k))).toLinearMap
  let d := fun k => ‖B.back‖^2 * (((1 + 4 * R^2) / p.f 1) * (2 * smoothScale k * C))
  have lim : Tendsto d atTop (𝓝 0) := by
    have h := (((scale_zero.const_mul 2).mul_const C).const_mul
      ((1 + 4 * R^2) / p.f 1)).const_mul (‖B.back‖^2)
    simpa only [mul_zero,zero_mul] using h
  refine averaging_compact (bounded_sequence hv) A (fun k => B.compact _ (scale_pos k)) lim ?_
  intro k
  filter_upwards [eventually_ge_atTop k] with n hn
  exact B.near p rp (hv n) hn (i n) (j n) (bound n)

#print axioms Averages.compactAll

end NonLocalLib.Application.P19.Steps
end
