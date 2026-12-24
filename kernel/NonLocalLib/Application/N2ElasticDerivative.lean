module

public import NonLocalLib.Application.N2ElasticKorn
public import NonLocalLib.Application.N2CellEnergy
public import NonLocalLib.Application.N2ElasticTensor
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

omit [Nontrivial E] in
section

/-- Directional derivative with the weak gradient coordinates. -/
def directional (U : Jet E) (z : E) := project U.2 z

theorem directional_cont (z : E) : Continuous (fun U : Jet E => directional U z) := by
  unfold directional project
  apply continuous_finsetSum
  intro i _
  exact (continuous_const (y := ⟪axis i,z⟫)).smul ((continuous_apply i).comp continuous_snd)

theorem directional_ae (h : Interior Ω u) (z : E) :
    ⇑(directional (jet h) z) =ᵐ[volume] fun x => fderiv ℝ u x z := by
  let d := (jet h).2
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => ⟪axis i,z⟫ • d i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul ⟪axis i,z⟫ (d i)),
    ae_all_iff.mpr fun i => (partialD_interior h i).square.coe_asLp]
    with x h₁ h₂ h₃
  change (∑ i, ⟪axis i,z⟫ • d i : X) x = _
  rw [h₁, Finset.sum_apply]
  conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr z]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have a : d i x = partialD u i x := h₃ i
  rw [h₂, Pi.smul_apply, a, map_smul, (stdOrthonormalBasis ℝ E).repr_apply_apply]
  rfl

theorem smooth_derivative (h : Interior Ω u) (z : E) {r : ℕ → ℝ}
    (hr : ∀ n, r n ∈ Ioc (0:ℝ) 1) (lim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => (r n)⁻¹ • diff (r n) z h.square.asLp)
      atTop (𝓝 (directional (jet h) z)) := by
  obtain ⟨L, lip⟩ := interior_lip h
  let D := directional (jet h) z
  let W := fun n => (r n)⁻¹ • diff (r n) z h.square.asLp
  let K := cthickening ‖z‖ (tsupport u)
  have c : IsCompact K := h.compact.cthickening
  let F := K.indicator (fun _ => (L * ‖z‖)^2)
  have b : Integrable F := (integrableOn_const c.measure_lt_top.ne).integrable_indicator c.measurableSet
  have bound (n) (x : E) : ((r n)⁻¹ * (u (x+r n • z) - u x))^2 ≤ F x := by
    have pos := (hr n).1
    by_cases hx : x ∈ K
    · rw [show F x = _ from indicator_of_mem hx (fun _ => (L * ‖z‖)^2), ← sq_abs,
        abs_mul, abs_of_pos (inv_pos.mpr pos)]
      apply pow_le_pow_left₀ (by positivity)
      rw [inv_mul_le_iff₀ pos]
      have e := lip (x+r n • z) x
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg pos.le] at e
      exact e.trans_eq (by ring)
    · have hx' : u x = 0 := Classical.byContradiction fun hn =>
        hx (self_subset_cthickening _ (subset_tsupport _ hn))
      have hy : u (x+r n • z) = 0 := by
        apply Classical.byContradiction
        intro hn
        apply hx
        apply mem_cthickening_of_dist_le x (x + r n • z) ‖z‖ (tsupport u) (subset_tsupport _ hn)
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg pos.le]
        exact mul_le_of_le_one_left (norm_nonneg _) (hr n).2
      simp [F,hx,hx',hy]
  have e (n) : ⇑(W n) =ᵐ[volume] fun x => (r n)⁻¹ * (u (x+r n • z)-u x) := by
    filter_upwards [Lp.coeFn_smul (r n)⁻¹ (diff (r n) z h.square.asLp),
      Lp.coeFn_sub (move (r n • z) h.square.asLp) h.square.asLp,
      move_ae (r n • z) h.square.asLp, h.square.coe_asLp,
      (measurePreserving_add_right volume (r n • z)).quasiMeasurePreserving.ae
        h.square.coe_asLp] with x ha hb hc hd he
    unfold W
    rw [ha,Pi.smul_apply,diff,hb,Pi.sub_apply,hc,hd,he,smul_eq_mul]
  let g := fun n x => ((W n - D) x)^2
  have major : Integrable (fun x => 2 * (F x + D x ^ 2)) :=
    (b.add (BondGraph.square_lp D).finite).const_mul 2
  have majorant (n) : ∀ᵐ x ∂volume, ‖g n x‖ ≤ 2 * (F x + D x ^ 2) := by
    filter_upwards [e n,Lp.coeFn_sub (W n) D] with x hx hy
    unfold g
    rw [ Real.norm_of_nonneg (sq_nonneg _),hy,Pi.sub_apply,hx]
    nlinarith only [bound n x, sq_nonneg ((r n)⁻¹ * (u (x + r n • z) - u x) + D x)]
  have point : ∀ᵐ x ∂volume, Tendsto (fun j => g j x) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr e, ae_all_iff.mpr (fun j => Lp.coeFn_sub (W j) D),
      directional_ae h z] with x he hs hd
    have ll : Tendsto r atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall fun j => (hr j).1⟩
    have d := ((h.smooth.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right
    have l := (((d.comp ll).sub_const (fderiv ℝ u x z)).pow 2)
    have ed : D x = fderiv ℝ u x z := hd
    simpa only [g,hs,Pi.sub_apply,he,ed,Function.comp_apply, smul_eq_mul,
      sub_self, zero_pow (by decide : 2 ≠ 0)] using l
  have t := tendsto_integral_of_dominated_convergence _
    (fun n => (BondGraph.square_lp (W n - D)).finite.aestronglyMeasurable)
    major majorant point
  have l := t.sqrt
  simp only [integral_zero, Real.sqrt_zero, ← lp_sq, Real.sqrt_sq (norm_nonneg _)] at l
  exact tendsto_iff_norm_sub_tendsto_zero.mpr l

end

omit [Nontrivial E] in
section

theorem smooth_diff_bound (h : Interior Ω u) (hr : r ∈ Ioc (0:ℝ) 1) (z : E) :
    ‖r⁻¹ • diff r z h.square.asLp‖ ≤ ‖directional (jet h) z‖ := by
  let R (n : ℕ) := r / (n+1:ℕ)
  have lim : Tendsto R atTop (𝓝 0) := by
    simpa only [R,Nat.cast_add,Nat.cast_one,mul_one_div,mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  have rp : 0 < r := hr.1
  have good n : R n ∈ Ioc (0:ℝ) 1 := by
    unfold R
    refine ⟨by positivity, (div_le_one (by positivity)).mpr (hr.2.trans ?_)⟩
    simp
  apply ge_of_tendsto (smooth_derivative h z good lim).norm
  filter_upwards with n
  let m := n+1
  have mp : 0 < m := Nat.succ_pos n
  have mh : 0 < (m:ℝ) := by exact_mod_cast mp
  have b := shift_mul h.square MeasurableSet.univ convex_univ mp (R n • z)
  have eq : m • (R n • z) = r • z := by
    rw [← Nat.cast_smul_eq_nsmul ℝ m, smul_smul,
      show (m:ℝ) * R n = r by exact mul_div_cancel₀ r mh.ne']
  rw [eq, shift_eq h.square, shift_eq h.square, ← mul_pow] at b
  have t := le_of_sq_le_sq b (mul_nonneg mh.le (norm_nonneg _))
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr rp).le,
    Real.norm_of_nonneg (inv_pos.mpr (good n).1).le]
  apply (mul_le_mul_of_nonneg_left t (inv_pos.mpr rp).le).trans_eq
  change _ = (r / (m:ℝ))⁻¹ * _
  field_simp

theorem diff_bound {U : Jet E} (h : U ∈ dirichlet Ω) (hr : r ∈ Ioc (0:ℝ) 1)
    (z : E) : ‖r⁻¹ • diff r z U.1‖ ≤ ‖directional U z‖ := by
  obtain ⟨u, hu, lim⟩ := smooth_density h
  have m := ((move (r • z)).continuous.tendsto U.1).comp lim.fst_nhds
  exact le_of_tendsto_of_tendsto ((m.sub lim.fst_nhds).const_smul r⁻¹).norm
    (((directional_cont z).tendsto U).comp lim).norm
    (Eventually.of_forall fun n => smooth_diff_bound (hu n) hr z)

end

end Elastic

end NonLocalLib.Application.N2
