module

public import NonLocalLib.Application.N2ElasticDerivative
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

variable {radii : ℕ → ℝ}

def slope (r : ℝ) (z : E) (f : X) := r⁻¹ • diff r z f

theorem slope_sub (r : ℝ) (z : E) (f g : X) :
    slope r z (f - g) = slope r z f - slope r z g := by
  simp only [slope,diff,map_sub,smul_sub]
  abel

theorem directional_sub (U V : Jet E) (z : E) :
    directional (U-V) z = directional U z - directional V z := by
  simp only [directional, project, Prod.snd_sub, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem derivative_limit {V : Jet E} {W : ℕ → Jet E} (h : V ∈ dirichlet Ω)
    (w : ∀ j, W j ∈ dirichlet Ω) (lim : Tendsto W atTop (𝓝 V))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0)) (z : E) :
    Tendsto (fun j => slope (radii j) z (W j).1) atTop (𝓝 (directional V z)) := by
  obtain ⟨v,hv,lv⟩ := smooth_density h
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ep : 0 < ε/4 := by positivity
  obtain ⟨m,hm⟩ := ((Metric.tendsto_nhds.mp
    (((directional_cont z).tendsto _).comp lv)) _ ep).exists
  change dist (directional (jet (hv m)) z) (directional V z) < ε/4 at hm
  have s := smooth_derivative (hv m) z hr shrinks
  have d := ((directional_cont z).tendsto V).comp lim
  filter_upwards [(Metric.tendsto_nhds.mp d) _ ep,
    (Metric.tendsto_nhds.mp s) _ ep] with j hj sj
  let a := directional (jet (hv m)) z
  let b := slope (radii j) z (jet (hv m)).1
  let c := slope (radii j) z (W j).1
  have bound : dist c b ≤ dist (directional (W j) z) a := by
    rw [dist_eq_norm,dist_eq_norm]
    have q := diff_bound (dirichlet_sub (w j) (jet_mem (hv m))) (hr j) z
    rw [directional_sub, Prod.fst_sub] at q
    unfold c b
    rw [← slope_sub]
    exact q
  change dist (directional (W j) z) (directional V z) < ε/4 at hj
  change dist b a < ε/4 at sj
  change dist a (directional V z) < ε/4 at hm
  change dist c (directional V z) < ε
  refine (dist_triangle _ b _).trans_lt ?_
  have e₁ := dist_triangle (directional (W j) z) (directional V z) a
  rw [dist_comm (directional V z) a] at e₁
  linarith only [bound, sj, hm, hj, e₁, dist_triangle b a (directional V z)]

def probeRow (i : I) (g : VectorField E) (z : E) := ∑ j, probe i j z • g j

def axisSlope (i : I) (r : ℝ) (f : X) (z : E) :=
  (⟪axis i,z⟫ / ‖z‖ ^ 2) • slope r z f

theorem probeRow_eq (i : I) (v : Jet E) (z : E) :
    probeRow i v.2 z = (⟪axis i,z⟫ / ‖z‖ ^ 2) • directional v z := by
  rw [probeRow, directional, project, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_smul, probe, axis, axis, div_mul_eq_mul_div]

theorem probeRow_bound (i : I) (g : VectorField E) (z : E) :
    ‖probeRow i g z‖ ≤ ∑ j, ‖g j‖ := by
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (probe_bound i j z)

theorem axisSlope_bound (i : I) {v : Jet E} (hv : v ∈ dirichlet Ω)
    (hr : r ∈ Ioc (0:ℝ) 1) (z : E) :
    ‖axisSlope i r v.1 z‖ ≤ ∑ j, ‖v.2 j‖ := by
  apply le_trans _ (probeRow_bound i v.2 z)
  rw [probeRow_eq, axisSlope, norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left (diff_bound hv hr z) (norm_nonneg _)

theorem axisSlope_limit (i : I) {V : Jet E} {W : ℕ → Jet E} (h : V ∈ dirichlet Ω)
    (w : ∀ j, W j ∈ dirichlet Ω) (lim : Tendsto W atTop (𝓝 V))
    (hr : ∀ j, radii j ∈ Ioc (0:ℝ) 1) (shrinks : Tendsto radii atTop (𝓝 0)) (z : E) :
    Tendsto (fun j => axisSlope i (radii j) (W j).1 z) atTop (𝓝 (probeRow i V.2 z)) := by
  rw [probeRow_eq]
  exact (derivative_limit h w lim hr shrinks z).const_smul _

theorem strain_sum (U : VectorField E) (r : ℝ) (z : E) :
    strain U r z = ∑ i, axisSlope i r (U i) z := by
  simp only [strain, mixed, diff, project, map_sum, map_smul,
    ← Finset.sum_sub_distrib, Finset.smul_sum, axisSlope, slope]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, smul_smul, smul_smul]
  congr 1
  simp [div_eq_mul_inv]
  ring

end

end Elastic

end NonLocalLib.Application.N2
