module

public import NonLocalLib.Application.N2Physical
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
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

open Laplacian
variable (E) in
/-- The value and the orthonormal coordinates of the gradient, in L². -/
abbrev Jet := Lp ℝ 2 (volume : Measure E) ×
  (Fin (finrank ℝ E) → Lp ℝ 2 (volume : Measure E))

variable {U V : Jet E} {i : Fin (finrank ℝ E)}

omit [Nontrivial E] in
section

def axis (i : Fin (finrank ℝ E)) := stdOrthonormalBasis ℝ E i
def partialD (v : E → ℝ) (i : Fin (finrank ℝ E)) (x : E) :=
  fderiv ℝ v x (axis i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem partialD_smooth (hv : ContDiff ℝ ∞ v) (i : Fin (finrank ℝ E)) :
    ContDiff ℝ ∞ (partialD v i) :=
  (hv.fderiv_right (by simp)).clm_apply contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem partialD_interior (hv : Interior Ω v) (i : Fin (finrank ℝ E)) :
    Interior Ω (partialD v i) := by
  exact ⟨partialD_smooth hv.smooth i, hv.compact.fderiv_apply ℝ (axis i),
    (tsupport_fderiv_apply_subset ℝ (axis i)).trans hv.inside⟩

def jet (hv : Interior Ω v) : Jet E :=
  (hv.square.asLp, fun i => (partialD_interior hv i).square.asLp)

/-- H¹₀(Ω), via the closure of the zero-extended smooth interior graph.
The product topology gives L² convergence in every component. -/
def dirichlet (Ω : Set E) : Set (Jet E) :=
  closure {U | ∃ v : E → ℝ, ∃ hv : Interior Ω v, U = jet hv}

theorem jet_mem (hv : Interior Ω v) : jet hv ∈ dirichlet Ω :=
  subset_closure ⟨v, hv, rfl⟩

/-- Dirichlet bilinear form with the two arguments u,v, as in the
frozen reading of the local form following (3.7). -/
def localEnergy (U V : Jet E) : ℝ := ∑ i, ⟪U.2 i, V.2 i⟫

theorem energy_cont {α : Type*} {l : Filter α} {A B : α → Jet E}
    (ha : Tendsto A l (𝓝 U)) (hb : Tendsto B l (𝓝 V)) :
    Tendsto (fun n => localEnergy (A n) (B n)) l (𝓝 (localEnergy U V)) :=
  tendsto_finsetSum _ fun i _ =>
    (tendsto_pi_nhds.mp ha.snd_nhds i).inner (tendsto_pi_nhds.mp hb.snd_nhds i)

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplace_eq (hv : ContDiff ℝ ∞ v) (x : E) :
    Δ v x = ∑ i, partialD (partialD v i) i x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis v
    (stdOrthonormalBasis ℝ E)]
  apply Finset.sum_congr rfl
  intro i _
  have c : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  rw [iteratedFDeriv_two_apply]
  unfold partialD
  rw [fderiv_clm_apply (c.differentiable (by simp) x)
    (differentiableAt_const (axis i))]
  simp [axis]

theorem interior_green (o : IsOpen Ω) (hu : Interior Ω u) (hv : Interior Ω v) :
    localPair Ω u v = localEnergy (jet hu) (jet hv) := by
  have i (j) := hu.square.product (partialD_interior (partialD_interior hv j) j).square
  have eq : localPair Ω u v =
      -(∫ x, ∑ j, u x * partialD (partialD v j) j x) := by
    rw [localPair, ← integral_indicator o.measurableSet, ← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, laplace_eq hv.smooth, mul_neg, Finset.mul_sum]
    · have z : u x = 0 := Classical.byContradiction fun h => hx (hu.inside (subset_tsupport u h))
      simp [hx, z]
  rw [eq, integral_finsetSum _ (fun j _ => i j), ← Finset.sum_neg_distrib, localEnergy]
  apply Finset.sum_congr rfl
  intro j _
  have pv := partialD_interior hv j
  have byparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := axis j) ((partialD_interior hu j).square.product pv.square) (i j)
    (hu.square.product pv.square) (fun x _ => hu.smooth.differentiable (by simp) x)
    (fun x _ => pv.smooth.differentiable (by simp) x)
  change (∫ x, u x * partialD (partialD v j) j x) =
    -(∫ x, partialD u j x * partialD v j x) at byparts
  rw [byparts, neg_neg]
  exact ((partialD_interior hu j).square.test pv.square).symm

theorem smooth_density (h : U ∈ dirichlet Ω) :
    ∃ v : ℕ → E → ℝ, ∃ hv : ∀ n, Interior Ω (v n),
      Tendsto (fun n => jet (hv n)) atTop (𝓝 U) := by
  obtain ⟨g, hg, lim⟩ := mem_closure_iff_seq_limit.mp h
  choose v hv eq using hg
  exact ⟨v, hv, lim.congr eq⟩

end

omit [Nontrivial E] in
section

theorem jet_sub (hu : Interior Ω u) (hv : Interior Ω v) :
    jet (hu.sub hv) = jet hu - jet hv := by
  apply Prod.ext
  · apply Lp.ext
    exact (hu.sub hv).square.coe_asLp.trans ((Lp.coeFn_sub _ _).trans
      (hu.square.coe_asLp.sub hv.square.coe_asLp)).symm
  · funext i
    apply Lp.ext
    refine (partialD_interior (hu.sub hv) i).square.coe_asLp.trans
      (EventuallyEq.trans ?_ ((Lp.coeFn_sub _ _).trans
      ((partialD_interior hu i).square.coe_asLp.sub
        (partialD_interior hv i).square.coe_asLp)).symm)
    filter_upwards with x
    simp [partialD, fderiv_sub (hu.smooth.differentiable (by simp) x)
      (hv.smooth.differentiable (by simp) x)]

theorem dirichlet_sub (hu : U ∈ dirichlet Ω) (hv : V ∈ dirichlet Ω) :
    U - V ∈ dirichlet Ω := by
  obtain ⟨u, hu, lu⟩ := smooth_density hu
  obtain ⟨v, hv, lv⟩ := smooth_density hv
  apply isClosed_closure.mem_of_tendsto (lu.sub lv)
  filter_upwards with n
  rw [← jet_sub]
  exact jet_mem _

theorem dirichlet_green (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (h : U ∈ dirichlet Ω) (hv : Interior Ω v) :
    localPair Ω U.1 v = localEnergy U (jet hv) := by
  obtain ⟨u, hu, lu⟩ := smooth_density h
  obtain ⟨t, eq, lp⟩ := local_pair_eq o bounded hv
  rw [lp]
  apply tendsto_nhds_unique (lu.fst_nhds.inner (tendsto_const_nhds (x := t)))
  apply (energy_cont lu (tendsto_const_nhds (x := jet hv))).congr'
  filter_upwards with n
  rw [← interior_green o (hu n) hv, eq _ (hu n).square]
  rfl

theorem local_diag (U : Jet E) :
    localEnergy U U = ∑ i, ‖U.2 i‖ ^ 2 := by
  simp [localEnergy]

theorem local_sub (A B : Jet E) :
    localEnergy (A-B) (A-B) = localEnergy A A - localEnergy A B -
      localEnergy B A + localEnergy B B := by
  simp only [localEnergy, Prod.snd_sub, Pi.sub_apply, inner_sub_left,
    inner_sub_right, Finset.sum_sub_distrib]
  ring

end

end NonLocalLib.Application.N2
