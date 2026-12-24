module

public import NonLocalLib.Application.N2Inclusion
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

open BondGraph
variable {U V : Jet E} {μ : volume Ω ≠ ⊤}

local notation "G" => space univ Ω False μ k δ

theorem comparison_residual (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ)
    {C : ℝ} (pos : 0 ≤ C) (est : Estimate Ω k δ C)
    {f : X} {W : Submodule ℝ G} (sol : Discrete W f u)
    (hv : Interior Ω v) (hV : V ∈ dirichlet Ω) (x : W) (eq : observe _ x.val = V.1) :
    |sourceBilinear Ω k δ u v - ⟪f, (jet hv).1⟫| ≤
      2 * (‖f‖ * Real.sqrt C) * Real.sqrt (localEnergy (jet hv - V) (jet hv - V)) := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨M, b⟩ := Horizon.bounds hv.smooth hv.compact
  have t := smooth_trial o.measurableSet p b h hv.compact hv.inside
  obtain ⟨w, hw, z⟩ := to_admissible MeasurableSet.univ o.measurableSet p h x.val
  obtain ⟨y, ey⟩ := smooth_lift μ o.measurableSet p h hv
  have e : ⇑(observe _ y) =ᵐ[volume] v := by rw [ey]; exact hv.square.coe_asLp
  have ty := (trial_iff core o.measurableSet p h).mpr hw
  have orth := sol.residual core o.measurableSet p h pos est t ty ⟨x, z⟩
  rw [← observation_eq o.measurableSet f ((trial_iff core o.measurableSet p h).mp t) e,
    ey, ← subtract o.measurableSet p h t ty e z] at orth
  apply orth.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have diff : observe _ (y - x.val) = (jet hv - V).1 := by
    rw [map_sub, ey, eq]
    rfl
  have r := Real.sqrt_le_sqrt (source_control o bounded p mono h
    (dirichlet_sub (jet_mem hv) hV) diff)
  rwa [Real.sqrt_sq (norm_nonneg _)] at r

variable {r : ℕ → ℝ} {f : Lp ℝ 2 (volume : Measure E)} {w : ℕ → E → ℝ}
variable {W : ∀ n, Submodule ℝ (space univ Ω False μ k (r n))}

/-- A comparison sequence from the local subspace, contained in the
nonlocal trial spaces. Convergence here is in H¹, independently of r. -/
def ApproxAt (W : ∀ n, Submodule ℝ (space univ Ω False μ k (r n)))
    (V : Jet E) : Prop :=
  ∃ z : ℕ → Jet E, (∀ n, z n ∈ dirichlet Ω) ∧
    (∀ n, ∃ x : W n, observe _ x.val = (z n).1) ∧ Tendsto z atTop (𝓝 V)

/-- Pass the discrete equations to an arbitrary H¹₀ test V. Neither V
nor the approximating tests need second derivatives. -/
theorem comparison_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : ∀ n, r n ∈ Ioc (0 : ℝ) 1)
    (lim : Tendsto r atTop (𝓝 0)) (sol : ∀ n, Discrete (W n) f (w n))
    (hU : U ∈ dirichlet Ω) (lu : Tendsto (fun n => (sol n).square.asLp) atTop (𝓝 U.1))
    (hV : V ∈ dirichlet Ω) (approx : ApproxAt W V) :
    localEnergy U V = ⟪f, V.1⟫ := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, pos, bd⟩ := volumePoincare o bounded p mono
  obtain ⟨z, hz, x, lz⟩ := approx
  have est (n : ℕ) : Estimate Ω k (r n) C := fun v hv =>
    bd _ (h n) v hv.square hv.outside hv.finite
  let A := 2 * (‖f‖ * Real.sqrt C)
  have test (v : E → ℝ) (hv : Interior Ω v) :
      |localEnergy U (jet hv) - ⟪f, (jet hv).1⟫| ≤
        A * Real.sqrt (localEnergy (jet hv - V) (jet hv - V)) := by
    have l := test_limit core o bounded p hv.smooth hv.compact hv.inside
      (fun n => (h n).1) lim (fun n => (sol n).toTrial) lu
    have d := (tendsto_const_nhds (x := jet hv)).sub lz
    rw [← dirichlet_green o bounded hU hv]
    apply le_of_tendsto_of_tendsto (l.sub_const ⟪f, (jet hv).1⟫).abs
      ((energy_cont d d).sqrt.const_mul A)
    filter_upwards with n
    obtain ⟨y, ey⟩ := x n
    exact comparison_residual o bounded p mono (h n).1 pos.le (est n)
      (sol n) hv (hz n) y ey
  obtain ⟨v, hv, lv⟩ := smooth_density hV
  have d := lv.sub_const V
  have b := le_of_tendsto_of_tendsto
    ((energy_cont (tendsto_const_nhds (x := U)) lv).sub
      ((tendsto_const_nhds (x := f)).inner (𝕜 := ℝ) lv.fst_nhds)).abs
    ((energy_cont d d).sqrt.const_mul A) (Eventually.of_forall fun n => test _ (hv n))
  have z : localEnergy (V - V) (V - V) = 0 := by simp [localEnergy]
  rw [z, Real.sqrt_zero, mul_zero] at b
  exact sub_eq_zero.mp (abs_nonpos_iff.mp b)

#print axioms comparison_limit

/-- Equation (3.10) at δ = 0 on D ∩ H¹₀. -/
structure LocalDiscrete (Ω : Set E) (D : Submodule ℝ X) (f : X) (U : Jet E) : Prop where
  energy : U ∈ dirichlet Ω
  member : U.1 ∈ D
  tests : ∀ V ∈ dirichlet Ω, V.1 ∈ D → localEnergy U V = ⟪f, V.1⟫

variable {D : Submodule ℝ (Lp ℝ 2 (volume : Measure E))}

omit [Nontrivial E] in
theorem zero_jet (h : U.1 = 0) (e : localEnergy U U = 0) : U = 0 := by
  apply Prod.ext h
  funext i
  rw [local_diag] at e
  have a := (Finset.single_le_sum (f := fun i => ‖U.2 i‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq e
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))

omit [Nontrivial E] in
theorem jet_unique (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (hu : U ∈ dirichlet Ω) (hv : V ∈ dirichlet Ω) (h : U.1 = V.1) : U = V := by
  have d := dirichlet_sub hu hv
  obtain ⟨w, hw, lw⟩ := smooth_density d
  have z : (U-V).1 = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  apply zero_jet z
  apply tendsto_nhds_unique (energy_cont (tendsto_const_nhds (x := U-V)) lw)
  apply (tendsto_const_nhds (x := (0:ℝ))).congr
  intro n
  obtain ⟨t, _, l⟩ := local_pair_eq o bounded (hw n)
  rw [← dirichlet_green o bounded d (hw n), l, z, inner_zero_left]

theorem LocalDiscrete.unique (hu : LocalDiscrete Ω D f U) (hv : LocalDiscrete Ω D f V)
    (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω) (p : Profile E k)
    (mono : AntitoneOn k (Ioc 0 1)) : U = V := by
  have e : localEnergy (U-V) (U-V) = 0 := by
    rw [local_sub, hu.tests _ hu.energy hu.member, hu.tests _ hv.energy hv.member,
      hv.tests _ hu.energy hu.member, hv.tests _ hv.energy hv.member]
    ring
  obtain ⟨C, _, est⟩ := dirichlet_poincare o bounded p mono
  have bd := est _ (dirichlet_sub hu.energy hv.energy)
  rw [e, mul_zero] at bd
  exact sub_eq_zero.mp <| zero_jet
    (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm bd (sq_nonneg _)))) e

/-- Boundary regularity needed only for states lying in D. -/
def TraceOn (Ω : Set E) (D : Submodule ℝ X) : Prop :=
  ∀ g ∈ D, FirstOrder univ g → (∀ᵐ x ∂volume, x ∉ Ω → g x = 0) →
    ∃ U ∈ dirichlet Ω, U.1 = g

/-- Common compactness and passage argument. The final trial space is
D ∩ H¹₀, and each moving trial space can be nonconforming for H¹. -/
theorem physical_limit (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1))
    (r : ℕ → ℝ) (h : ∀ n, r n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto r atTop (𝓝 0))
    (W : ∀ n, Submodule ℝ (space univ Ω False bounded.measure_lt_top.ne k (r n)))
    [∀ n, CompleteSpace (W n)] (D : Submodule ℝ X) (closed : IsClosed (D : Set X))
    (inc : ∀ n, ∀ x : W n, observe _ x.val ∈ D)
    (approx : ∀ V ∈ dirichlet Ω, V.1 ∈ D → ApproxAt W V)
    (trace : TraceOn Ω D) (f : X) :
    ∃ (u : ℕ → E → ℝ) (hu : ∀ n, Discrete (W n) f (u n)) (U : Jet E),
      (∀ n v, Discrete (W n) f v → u n =ᵐ[volume] v) ∧
      LocalDiscrete Ω D f U ∧ (∀ V, LocalDiscrete Ω D f V → V = U) ∧
      Tendsto (fun n => (hu n).square.asLp) atTop (𝓝 U.1) := by
  obtain ⟨u, hu, unique, comp, cluster⟩ :=
    NonLocalLib.Application.N2Volume.volumeGalerkinCompact o bounded p mono r h lim W f
  let y := fun n => (hu n).square.asLp
  have hy (n : ℕ) : y n ∈ D := by
    obtain ⟨x, hx⟩ := (hu n).member
    change (hu n).square.asLp ∈ D
    rw [← lp_eq (hu n).square hx]
    exact inc n x
  have initial : CompactAlong y
      {g | FirstOrder univ g ∧ ∀ᵐ x ∂volume, x ∉ Ω → g x = 0} := along comp cluster
  have final : CompactAlong y {g | ∃ U, LocalDiscrete Ω D f U ∧ U.1 = g} := by
    intro ψ hψ
    obtain ⟨φ, g, hφ, ⟨hg, off⟩, lg⟩ := initial ψ hψ
    let χ := ψ ∘ φ
    have hχ : Tendsto χ atTop atTop := hψ.comp hφ
    have mem : g ∈ D := closed.mem_of_tendsto lg (Eventually.of_forall fun n => hy (χ n))
    obtain ⟨U, hU, eq⟩ := trace g mem hg off
    refine ⟨φ, g, hφ, ⟨U, ⟨hU, eq.symm ▸ mem, ?_⟩, eq⟩, lg⟩
    intro V hV hD
    obtain ⟨z, hz, ez, lz⟩ := approx V hV hD
    refine comparison_limit o bounded p mono (r := r ∘ χ)
      (fun n => h (χ n)) (lim.comp hχ) (fun n => hu (χ n)) hU ?_ hV
      ⟨z ∘ χ, fun n => hz (χ n), fun n => ez (χ n), lz.comp hχ⟩
    rw [eq]
    exact lg
  obtain ⟨_, _, _, ⟨U, hU, _⟩, _⟩ := final id tendsto_id
  have one (V : Jet E) (hV : LocalDiscrete Ω D f V) : V = U :=
    hV.unique hU o bounded p mono
  refine ⟨u, hu, U, unique, hU, one, ?_⟩
  exact final.tendsto_of_unique U.1 (fun g => ∃ V, LocalDiscrete Ω D f V ∧ V.1 = g)
    (fun _ _ _ hq _ => hq) (by
      rintro g _ ⟨V, hV, rfl⟩
      rw [one V hV])

#print axioms physical_limit

end NonLocalLib.Application.N2
