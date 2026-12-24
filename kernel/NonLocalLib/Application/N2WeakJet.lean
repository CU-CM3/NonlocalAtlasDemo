module

public import NonLocalLib.Application.N2Dirichlet
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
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

variable {d e : Fin (finrank ℝ E) → E → ℝ}

/-- Distributional coordinates of a global H¹ function. The raw
representatives allow support conditions before passing to L². -/
structure WeakJet (u : E → ℝ) (d : Fin (finrank ℝ E) → E → ℝ) : Prop where
  state : Square u
  deriv : ∀ i, Square (d i)
  parts : ∀ i, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, d i x * φ x) = -(∫ x, u x * partialD φ i x)

omit [Nontrivial E] in
section

def WeakJet.pair (h : WeakJet u d) : Jet E :=
  (h.state.asLp, fun i => (h.deriv i).asLp)

theorem weak_of_first (o : IsOpen Ω) {g : X} (h : FirstOrder univ g)
    (out : ∀ᵐ x ∂volume, x ∉ Ω → g x = 0) :
    ∃ d, WeakJet (Ω.indicator ⇑g) d := by
  obtain ⟨sq, eq⟩ := representative o.measurableSet out
  choose y hy using fun i : Fin (finrank ℝ E) => h (axis i)
    (le_of_eq ((stdOrthonormalBasis ℝ E).norm_eq_one i))
  refine ⟨fun i => ⇑(y i), sq, fun i => square_lp _, ?_⟩
  intro i φ m c
  rw [hy i φ m c (subset_univ _)]
  congr 1
  exact integral_congr_ae (eq.mono fun x hx => by simp only [hx, partialD])

theorem square_sub (a : Square u) (b : Square v) : Square (u - v) :=
  ⟨a.measurable.sub b.measurable, (memLp_two_iff_integrable_sq
    (a.memLp.sub b.memLp).aestronglyMeasurable).mp (a.memLp.sub b.memLp)⟩

theorem WeakJet.sub (a : WeakJet u d) (b : WeakJet v e) : WeakJet (u - v) (d - e) := by
  refine ⟨square_sub a.state b.state, fun i => square_sub (a.deriv i) (b.deriv i), ?_⟩
  intro i φ m c
  have t : Interior univ φ := ⟨m,c,subset_univ _⟩
  have ti := (partialD_interior t i).square
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub ((a.deriv i).product t.square) ((b.deriv i).product t.square),
    integral_sub (a.state.product ti) (b.state.product ti), a.parts i _ m c, b.parts i _ m c]
  ring

theorem WeakJet.pair_sub (a : WeakJet u d) (b : WeakJet v e) :
    (a.sub b).pair = a.pair - b.pair := by
  apply Prod.ext
  · apply Lp.ext
    exact (a.sub b).state.coe_asLp.trans ((Lp.coeFn_sub _ _).trans
      (a.state.coe_asLp.sub b.state.coe_asLp)).symm
  · funext i
    apply Lp.ext
    exact ((a.sub b).deriv i).coe_asLp.trans ((Lp.coeFn_sub _ _).trans
      ((a.deriv i).coe_asLp.sub (b.deriv i).coe_asLp)).symm

theorem dirichlet_zero (Ω : Set E) : (0 : Jet E) ∈ dirichlet Ω := by
  have z : Interior Ω (fun _ => 0) := ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  simpa using dirichlet_sub (jet_mem z) (jet_mem z)

theorem square_mul (hu : Square u) (hv : Interior univ v) : Square (v * u) := by
  have m : Measurable (v * u) := hv.smooth.continuous.measurable.mul hu.measurable
  refine ⟨m, (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp ?_⟩
  obtain ⟨B, b⟩ := Horizon.bounds hv.smooth hv.compact
  apply hu.memLp.of_le_mul m.aestronglyMeasurable (c := B)
  filter_upwards with x
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (b.value x) (norm_nonneg _)

theorem WeakJet.cutoff (a : WeakJet u d) {χ : E → ℝ} (t : Interior univ χ) :
    WeakJet (χ * u) (fun i => χ * d i + partialD χ i * u) := by
  have ds (i) : Square (χ * d i + partialD χ i * u) := by
    have l := square_mul (a.deriv i) t
    have r := square_mul a.state (partialD_interior t i)
    have m := l.memLp.add r.memLp
    exact ⟨l.measurable.add r.measurable, (memLp_two_iff_integrable_sq
      m.aestronglyMeasurable).mp m⟩
  refine ⟨square_mul a.state t, ds, ?_⟩
  intro i φ m c
  have ht : Interior univ φ := ⟨m, c, subset_univ _⟩
  have hi := partialD_interior ht i
  have s := (square_mul a.state t).product hi.square
  have r := (square_mul a.state (partialD_interior t i)).product ht.square
  have l := (square_mul (a.deriv i) t).product ht.square
  have eq (x) : u x * partialD (χ * φ) i x =
      (χ * u) x * partialD φ i x + (partialD χ i * u) x * φ x := by
    simp [partialD, fderiv_mul (t.smooth.differentiable (by simp) x)
      (m.differentiable (by simp) x)]
    ring
  have sw (x) : d i x * (χ * φ) x = (χ * d i) x * φ x := by
    simp only [Pi.mul_apply]
    ring
  have z := a.parts i (χ * φ) (t.smooth.mul m) c.mul_left
  simp_rw [eq, sw] at z
  rw [integral_add s r] at z
  simp only [Pi.add_apply, add_mul]
  rw [integral_add l r, z]
  ring

end

omit [Nontrivial E] in
section

def translate (u : E → ℝ) (a x : E) := u (x - a)

theorem square_translate (h : Square u) (a : E) : Square (translate u a) := by
  have i := h.memLp.comp_measurePreserving (measurePreserving_sub_right volume a)
  exact ⟨h.measurable.comp (measurable_id.sub_const a),
    (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i⟩

theorem translate_tendsto (h : Square u) :
    Tendsto (fun a => (square_translate h a).asLp) (𝓝 0) (𝓝 h.asLp) := by
  let C : C(E,C(E,E)) := (⟨fun z => z.2-z.1,
    continuous_snd.sub continuous_fst⟩ : C(E × E,E)).curry
  let F := fun a => Lp.compMeasurePreserving (fun x : E => x-a)
    (measurePreserving_sub_right volume a) h.asLp
  have fc : Continuous F := continuous_const.compMeasurePreservingLp (g:=C)
    C.continuous (fun a => measurePreserving_sub_right volume a) (by norm_num)
  have eq (a) : F a = (square_translate h a).asLp := by
    apply Lp.ext
    exact ((Lp.coeFn_compMeasurePreserving h.asLp (measurePreserving_sub_right volume a)).trans
      ((measurePreserving_sub_right volume a).quasiMeasurePreserving.ae h.coe_asLp)).trans
      (square_translate h a).coe_asLp.symm
  have z : F 0 = h.asLp := by
    rw [eq]
    apply Lp.ext
    refine (square_translate h 0).coe_asLp.trans (EventuallyEq.trans ?_ h.coe_asLp.symm)
    filter_upwards with x
    simp [translate]
  rw [← z]
  exact (fc.tendsto 0).congr eq

theorem WeakJet.translateBy (h : WeakJet u d) (a : E) :
    WeakJet (translate u a) (fun i => translate (d i) a) := by
  refine ⟨square_translate h.state a, fun i => square_translate (h.deriv i) a, ?_⟩
  intro i φ m c
  let T := Homeomorph.addRight a
  have mt : ContDiff ℝ ∞ (φ ∘ T) := m.comp (contDiff_id.add contDiff_const)
  have ct : HasCompactSupport (φ ∘ T) := c.comp_homeomorph T
  have deriv (x : E) : partialD (φ ∘ T) i x = partialD φ i (x+a) := by
    have dt : HasFDerivAt T (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id _).add_const a
    unfold partialD
    rw [fderiv_comp x (m.differentiable (by simp) _) dt.differentiableAt, dt.fderiv]
    rfl
  conv_lhs => rw [← integral_add_right_eq_self _ a]
  conv_rhs => arg 1; rw [← integral_add_right_eq_self _ a]
  have b := h.parts i _ mt ct
  simp_rw [deriv] at b
  simp only [translate, add_sub_cancel_right]
  exact b

theorem WeakJet.translate_limit (h : WeakJet u d) :
    Tendsto (fun a => (h.translateBy a).pair) (𝓝 0) (𝓝 h.pair) := by
  exact (translate_tendsto h.state).prodMk_nhds
    (tendsto_pi_nhds.mpr fun i => translate_tendsto (h.deriv i))

end

end NonLocalLib.Application.N2
