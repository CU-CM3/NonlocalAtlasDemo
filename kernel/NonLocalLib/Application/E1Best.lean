module

public import NonLocalLib.Application.E1Midpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Minimizing the p-th power of an Lp norm

The scalar midpoint estimate gives a uniform diameter bound for
near-minimizers. Therefore a closed, nonempty, midpoint-stable set
has a unique point of smallest norm. There is no compactness assumption
on the set or finiteness assumption on the ambient measure.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Best
open MeasureTheory Real Filter Set Topology E1Midpoint
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p ε L : ℝ}
    {q : ℝ≥0∞}

structure Power (p : ℝ) (q : ℝ≥0∞) : Prop where
  strict : 1 < p
  real : q.toReal = p

theorem Power.positive (h : Power p q) : 0 < p := zero_lt_one.trans h.strict

theorem Power.nonzero (h : Power p q) : q ≠ 0 := by
  intro he
  have hh := h.real
  rw [he,ENNReal.toReal_zero] at hh
  exact h.positive.ne hh

theorem Power.finite (h : Power p q) : q ≠ ∞ := by
  intro he
  have hh := h.real
  rw [he,ENNReal.toReal_top] at hh
  exact h.positive.ne hh

theorem Power.mem (h : Power p q) {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => |f x|^p) μ ↔ MemLp f q μ := by
  simpa only [Real.norm_eq_abs,h.real] using
    (integrable_norm_rpow_iff (μ := μ) hf.aestronglyMeasurable h.nonzero h.finite)

theorem Power.int (h : Power p q) (u : Lp ℝ q μ) :
    Integrable (fun x => |u x|^p) μ :=
  (h.mem (Lp.stronglyMeasurable u).measurable).mpr (Lp.memLp u)

theorem Power.energy (h : Power p q) (u : Lp ℝ q μ) :
    ‖u‖^p = ∫ x, |u x|^p ∂μ := by
  have hn : 0 ≤ ∫ x, |u x|^p ∂μ := integral_nonneg fun x => by positivity
  rw [Lp.norm_def,MemLp.eLpNorm_eq_integral_rpow_norm h.nonzero h.finite (Lp.memLp u)]
  simp only [Real.norm_eq_abs,h.real,ENNReal.toReal_ofReal (rpow_nonneg hn _),
    rpow_inv_rpow hn h.positive.ne']

def Stable (S : Set (Lp ℝ q μ)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S, ∀ᵐ t ∂μ, z t = (x t + y t) / 2

variable [Fact (1 ≤ q)] {S : Set (Lp ℝ q μ)}

theorem estimate (hp : Power p q) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ x y z : Lp ℝ q μ, (∀ᵐ t ∂μ, z t = (x t + y t)/2) →
      dist x y ^ p ≤ ε*(‖x‖^p + ‖y‖^p) + C*((‖x‖^p + ‖y‖^p)/2 - ‖z‖^p) := by
  obtain ⟨C,hC,h⟩ := E1Midpoint.distance hp.strict hε
  refine ⟨C,hC,?_⟩
  intro x y z hz
  let A := fun t => |x t|^p+|y t|^p
  have ha : Integrable A μ := (hp.int x).add (hp.int y)
  have hd : Integrable (fun t => A t/2 - |z t|^p) μ :=
    (ha.div_const _).sub (hp.int z)
  rw [dist_eq_norm,hp.energy,hp.energy,hp.energy,hp.energy,← integral_add (hp.int x) (hp.int y)]
  change (∫ t, |(x-y) t|^p ∂μ) ≤
    ε*(∫ t, A t ∂μ) + C*((∫ t, A t ∂μ)/2 - ∫ t, |z t|^p ∂μ)
  rw [← integral_div,← integral_sub (ha.div_const 2) (hp.int z),
    ← integral_const_mul,← integral_const_mul,← integral_add (ha.const_mul ε) (hd.const_mul C)]
  apply integral_mono_ae (hp.int _) ((ha.const_mul ε).add (hd.const_mul C))
  filter_upwards [Lp.coeFn_sub x y,hz] with t ht he
  simp only [ht,Pi.sub_apply,Pi.add_apply,he,A]
  exact h (x t) (y t)

theorem small (hp : Power p q) (hS : Stable S) (hL : 0 ≤ L)
    (hmin : ∀ z ∈ S, L ≤ ‖z‖^p) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S,
      ‖x‖^p ≤ L+δ → ‖y‖^p ≤ L+δ → dist x y < ε := by
  have hε' := rpow_pos_of_pos hε p
  let η := min 1 (ε^p/(8*(L+1)))
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨by unfold η; positivity,min_le_left _ _⟩
  obtain ⟨C,hC,h⟩ := estimate (μ := μ) hp hη
  let δ := min 1 (ε^p/(4*C))
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro x hx y hy hx' hy'
  obtain ⟨z,hz,he⟩ := hS x hx y hy
  have hδ : δ ≤ 1 := min_le_left _ _
  have ha : η * (8*(L+1)) ≤ ε^p :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 8*(L+1))).mp (min_le_right _ _)
  have hb : δ * (4*C) ≤ ε^p :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 4*C)).mp (min_le_right _ _)
  have h₁ := mul_le_mul_of_nonneg_left (show ‖x‖^p+‖y‖^p ≤ 2*(L+1) by
    linarith only [hx',hy',hδ]) hη.1.le
  have h₂ := mul_le_mul_of_nonneg_left
    (show (‖x‖^p+‖y‖^p)/2 - ‖z‖^p ≤ δ by linarith only [hx',hy',hmin z hz]) hC.le
  rw [← rpow_lt_rpow_iff dist_nonneg hε.le hp.positive]
  exact (h x y z he).trans_lt (by linarith only [h₁,h₂,ha,hb,hε'])

theorem best (hp : Power p q) (hne : S.Nonempty) (hS : Stable S)
    (hlim : ∀ (g : ℕ → Lp ℝ q μ) (f : Lp ℝ q μ),
      (∀ n, g n ∈ S) → Tendsto g atTop (𝓝 f) → f ∈ S) :
    ∃ x ∈ S, (∀ y ∈ S, ‖x‖^p ≤ ‖y‖^p) ∧ ∀ y ∈ S, ‖y‖^p ≤ ‖x‖^p → y = x := by
  let A := (fun x : Lp ℝ q μ => ‖x‖^p) '' S
  let L := sInf A
  have ha : A.Nonempty := hne.image _
  have hb : ∀ a ∈ A, 0 ≤ a := by
    rintro _ ⟨x,_,rfl⟩
    exact rpow_nonneg (norm_nonneg _) _
  have hd : BddBelow A := ⟨0,hb⟩
  have hL : 0 ≤ L := le_csInf ha hb
  have hmin (x : Lp ℝ q μ) (hx : x ∈ S) : L ≤ ‖x‖^p := csInf_le hd ⟨x,hx,rfl⟩
  obtain ⟨u,_,hu,hs⟩ := exists_seq_tendsto_sInf ha hd
  choose v hv he using hs
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := small hp hS hL hmin hε
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually (gt_mem_nhds (lt_add_of_pos_right L hδ)))
    refine ⟨N,fun i hi j hj => h _ (hv i) _ (hv j) ?_ ?_⟩
    · exact (he i).trans_le (hN _ hi).le
    exact (he j).trans_le (hN _ hj).le
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx' : x ∈ S := hlim _ _ hv hx
  have hx'' : ‖x‖^p = L := tendsto_nhds_unique (hx.norm.rpow_const (Or.inr hp.positive.le))
    (hu.congr' <| Eventually.of_forall fun i => (he i).symm)
  refine ⟨x,hx',fun y hy => hx''.trans_le (hmin y hy),?_⟩
  intro y hy hy'
  by_contra h
  obtain ⟨δ,hδ,h₁⟩ := small hp hS hL hmin (dist_pos.mpr h)
  have hh : ‖x‖^p ≤ L+δ := hx''.trans_le (le_add_of_nonneg_right hδ.le)
  exact lt_irrefl _ (h₁ y hy x hx' (hy'.trans hh) hh)

#print axioms best

end NonLocalLib.Application.E1Best
