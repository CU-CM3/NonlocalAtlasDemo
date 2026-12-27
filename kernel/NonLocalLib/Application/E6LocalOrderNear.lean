module

public import NonLocalLib.Application.E6LocalOrderPowers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short local resolvent step is close to the initial datum
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

theorem Approach.near (a : Approach m h M S H R)
    (u : bounded (volume : Measure E)) (he : 0 < ε) :
    ∃ r > (0:ℝ), dist (localJ m r u).val u.val < ε := by
  let b := fun n : ℕ => (1:ℝ) / ((n:ℝ)+1)
  have hb (n : ℕ) : 0 < b n := by unfold b; positivity
  have hs : ∀ i, ∃ n ≥ i, dist (R n (b i) u).val (localJ m (b i) u).val < ε/2 := by
    intro i
    exact ((eventually_ge_atTop i).and
      (Metric.tendsto_nhds.mp ((a.fixed (hb i)).resolvents u) _ (half_pos he))).exists
  choose j hj hj' using hs
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  have a' : Approach m 0 (M ∘ j) (S ∘ j) b (R ∘ j) :=
    ⟨a.power,fun n => { a.term (j n) with length := hb n },a.exponents.comp ht,
      a.orders.comp ht,tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have h₀ := a'.resolvents u
  rw [a'.under_zero u] at h₀
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp h₀ _ (half_pos he)).exists
  refine ⟨b i,hb i,?_⟩
  apply (dist_triangle _ (R (j i) (b i) u).val _).trans_lt
  rw [dist_comm _ (R (j i) (b i) u).val]
  exact (add_lt_add (hj' i) hi).trans_eq (add_halves _)

theorem Approach.fine (a : Approach m h M S H R)
    (hF : ∀ n, BoundedFlow (bond E (S n)) (M n) (R n) (F n))
    (ht : Tendsto τs atTop (𝓝 t)) (u : bounded (volume : Measure E)) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ b, 0 < b → b < δ → ∀ i : ℕ, i * b = (t : ℝ) →
      ∀ᶠ n in atTop, dist ((F n).run (τs n) u).val ((localJ m b)^[i] u).val < ε := by
  obtain ⟨r,hr,hr'⟩ := a.near u (by positivity : 0 < ε/8)
  let D := dist (localJ m r u).val u.val
  obtain ⟨δ,hδ,hδ'⟩ := err_small (show 2*D < ε/2 by unfold D; linarith only [hr',he]) t r
  refine ⟨δ,hδ,?_⟩
  intro b hb hb' i hi
  have hd := ((a.fixed hr).resolvents u).dist (tendsto_const_nhds (x := u.val))
  have hsmall := (err_limit ht hd b r).eventually (gt_mem_nhds (hδ' b hb hb'))
  have hgrid := Metric.tendsto_nhds.mp (a.iterates hb u i) _ (half_pos he)
  filter_upwards [hsmall,hgrid] with n hn hn'
  have h₁ := (grid_bound (a.term n).power (hF n) hr hb u hi (τs n)).trans_lt hn
  exact (dist_triangle _ ((R n b)^[i] u).val _).trans_lt
    ((add_lt_add h₁ hn').trans_eq (add_halves _))

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
