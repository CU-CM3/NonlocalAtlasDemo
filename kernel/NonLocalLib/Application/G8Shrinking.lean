module

public import NonLocalLib.Application.G8Recovery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong convergence of constrained minimizers on shrinking holes

Calder and Slepčev, arXiv:1810.04351v2, (42)–(43), PDF p. 13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Set E} {γ ρ : E → ℝ}
  {ι : Type*} {p : ι → E} {g : ι → ℝ} {r : ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

variable {a b s : ℝ} {ε : ℕ → ℝ}
variable [Nontrivial E] [μ.IsAddHaarMeasure]

/-- The whole-domain energy on extensions constant inside each ball.
The feasible values are specified only up to null sets. -/
def HoleMinimum (W : Scale μ Ω) (p : ι → E) (g : ι → ℝ) (r : ℝ)
    (x : W.graph) : Prop :=
  x ∈ W.fixed p g r ∧ ∀ y ∈ W.fixed p g r, W.cost x ≤ W.cost y

theorem Scale.gap (W : Scale μ Ω) (Z : ∀ i, W.Site (p i))
    (x : W.graph) (hx : ∀ i, W.evaluate (Z i) x = g i)
    (hm : ∀ y : W.graph, (∀ i, W.evaluate (Z i) y = g i) → W.cost x ≤ W.cost y)
    (z : W.graph) (hz : ∀ i, W.evaluate (Z i) z = g i) :
    ‖x.val.2 - z.val.2‖ ^ 2 = 2 * (W.cost z - W.cost x) := by
  have he := (W.first_variation Z g x hx).mp hm (z-x)
    (fun i => by rw [map_sub,hz,hx,sub_self])
  change inner ℝ x.val.2 (z.val.2 - x.val.2) = 0 at he
  have h := norm_add_sq_real x.val.2 (z.val.2 - x.val.2)
  rw [he,add_sub_cancel] at h
  rw [norm_sub_rev]
  unfold Scale.cost
  linarith

variable [Fintype ι] [Nonempty ι]

namespace Densities
variable (D : Densities μ Ω γ ρ)

theorem strong_holes (d : Region Ω) (h : LabelData μ Ω γ p a b s)
    (hc : ContinuousOn γ (closure Ω \ range p))
    (Z : ∀ i, D.scale.Site (p i))
    (x : D.scale.graph) (hx : ∀ i, D.scale.evaluate (Z i) x = g i)
    (hm : ∀ y : D.scale.graph, (∀ i, D.scale.evaluate (Z i) y = g i) →
      D.scale.cost x ≤ D.scale.cost y)
    (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (X : ℕ → D.scale.graph)
    (hX : ∀ᶠ n in atTop, HoleMinimum D.scale p g (ε n) (X n)) :
    Tendsto X atTop (𝓝 x) := by
  let i := Classical.arbitrary ι
  obtain ⟨K,hK,HK⟩ := D.scale.anchored_bound d (Z i)
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hk := div_pos hδ hK
  obtain ⟨r,hr,y,hy,hy'⟩ := D.recovery d h hc Z x hx (pow_pos hk 2)
  have ey (j : ι) := D.scale.fixed_label hr hy j (Z j)
  have gy := D.scale.gap Z x hx hm y ey
  filter_upwards [hX,he,ht.eventually (gt_mem_nhds hr)] with n hn hε hn'
  have en (j : ι) := D.scale.fixed_label hε hn.1 j (Z j)
  have gn := D.scale.gap Z x hx hm (X n) en
  have hcost := hn.2 y (D.scale.fixed_mono hn'.le hy)
  have hl : ‖x.val.2 - (X n).val.2‖ ^ 2 < (δ / K) ^ 2 := by linarith
  have hlt : ‖x.val.2 - (X n).val.2‖ < δ / K := by
    nlinarith [norm_nonneg (x.val.2 - (X n).val.2)]
  rw [dist_comm,dist_eq_norm]
  exact (HK (x-X n) (by rw [map_sub,hx,en,sub_self])).trans_lt ((lt_div_iff₀' hK).mp hlt)

theorem exist_holes (d : Region Ω) (h : LabelData μ Ω γ p a b s)
    (Z : ∀ i, D.scale.Site (p i)) (g : ι → ℝ)
    (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∃! v, HoleMinimum D.scale p g (ε n) v := by
  obtain ⟨r,hr,y,hy⟩ := D.scale.fixed_exists d (D.collars h) g
  filter_upwards [he,ht.eventually (gt_mem_nhds hr)] with n hn hn'
  exact D.scale.minimum_fixed d Z hn ⟨y,D.scale.fixed_mono hn'.le hy⟩

end Densities

/-- Equation (38), expressed in the coordinates of the minimization
problem. The test space is the full zero-trace weighted closure. -/
def WeakField (D : Densities μ Ω γ ρ) (p : ι → E) (g : ι → ℝ)
    (x : D.scale.graph) : Prop :=
  (admissible μ Ω γ (D.unpack x) ∧ ∀ i, trace μ x.val.1 (p i) = g i) ∧
    ∀ y : 𝓥 × 𝓓, admissible μ Ω γ y → labelClosure μ Ω γ p y.1 y.2 →
      variation μ Ω γ ρ (D.unpack x) y = 0

-- claim: G8-t2-10@2
/-- Strong convergence for the variational approximation in Theorem
2.10. Use the weighted graph and impose the data almost everywhere on
each hole, minimizing the full energy of the extension. For every
positive sequence shrinking to zero these problems eventually have
unique minimizers. Every such sequence converges in L² and in weighted
gradient to the solution of (38). Classical regularity of perforated
minimizers and the identification of a smooth representative are separate. -/
theorem shrinking_holes (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s)
    (hγ : ContinuousOn γ (closure Ω \ range p)) (g : ι → ℝ)
    (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    (∀ᶠ n in atTop, ∃! v, HoleMinimum D.scale p g (ε n) v) ∧
    ∃ x : D.scale.graph, WeakField D p g x ∧
      ∀ X : ℕ → D.scale.graph, (∀ᶠ n in atTop, HoleMinimum D.scale p g (ε n) (X n)) →
        Tendsto X atTop (𝓝 x) := by
  obtain ⟨Z⟩ := D.sites ho h
  have d : Region Ω := ⟨ho,hb,hc,hd.inward ho⟩
  obtain ⟨x,⟨hx,hm⟩,_⟩ := D.scale.attained d Z (D.collars h) g
  refine ⟨D.exist_holes d h Z g he ht,x,⟨⟨D.finite x,hx⟩,?_⟩,
    D.strong_holes d h hγ Z x hx hm he ht⟩
  intro y hy hcl
  have hz := (trace_characterization ho hb h D.measurable hγ
    ⟨graph_h1 hy.1,D.base.mono (fun _ hh => zero_le_one.trans hh),hy.2⟩).mp hcl
  obtain ⟨v,rfl⟩ := D.covers hy
  rw [D.pair]
  exact (D.scale.first_variation Z g x hx).mp hm v hz

#print axioms shrinking_holes

end NonLocalLib.Application.G8.Balls.Variational
