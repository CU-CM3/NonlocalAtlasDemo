module

public import NonLocalLib.Application.G6Couplings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, equivalence of coupling and pullback convergence
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E}
variable {C : Set E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- One near-optimal coupling bounds the discrepancy for every prescribed
transport. The test function cost on the prescribed transport is separate. -/
theorem pull_bound (ht : MeasurePreserving T μ ν)
    (hu : MemLp u (↑(2:ℕ)) μ) (hv : MemLp v (↑(2:ℕ)) ν)
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    (g : BoundedContinuousFunction E ℝ) {α K : ℝ} (ha : 0 < α) (hk : 0 ≤ K)
    (hm : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖^2 ≤ α + K * dist x y ^ 2)
    (hg : error μ 2 u g ≤ α) (hd : error μ 2 (g ∘ T) g ≤ α)
    (hp : tl μ ν u v < Real.sqrt (α / (K+1))) :
    error μ 2 (v ∘ T) u ≤ 240 * α := by
  have : Nonempty (Joining μ ν) := ⟨graphPlan ht⟩
  obtain ⟨p,hp'⟩ := (ciInf_lt_iff (plan_floor μ ν u v)).mp hp
  have := p.prob
  have hq := (lt_div_iff₀ (by positivity : 0 < K+1)).mp (show p.cost u v < α / (K+1) from lt_of_not_ge fun h => hp'.not_ge (Real.sqrt_le_sqrt h))
  have hpn : 0 ≤ p.space := integral_nonneg fun _ => sq_nonneg _
  have hpe : 0 ≤ error p.law 2 (u ∘ Prod.fst) (v ∘ Prod.snd) := error_pos
  have hq' : K*p.space + error p.law 2 (v ∘ Prod.snd) (u ∘ Prod.fst) ≤ α := by
    rw [NonLocalLib.Kernel.CellAverage.reverse]
    unfold Joining.cost at hq
    linarith only [hpn,mul_nonneg hpe hk,hq]
  have h1 : MemLp (⇑g) (↑(2:ℕ)) μ := test_mem 2 g measurable_id
  have h2 : MemLp (⇑g) (↑(2:ℕ)) ν := test_mem 2 g measurable_id
  have hm' := p.test hc hμ hν h1 h2 hm
  have h3 := error_bound (hu.comp_measurePreserving p.first)
    (h1.comp_measurePreserving p.first) (h2.comp_measurePreserving p.second)
  rw [pull_error p.first hu h1] at h3
  have h4 := error_bound (hv.comp_measurePreserving p.second)
    (hu.comp_measurePreserving p.first) (h2.comp_measurePreserving p.second)
  rw [pull_error p.second hv h2] at h4
  have h5 := error_bound (hv.comp_measurePreserving ht) (h2.comp_measurePreserving ht) hu
  rw [pull_error ht hv h2] at h5
  have h6 := error_bound (h2.comp_measurePreserving ht) h1 hu
  rw [NonLocalLib.Kernel.CellAverage.reverse (u:=⇑g) (v:=u)] at h6
  have hw : 0 ≤ error p.law 2 (v ∘ Prod.snd) (u ∘ Prod.fst) := error_pos
  linarith only [ha,hq',hm',h3,h4,h5,h6,hg,hd,hw]

#print axioms pull_bound

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {u : E → ℝ} {v : ℕ → E → ℝ}
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {C : Set E}

theorem tl_of_pull (S : Sampling μ ν ε)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : MemLp u (↑(2:ℕ)) μ)
    (he : Tendsto (fun n => error μ 2 (v n ∘ S.move (φ n)) u) atTop (𝓝 0)) :
    Tendsto (fun n => tl μ (ν (φ n)) u (v n)) atTop (𝓝 0) := by
  have ho : Tendsto S.offset atTop (𝓝 0) := by
    have h := S.rate.mul S.small
    rw [mul_zero] at h
    exact h.congr fun n => div_mul_cancel₀ _ (S.pos n).ne'
  have hh := (((ho.comp hφ.tendsto_atTop).pow 2).add he).sqrt
  rw [zero_pow (by decide : 2 ≠ (0:ℕ)),zero_add,Real.sqrt_zero] at hh
  have hx (n : ℕ) := tl_le (S.push (φ n)) hu
    (by simpa using S.finite_mem (φ n) (v n) : MemLp (v n) (↑(2:ℕ)) (ν (φ n))) (S.bound (φ n))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun n => (hx n).1) (fun n => (hx n).2)

/-- The actual coupling metric in (2.7) detects precisely the L²
pullback topology along every subsequence of the chosen maps. -/
theorem tl_iff (S : Sampling μ ν ε) (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ k, ∀ᵐ x ∂ν k, x ∈ C)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : MemLp u (↑(2:ℕ)) μ) :
    Tendsto (fun n => tl μ (ν (φ n)) u (v n)) atTop (𝓝 0) ↔
    Tendsto (fun n => error μ 2 (v n ∘ S.move (φ n)) u) atTop (𝓝 0) := by
  refine ⟨fun he => ?_,tl_of_pull S hφ hu⟩
  refine Metric.tendsto_nhds.mpr fun δ hd => ?_
  let α := δ/250
  have ha : 0 < α := by unfold α; positivity
  have hx : MemLp u (ENNReal.ofReal ((2:ℕ):ℝ)) μ := by simpa using hu
  obtain ⟨g,hg,_⟩ := hx.exists_boundedContinuous_integral_rpow_sub_le (by norm_num) ha
  simp only [Real.rpow_natCast] at hg
  obtain ⟨K,hk,hm⟩ := square_modulus hc g ha
  have ht := test_limit (by decide : 1 ≤ (2:ℕ)) g (fun n => (S.push n).measurable) S.stagnates
  have hb : 0 < Real.sqrt (α/(K+1)) := by positivity
  filter_upwards [he.eventually (gt_mem_nhds hb),
    (ht.comp hφ.tendsto_atTop).eventually (gt_mem_nhds ha)] with n h1 h2
  have hv : MemLp (v n) (↑(2:ℕ)) (ν (φ n)) := by simpa using S.finite_mem (φ n) (v n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg error_pos]
  exact (pull_bound (S.push (φ n)) hu hv hc hμ (hν _) g ha hk hm hg h2.le h1).trans_lt
    (by unfold α; linarith)

#print axioms tl_of_pull
#print axioms tl_iff

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {u : E → ℝ} {v : ℕ → E → ℝ}
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {C : Set E}
variable {q : ℕ → E → ℝ} {Q : E → ℝ}

/-- G6 Lemma 4.1, in the TL² metric, on every selected subsequence.
The inverse multiplier is needed for the converse. -/
theorem roots_iff (S : Sampling μ ν ε) (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ k, ∀ᵐ x ∂ν k, x ∈ C)
    (D : DegreeLimit μ (fun n => q n ∘ S.move n) Q)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hu : MemLp u (↑(2:ℕ)) μ) :
    Tendsto (fun n => tl μ (ν (φ n)) u (v n)) atTop (𝓝 0) ↔
    Tendsto (fun n => tl μ (ν (φ n)) (down Q u) (down (q (φ n)) (v n))) atTop (𝓝 0) := by
  have hk : MemLp (down Q u) (↑(2:ℕ)) μ := by
    unfold down
    simpa only [Nat.cast_ofNat] using D.invRoot.limit_mem (u:=u) (by simpa using hu)
  rw [tl_iff S hc hμ hν hφ hu,tl_iff S hc hμ hν hφ hk]
  constructor
  · exact (D.invRoot.pick hφ).strong (u:=u) (v:=fun n => v n ∘ S.move (φ n))
      (by simpa using hu) (fun n => (S.finite_mem (φ n) (v n)).comp_measurePreserving (S.push _))
  intro he
  have hr := (D.root.pick hφ).strong (u:=down Q u)
    (v:=fun n => down (q (φ n)) (v n) ∘ S.move (φ n)) (by simpa using hk)
    (fun n => (S.finite_mem (φ n) _).comp_measurePreserving (S.push _)) he
  obtain ⟨b,B,hb,hQ,hq⟩ := D.bounds
  obtain ⟨a,A,ha,hQ',_⟩ := D.inRange
  refine hr.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hq] with n hn
  apply integral_congr_ae
  filter_upwards [hn,hQ'] with x hx hy
  have h1 := (Real.sqrt_pos.mpr (hb.trans_le hx.1)).ne'
  have h2 := (Real.sqrt_pos.mpr (ha.trans_le hy.1)).ne'
  change Real.sqrt (q (φ n) (S.move (φ n) x)) ≠ 0 at h1
  simp only [down,Function.comp_apply,mul_inv_cancel_left₀ h1,mul_inv_cancel_left₀ h2]

#print axioms roots_iff

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {u : E → ℝ} {v : ℕ → E → ℝ}
    {ν : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ν n)]
    {ε : ℕ → ℝ} {C : Set E}
variable {F : ℕ → (E → ℝ) → ℝ} {G : (E → ℝ) → ℝ≥0∞}

/-- Γ-convergence in (2.7) including the lower bound on each subsequence. -/
structure TLlimit (μ : Measure E) (ν : ℕ → Measure E)
    (F : ℕ → (E → ℝ) → ℝ) (G : (E → ℝ) → ℝ≥0∞) : Prop where
  below : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (u : E → ℝ) (v : ℕ → E → ℝ),
    MemLp u 2 μ → Tendsto (fun n => tl μ (ν (φ n)) u (v n)) atTop (𝓝 0) →
    G u ≤ liminf (fun n => ENNReal.ofReal (F (φ n) (v n))) atTop
  recover : ∀ u : E → ℝ, MemLp u 2 μ → ∃ v : ℕ → E → ℝ,
    Tendsto (fun n => tl μ (ν n) u (v n)) atTop (𝓝 0) ∧
    limsup (fun n => ENNReal.ofReal (F n (v n))) atTop ≤ G u

/-- Precompactness for arbitrary norm- and energy-bounded subsequences. -/
def TLcompact (μ : Measure E) (ν : ℕ → Measure E) (F : ℕ → (E → ℝ) → ℝ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (v : ℕ → E → ℝ) (M : ℝ),
    (∀ᶠ n in atTop, (∫ x, ‖v n x‖^2 ∂ν (ψ n)) ≤ M ∧ F (ψ n) (v n) ≤ M) →
    ∃ (φ : ℕ → ℕ) (u : E → ℝ), StrictMono φ ∧ MemLp u 2 μ ∧
      Tendsto (fun n => tl μ (ν (ψ (φ n))) u (v (φ n))) atTop (𝓝 0)

theorem to_limit {S : Sampling μ ν ε} (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ k, ∀ᵐ x ∂ν k, x ∈ C)
    (H : SampleLimit 2 S F G) : TLlimit μ ν F G := by
  constructor
  · intro φ hφ u v hu ht
    have hu' : MemLp u (↑(2:ℕ)) μ := by simpa using hu
    exact H.below φ hφ u v hu' (fun n => by simpa using S.finite_mem (φ n) (v n))
      ((tl_iff S hc hμ hν hφ hu').mp ht)
  intro u hu
  have hu' : MemLp u (↑(2:ℕ)) μ := by simpa using hu
  obtain ⟨v,_,ht,he⟩ := H.recover u hu'
  exact ⟨v,tl_of_pull S strictMono_id hu' (v:=v) ht,he⟩

theorem to_compact {S : Sampling μ ν ε} (H : SampleCompact 2 S F) : TLcompact μ ν F := by
  intro ψ hψ v M hM
  obtain ⟨φ,u,hφ,hu,he⟩ := H ψ hψ v (fun n => by simpa using S.finite_mem (ψ n) (v n)) M hM
  exact ⟨φ,u,hφ,by simpa using hu,tl_of_pull S (hψ.comp hφ) hu (v:=v ∘ φ) he⟩

#print axioms to_limit
#print axioms to_compact

end NonLocalLib.Application.G6.Physical
