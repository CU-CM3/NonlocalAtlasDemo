module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import NonLocalLib.Application.G5GraphLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, γ-convergence on the common TL¹ space

Extend the functionals by infinity off the corresponding marginals. A finite lower limit forces the target to have the sampling law.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical
open NonLocalLib.Kernel.CellAverage
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ ν : Measure E}
    {u v : E → ℝ} {T : E → E} {C : Set E}

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem tl_diagonal (hu : MemLp u 1 μ) : tlOne μ μ u u = 0 := by
  have h : MemLp u (↑(1:ℕ)) μ := by simpa using hu
  have hh := tl_le (MeasurePreserving.id μ) h h (δ:=0)
    (Eventually.of_forall fun _ => by simp)
  simpa [error,le_antisymm_iff, and_comm] using hh

omit [SecondCountableTopology E] [IsProbabilityMeasure ν] in
theorem marginal_integral {X : Type*} [MeasurableSpace X] {ξ : Measure X}
    {f : X → E} (h : MeasurePreserving f ξ ν) (g : BoundedContinuousFunction E ℝ) :
    (∫ x, g (f x) ∂ξ) = ∫ y, g y ∂ν := by
  conv_rhs => rw [← h.map_eq]
  exact (integral_map h.measurable.aemeasurable
    g.continuous.aestronglyMeasurable).symm

omit [SecondCountableTopology E] in
theorem plan_marginals (p : Joining μ ν) (g : BoundedContinuousFunction E ℝ) :
    dist (∫ x, g x ∂μ) (∫ y, g y ∂ν) ≤
      error p.law 1 (g ∘ Prod.fst) (g ∘ Prod.snd) := by
  have := p.prob
  have h1 : Integrable (fun p : E × E => g p.1) p.law :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (g.integrable μ)).comp_measurePreserving p.first)
  have h2 : Integrable (fun p : E × E => g p.2) p.law :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (g.integrable ν)).comp_measurePreserving p.second)
  rw [dist_eq_norm,← marginal_integral p.first g,← marginal_integral p.second g,
    ← integral_sub h1 h2]
  simp only [error,pow_one]
  exact norm_integral_le_integral_norm _

theorem near_plan_marginals (g : BoundedContinuousFunction E ℝ)
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    {α K : ℝ} (hk : 0 ≤ K)
    (hm : ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ α + K * dist x y)
    (ht : tlOne μ ν u v < α/(K+1)) :
    dist (∫ x, g x ∂μ) (∫ y, g y ∂ν) < 2*α := by
  have : Nonempty (Joining μ ν) := ⟨⟨μ.prod ν,measurePreserving_fst,measurePreserving_snd⟩⟩
  obtain ⟨p,hp⟩ := (ciInf_lt_iff (plan_floor μ ν u v)).mp ht
  have hh := plan_comparison p hc hμ hν
    (test_mem 1 g measurable_id) (test_mem 1 g measurable_id) hm
  refine ((plan_marginals p g).trans hh).trans_lt ?_
  have hq := (lt_div_iff₀ (by positivity : 0 < K+1)).mp hp
  have hnn : 0 ≤ location p := integral_nonneg fun _ => dist_nonneg
  have hne : 0 ≤ error p.law 1 (u ∘ Prod.fst) (v ∘ Prod.snd) := error_pos
  unfold cost at hq
  linarith only [hq,hnn,hne,mul_nonneg hne hk]

section
variable {ms : ℕ → Measure E} [∀ n, IsProbabilityMeasure (ms n)]
    {q : ℕ → E → ℝ} {ε : ℕ → ℝ}

theorem weak_projection (g : BoundedContinuousFunction E ℝ)
    (hc : IsCompact C) (hμ : ∀ᵐ x ∂μ, x ∈ C) (hms : ∀ n, ∀ᵐ x ∂ms n, x ∈ C)
    (ht : Tendsto (fun n => tlOne μ (ms n) u (q n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, g y ∂ms n) atTop (𝓝 (∫ x, g x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have ha : 0 < δ / 3 := by positivity
  obtain ⟨K,hk,hm⟩ := linear_modulus hc g ha
  have hb : 0 < δ / 3 / (K+1) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hb)] with n hn
  rw [dist_comm]
  exact (near_plan_marginals g hc hμ (hms n) hk hm hn).trans (by linarith)

theorem only_marginal (S : Sampling μ ms ε) (hc : IsCompact C)
    (hμ : ∀ᵐ x ∂μ, x ∈ C) (hν : ∀ᵐ x ∂ν, x ∈ C)
    (hms : ∀ n, ∀ᵐ x ∂ms n, x ∈ C) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (ht : Tendsto (fun n => tlOne ν (ms (φ n)) u (q n)) atTop (𝓝 0)) :
    ν = μ := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro g
  have hzero : Tendsto (fun n => tlOne μ (ms (φ n)) 0 0) atTop (𝓝 0) :=
    tl_of_pull S hφ (MemLp.zero) (v:=fun _ => 0) (by simp [error])
  exact tendsto_nhds_unique
    (weak_projection g hc hν (ms:=fun n => ms (φ n)) (fun n => hms _) ht)
    (weak_projection g hc hμ (ms:=fun n => ms (φ n)) (fun n => hms _) (q:=fun _ => 0) hzero)

end

#print axioms tl_diagonal
#print axioms marginal_integral
#print axioms plan_marginals
#print axioms near_plan_marginals
#print axioms weak_projection
#print axioms only_marginal

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical
variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {D : Set E}
    {μ : Measure E} [IsProbabilityMeasure μ] {ms : ℕ → Measure E}
    [∀ n, IsProbabilityMeasure (ms n)] {ε : ℕ → ℝ}
    {F : ℕ → (E → ℝ) → ℝ} {G : (E → ℝ) → ℝ≥0∞}

structure Point (D : Set E) where
  law : Measure E
  probability : IsProbabilityMeasure law
  carried : ∀ᵐ x ∂law, x ∈ D
  signal : E → ℝ
  finite : MemLp signal 1 law

def gap (p q : Point D) := tlOne p.law q.law p.signal q.signal

def extendAt (m : Measure E) (H : (E → ℝ) → ℝ≥0∞) (p : Point D) :=
  if p.law = m then H p.signal else ⊤

def onCloud (ms : ℕ → Measure E) (F : ℕ → (E → ℝ) → ℝ) (n : ℕ) :=
  extendAt (D:=D) (ms n) (fun f => ENNReal.ofReal (F n f))

structure Gamma (D : Set E) (J : ℕ → Point D → ℝ≥0∞) (H : Point D → ℝ≥0∞) : Prop where
  lower : ∀ p : Point D, ∀ q : ℕ → Point D,
    Tendsto (fun n => gap p (q n)) atTop (𝓝 0) →
    H p ≤ liminf (fun n => J n (q n)) atTop
  upper : ∀ p : Point D, ∃ q : ℕ → Point D,
    Tendsto (fun n => gap p (q n)) atTop (𝓝 0) ∧
    limsup (fun n => J n (q n)) atTop ≤ H p

omit [MetricSpace E] [BorelSpace E] [SecondCountableTopology E]
    [∀ n, IsProbabilityMeasure (ms n)] in
theorem finite_selection {q : ℕ → Point D}
    (h : liminf (fun n => onCloud ms F n (q n)) atTop ≠ ⊤) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, (q (φ n)).law = ms (φ n)) ∧
    Tendsto (fun n => ENNReal.ofReal (F (φ n) (q (φ n)).signal)) atTop
      (𝓝 (liminf (fun n => onCloud ms F n (q n)) atTop)) := by
  let f := fun n => onCloud ms F n (q n)
  obtain ⟨ι,ht,hi⟩ := exists_seq_tendsto_liminf (u:=f) (f:=atTop)
  obtain ⟨ψ,hψ,hm⟩ := strictMono_subseq_of_tendsto_atTop hi
  have he := ht.comp hψ.tendsto_atTop
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (lt_top_iff_ne_top.mpr h)))
  let φ := fun n => ι (ψ (n+N))
  have hφ : StrictMono (fun n => n+N) := fun _ _ h => Nat.add_lt_add_right h _
  have hh (n) : (q (φ n)).law = ms (φ n) := by
    by_contra hf
    have ha : onCloud ms F (φ n) (q (φ n)) < ⊤ := hN (n+N) (Nat.le_add_left N n)
    simp [onCloud,extendAt,hf] at ha
  refine ⟨φ,hm.comp hφ,hh,(he.comp hφ.tendsto_atTop).congr fun n => ?_⟩
  change onCloud ms F (φ n) (q (φ n)) = _
  simp only [onCloud,extendAt,ite_eq_left (hh n)]

theorem all_points (S : Sampling μ ms ε) (hb : Bornology.IsBounded D)
    [ProperSpace E] (hs : ∀ᵐ x ∂μ, x ∈ D) (ht : ∀ n, ∀ᵐ x ∂ms n, x ∈ D)
    (H : TLlimitOne μ ms F G) :
    Gamma D (onCloud ms F) (extendAt μ G) := by
  constructor
  · intro p q hh
    by_cases he : liminf (fun n => onCloud ms F n (q n)) atTop = ⊤
    · rw [he]; exact le_top
    obtain ⟨φ,hφ,hm,hl⟩ := finite_selection he
    have hc : Tendsto (fun n => tlOne p.law (ms (φ n)) p.signal (q (φ n)).signal)
        atTop (𝓝 0) := by
      refine (hh.comp hφ.tendsto_atTop).congr fun n => ?_
      change gap p (q (φ n)) = _
      rw [gap,hm]
    have := p.probability
    have hp : p.law = μ := only_marginal S hb.isCompact_closure
      (hs.mono fun _ hx => subset_closure hx) (p.carried.mono fun _ hx => subset_closure hx)
      (fun n => (ht n).mono fun _ hx => subset_closure hx) hφ
      (q:=fun n => (q (φ n)).signal) hc
    rw [extendAt,ite_eq_left hp]
    rw [hp] at hc
    have hu := p.finite
    rw [hp] at hu
    exact (H.below φ hφ p.signal (fun n => (q (φ n)).signal) hu hc).trans_eq hl.liminf_eq
  intro p
  by_cases hp : p.law = μ
  · have hu := p.finite
    rw [hp] at hu
    obtain ⟨v,he,hv⟩ := H.recover p.signal hu
    have hm (n) : MemLp (v n) 1 (ms n) :=
      (S.finite_mem n (v n)).mono_exponent (by norm_num)
    let q : ℕ → Point D := fun n => ⟨ms n,inferInstance,ht n,v n,hm n⟩
    refine ⟨q,?_,?_⟩
    · simpa only [gap,q,hp] using he
    · simpa only [onCloud,q,extendAt,ite_eq_left hp,ite_true] using hv
  refine ⟨fun _ => p,?_,?_⟩
  · have := p.probability
    simpa only [gap,tl_diagonal p.finite] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  rw [extendAt,ite_eq_right hp]
  exact le_top

#print axioms finite_selection
#print axioms all_points

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E} {y : ℕ → E} {e : E}
attribute [local instance] pointsLaw_prob

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [IsProbabilityMeasure μ] in
theorem tl_respects {f' g' : E → ℝ} (he : u =ᵐ[μ] f') (hv : v =ᵐ[ν] g') :
    tlOne μ ν u v = tlOne μ ν f' g' := by
  unfold tlOne
  apply iInf_congr
  intro p
  unfold cost NonLocalLib.Kernel.CellAverage.error
  congr 1
  apply integral_congr_ae
  filter_upwards [p.first.quasiMeasurePreserving.ae he,
    p.second.quasiMeasurePreserving.ae hv] with x hx hy
  simp only [Function.comp_apply,hx,hy]

omit [IsProbabilityMeasure μ] in
theorem sampled_inside (h : Region D μ ρ a b) (S : Sampling μ (pointsLaw y) (stepSize ε))
    (hs : ∀ k, MapsTo (S.move k) D D) (k : ℕ) : ∀ᵐ x ∂pointsLaw y k, x ∈ D := by
  rw [← (S.push k).map_eq,ae_map_iff (p:=fun x => x ∈ D)
    (S.push k).measurable.aemeasurable h.domain.measurableSet]
  exact h.concentrated.mono fun _ hx => hs _ hx

-- claim: G5-t1-1@1
/-- Theorem 1.1 on the entire common space. For almost every sample,
equation (4), extended by infinity away from the empirical law (5),
Γ-converges in TL¹(D) to (6) times (7), extended by infinity away
from the sampling law. The second component records both inequalities
directly on the varying L¹ spaces. -/
theorem theorem11_full (h : Region D μ ρ a b) (hw : Draws P μ Z) :
    ∀ᵐ outcome ∂P, ∀ ε, Bandwidth (finrank ℝ E) ε → ∀ η,
      Assumptions η (finrank ℝ E) → ∀ e : E, ‖e‖ = 1 →
        let y := fun i => Z i outcome
        Gamma D (onCloud (pointsLaw y) (graphTV η y ε))
          (extendAt μ (limitTV D μ ρ (tension η e))) ∧
        TLlimitOne μ (pointsLaw y) (graphTV η y ε) (limitTV D μ ρ (tension η e)) := by
  filter_upwards [matched h hw,theorem11 h hw] with outcome ht hl
  intro ε hε η hη e he y
  obtain ⟨_,hs⟩ := ht
  obtain ⟨S,_,hin⟩ := hs ε hε
  have H := hl ε hε η hη e he
  exact ⟨all_points S h.bounded h.concentrated (sampled_inside h S hin) H,H⟩

#print axioms tl_respects
#print axioms sampled_inside
#print axioms theorem11_full

end NonLocalLib.Application.G5.Variation
