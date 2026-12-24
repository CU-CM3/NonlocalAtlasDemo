module

public import NonLocalLib.Application.E6Functional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 / E6 · A direct minimization proof for the trace energy

Every minimizing sequence with bounded initial cost is Cauchy in the
trace and energy components. This gives existence on a closed graph
without identifying a weakly converging subsequence of pressure powers.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Minimize
open MeasureTheory Real Set Topology Filter E1Best E6Functional
open scoped ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p h R r ε : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : Lp ℝ q μ →L[ℝ] ℝ} {S : Set (Pair μ q H)}

theorem small (hp : Power p q) (hh : 0 < h) (hR : 0 < R) (hε : 0 < ε)
    (L : Lp ℝ q μ →L[ℝ] ℝ) :
    ∃ δ > (0:ℝ), ∀ u v : Pair μ q H,
      ‖u.1‖^p ≤ R → ‖v.1‖^p ≤ R →
      (cost p h L u + cost p h L v)/2 - cost p h L (mid u v) ≤ δ →
      dist u v < ε := by
  let η := min 1 (ε^p/(8*R))
  have hη : η ∈ Ioc (0:ℝ) 1 := ⟨by unfold η; positivity,min_le_left _ _⟩
  obtain ⟨C,hC,hq⟩ := E1Best.estimate (μ := μ) hp hη
  have hp' := hp.positive
  let δ := min (ε^p/(4*C*p)) (h/16*ε^2)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro u v hu hv hgap
  rw [E6Functional.split] at hgap
  have hl := lack_nn hp u v
  have h₁ : lack p u v ≤ δ*p :=
    (div_le_iff₀ hp').mp ((le_add_of_nonneg_right (by positivity)).trans hgap)
  have h₂ : h/8 * dist u.2 v.2^2 ≤ h/16*ε^2 :=
    (le_add_of_nonneg_left (div_nonneg hl hp'.le)).trans
      (hgap.trans (min_le_right _ _))
  rw [Prod.dist_eq,max_lt_iff]
  constructor
  · have h₃ : η*(8*R) ≤ ε^p :=
      (le_div_iff₀ (by positivity : (0:ℝ) < 8*R)).mp (min_le_right _ _)
    have h₄ : δ*(4*C*p) ≤ ε^p :=
      (le_div_iff₀ (by positivity : (0:ℝ) < 4*C*p)).mp (min_le_left _ _)
    have h₅ := mul_le_mul_of_nonneg_left h₁ hC.le
    have h₆ := mul_le_mul_of_nonneg_left (add_le_add hu hv) hη.1.le
    have he := hq _ _ _ (mid_ae u v)
    change dist u.1 v.1 ^ p ≤ η*(‖u.1‖^p+‖v.1‖^p) + C*lack p u v at he
    rw [← rpow_lt_rpow_iff dist_nonneg hε.le hp']
    linarith only [h₃,h₄,h₅,h₆,he,rpow_pos_of_pos hε p]
  by_contra! h
  have hs := pow_le_pow_left₀ hε.le h 2
  have ht := mul_le_mul_of_nonneg_left hs hh.le
  linarith only [h₂,ht,mul_pos hh (pow_pos hε 2)]

theorem minimize [CompleteSpace H] (hp : Power p q) (hh : 0 < h)
    (L : Lp ℝ q μ →L[ℝ] ℝ) (hne : S.Nonempty)
    (hmid : ∀ u ∈ S, ∀ v ∈ S, mid u v ∈ S)
    (hlim : ∀ (g : ℕ → Pair μ q H) (f : Pair μ q H),
      (∀ n, g n ∈ S) → Tendsto g atTop (𝓝 f) → f ∈ S) :
    ∃ u ∈ S, ∀ v ∈ S, cost p h L u ≤ cost p h L v := by
  obtain ⟨K,hK⟩ := lower (H := H) hp hh L
  let A := cost p h L '' S
  let d := sInf A
  have ha : A.Nonempty := hne.image _
  have hb : BddBelow A := by
    refine ⟨-K,?_⟩
    rintro _ ⟨x,_,rfl⟩
    have hp' := hp.positive
    have hn : 0 ≤ ‖x.1‖^p / (2*p) := by positivity
    exact (show -K ≤ ‖x.1‖^p/(2*p) - K by linarith).trans (hK x)
  obtain ⟨u,hu,ht,hs⟩ := exists_seq_tendsto_sInf ha hb
  choose v hv he using hs
  have hmin (x : Pair μ q H) (hx : x ∈ S) : d ≤ cost p h L x := csInf_le hb ⟨x,hx,rfl⟩
  let R := |(u 0 + K) * (2*p)| + 1
  have hR : 0 < R := by unfold R; positivity
  have hr (n : ℕ) : ‖(v n).1‖^p ≤ R := by
    have h₁ := (hK (v n)).trans ((he n).trans_le (hu (Nat.zero_le _)))
    have h₂ := (div_le_iff₀ (mul_pos (by norm_num) hp.positive)).mp (sub_le_iff_le_add.mp h₁)
    exact h₂.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have hc : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ,hδ,h⟩ := small (H := H) hp hh hR hε L
    obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (lt_add_of_pos_right d hδ)))
    refine ⟨N,fun i hi j hj => h _ _ (hr i) (hr j) ?_⟩
    rw [he i,he j]
    have h₁ := hmin _ (hmid _ (hv i) _ (hv j))
    linarith only [hN i hi,hN j hj,h₁]
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  have hx' : cost p h L x = d :=
    tendsto_nhds_unique (((continuous_cost hp h L).tendsto x).comp hx)
      (ht.congr' <| Eventually.of_forall fun i => (he i).symm)
  exact ⟨x,hlim v x hv hx,fun y hy => hx'.trans_le (hmin y hy)⟩

#print axioms minimize

end NonLocalLib.Application.E6Minimize
