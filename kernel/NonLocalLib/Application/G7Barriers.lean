module

public import NonLocalLib.Kernel.GraphGame
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · Barriers and uniform convergence on a compact domain

Calder, arXiv:1711.10144v4, PDF pp. 7–8, 22–23, 26.
These deterministic implications apply once the graph barriers
and approximation hypotheses hold, for example in the intended
regime p > d ≥ 2 if the probabilistic estimates are supplied.
-/

public section
namespace NonLocalLib.Application.G7Barriers
open Filter Topology Real Set NonLocalLib.Kernel.GraphGame

-- claim: G7-t2@1
/-- Bootstrap a symmetric family of barriers from labels to all
vertex pairs via discrete comparison, as in (54)–(57). Assume
the supersolution and subsolution estimates off the labels and
the center, and the pair bound at the labels. In particular this
does not construct the local barrier or assert its probability. -/
theorem all_pairs {V : Type*} [Fintype V] [Nonempty V]
    (r : Rule V) {O : Set V} {u : V → ℝ} {B : V → V → ℝ}
    (paths : r.Reaches O)
    (symm : ∀ x y, B x y = B y x) (diag : ∀ x, 0 ≤ B x x)
    (lab : ∀ x ∈ O, ∀ y ∈ O, |u x-u y| ≤ B x y)
    (upper : ∀ y x, x ∉ O → x ≠ y → r.op (fun z => u y + B z y) x ≤ r.op u x)
    (lower : ∀ y x, x ∉ O → x ≠ y → r.op u x ≤ r.op (fun z => u y - B z y) x) :
    ∀ x y, |u x-u y| ≤ B x y := by
  have extend (y : V) (h : ∀ x ∈ O, |u x-u y| ≤ B x y) :
      ∀ x, |u x-u y| ≤ B x y := by
    let A := insert y O
    have hit : r.Reaches A := by
      intro x
      obtain ⟨z, hz, path⟩ := paths x
      exact ⟨z, mem_insert_of_mem _ hz, path⟩
    have bd (x : V) (hx : x ∈ A) : |u x-u y| ≤ B x y := by
      rcases mem_insert_iff.mp hx with e|h'
      · subst x
        simpa using diag y
      · exact h x h'
    have up : u ≤ fun z => u y + B z y := by
      apply r.compare hit
      · intro x hx
        exact upper y x (fun h' => hx (mem_insert_of_mem _ h'))
          (fun h' => hx (mem_insert_iff.mpr (.inl h')))
      · intro x hx
        linarith [(abs_le.mp (bd x hx)).2]
    have lo : (fun z => u y - B z y) ≤ u := by
      apply r.compare hit
      · intro x hx
        exact lower y x (fun h' => hx (mem_insert_of_mem _ h'))
          (fun h' => hx (mem_insert_iff.mpr (.inl h')))
      · intro x hx
        linarith [(abs_le.mp (bd x hx)).1]
    intro x
    exact abs_le.mpr ⟨by linarith [lo x], by linarith [up x]⟩
  intro x y
  refine extend y (fun z hz => ?_) x
  rw [abs_sub_comm, symm z y]
  exact extend z (fun w hw => lab w hw z hz) y

#print axioms all_pairs

-- claim: G7-t1@1
/-- Compactness step for (65). On a compact domain, upgrade a
pointwise convergent subsequence of the projected functions to
uniform convergence despite the additive errors in (64).
The modulus here is C d^α + eₙ after projection. The pointwise
subsequence, the discrete estimate, identification of the limit
and optimal Hölder regularity are separate requirements. -/
theorem projected {X : Type*} [MetricSpace X] [CompactSpace X]
    {F : ℕ → X → ℝ} {u : X → ℝ} {α C : ℝ} {e : ℕ → ℝ}
    (ha : 0 < α) (hc : 0 ≤ C) (he : Tendsto e atTop (𝓝 0))
    (hm : ∀ n x y, |F n x - F n y| ≤ C * dist x y ^ α + e n)
    (hl : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (u x))) :
    (∀ x y, |u x-u y| ≤ C * dist x y ^ α) ∧ TendstoUniformly F u atTop := by
  have h (x y : X) : |u x-u y| ≤ C * dist x y ^ α := by
    have ht := he.const_add (C * dist x y ^ α)
    rw [add_zero] at ht
    exact le_of_tendsto_of_tendsto' ((hl x).sub (hl y)).abs ht (fun n => hm n x y)
  refine ⟨h, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  have hδ : ∃ δ : ℝ, 0 < δ ∧ C * δ^α < ε/4 := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := α) (Or.inr ha.le)
    rw [zero_rpow ha.ne'] at ht
    have hp := ht.const_mul C
    rw [mul_zero] at hp
    obtain ⟨n, hn⟩ := (hp.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
    exact ⟨1/((n:ℝ)+1), by positivity, hn⟩
  obtain ⟨δ, hd, hd'⟩ := hδ
  obtain ⟨t, ht, hn⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := X)).totallyBounded δ hd
  have hnet : ∀ᶠ n in atTop, ∀ y ∈ t, |u y-F n y| < ε/4 := by
    refine (eventually_all_finite ht).mpr ?_
    intro y _
    have ht' := ((hl y).const_sub (u y)).abs
    rw [sub_self, abs_zero] at ht'
    exact ht'.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hnet, he.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))]
    with n h1 h2 x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hn (mem_univ x))
  have hy' := (mul_le_mul_of_nonneg_left (rpow_le_rpow dist_nonneg
    (Metric.mem_ball.mp hxy).le ha.le) hc).trans hd'.le
  rw [Real.dist_eq]
  have hi := abs_sub_le (u x) (u y) (F n x)
  have hj := abs_sub_le (u y) (F n y) (F n x)
  rw [abs_sub_comm (F n y) (F n x)] at hj
  linarith [h x y, hm n x y, h1 y hy]

#print axioms projected

end NonLocalLib.Application.G7Barriers
