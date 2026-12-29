module
public import NonLocalLib.Kernel.LineEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting line ends from a lower limit of layer volumes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] {w : Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)
variable {D : Set ℝ}

theorem ends_volume (hD : IsOpen D) {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ ends D) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A : Set ℝ,
      (∀ t ∈ D, ∀ r ∉ D, dist t r < ε → t ∈ A) →
      (S.card : ℝ≥0∞) * ENNReal.ofReal ε ≤ volume A := by
  have hL : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r ∈ S, ENNReal.ofReal ε ≤ volume (ball r ε ∩ D) :=
    (eventually_all_finset S).mpr fun r hr => ends_length (hS hr)
  filter_upwards [ends_separate S.finite_toSet,hL] with ε hε hlen
  intro A hA
  let F := fun r => ball r ε ∩ D
  have hd : (S : Set ℝ).PairwiseDisjoint F := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro z hz hz'
    have h₁ : dist z i < ε := hz.1
    have h₂ : dist z j < ε := hz'.1
    linarith [hε i hi j hj hij, dist_triangle i z j, dist_comm i z]
  have hi : (⋃ r ∈ S, F r) ⊆ A := by
    intro t ht
    obtain ⟨r,hr,ht⟩ := mem_iUnion₂.mp ht
    exact hA t ht.2 r (end_out (hS hr)) ht.1
  refine le_trans ?_ (measure_mono hi)
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball.inter hD.measurableSet)]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hlen

theorem ends_finite (hD : IsOpen D) {A : ℕ → Set ℝ}
    (hd : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0))
    (hA : ∀ n, ∀ t ∈ D, ∀ r ∉ D, dist t r < δ n → t ∈ A n)
    (hf : liminf (fun n => volume (A n) / ENNReal.ofReal (δ n)) atTop < ∞) :
    (ends D).Finite := by
  by_contra hi
  let L := liminf (fun n => volume (A n) / ENNReal.ofReal (δ n)) atTop
  obtain ⟨m,hm⟩ := exists_nat_gt L.toReal
  obtain ⟨S,hS,hc⟩ := Set.Infinite.exists_subset_card_eq hi m
  have hδ : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall hd⟩
  have hh : (S.card : ℝ≥0∞) ≤ L := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hδ.eventually (ends_volume hD hS)] with n hn
    rw [ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr (hd n)).ne')
      (.inl ENNReal.ofReal_ne_top)]
    exact hn (A n) (hA n)
  rw [hc] at hh
  exact hm.not_ge (by simpa using ENNReal.toReal_mono hf.ne hh)

#print axioms ends_volume
#print axioms ends_finite

end NonLocalLib.Kernel.SliceLimit
