module

public import NonLocalLib.Application.F5RoundTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# F5 · Existence by submodularity of the fractional perimeter

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, Theorem 3.2.
The union of a tail of almost minimizers is still an almost minimizer
when the deficits are summable. The decreasing intersection of such
unions attains the infimum. This argument needs no compactness premise.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5Minimum
open MeasureTheory NonLocalLib.Application.F5 Filter Topology Set
open scoped ENNReal

variable {n : ℕ} {B E F G : Set (Space n)} {s : ℝ}

private theorem intersection (hF : F ∈ admissible B E) (hG : G ∈ admissible B E) :
    F ∩ G ∈ admissible B E := by
  refine ⟨hF.1.inter hG.1, fun x hx => ?_⟩
  simp [hF.2 x hx, hG.2 x hx]

private theorem union (hF : F ∈ admissible B E) (hG : G ∈ admissible B E) :
    F ∪ G ∈ admissible B E := by
  refine ⟨hF.1.union hG.1, fun x hx => ?_⟩
  simp [hF.2 x hx, hG.2 x hx]

theorem submodular (s : ℝ) (hb : MeasurableSet B)
    (hf : MeasurableSet F) (hg : MeasurableSet G) :
    perimeter s B (F ∪ G) + perimeter s B (F ∩ G) ≤
      perimeter s B F + perimeter s B G := by
  classical
  unfold perimeter
  rw [← lintegral_add_left (pairMeasurable s hb (hf.union hg)),
    ← lintegral_add_left (pairMeasurable s hb hf)]
  refine lintegral_mono fun z => ?_
  by_cases hx : z.1 ∈ F <;> by_cases hy : z.2 ∈ F <;>
    by_cases hu : z.1 ∈ G <;> by_cases hv : z.2 ∈ G <;>
    simp [pairs, indicator, hx, hy, hu, hv]

private def δ (k : ℕ) := 1 / (k+1 : ℝ)
private def defect (k : ℕ) := ENNReal.ofReal (δ k - δ (k+1))

private theorem decrease (k : ℕ) : δ (k+1) < δ k := by
  unfold δ
  apply one_div_lt_one_div_of_lt (by positivity)
  exact_mod_cast Nat.lt_succ_self (k+1)

private theorem telescope (k : ℕ) :
    defect k + ENNReal.ofReal (δ (k+1)) = ENNReal.ofReal (δ k) := by
  unfold defect
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr (decrease k).le) (by unfold δ; positivity),
    sub_add_cancel]

private def block (A : ℕ → Set (Space n)) (k : ℕ) : ℕ → Set (Space n)
  | 0 => A k
  | m+1 => A k ∪ block A (k+1) m

private def tail (A : ℕ → Set (Space n)) (k : ℕ) := ⋃ m, block A k m

variable {A : ℕ → Set (Space n)}

private theorem legal (ha : ∀ k, A k ∈ admissible B E) (k m : ℕ) :
    block A k m ∈ admissible B E := by
  induction m generalizing k with
  | zero => exact ha k
  | succ m ih => exact union (ha k) (ih (k+1))

private theorem upper (hb : MeasurableSet B) (ha : ∀ k, A k ∈ admissible B E)
    {a : ℝ≥0∞} (hf : a ≠ ∞) (lower : ∀ F ∈ admissible B E, a ≤ perimeter s B F)
    (close : ∀ k, perimeter s B (A k) ≤ a + defect k) (k m : ℕ) :
    perimeter s B (block A k m) ≤ a + ENNReal.ofReal (δ k) := by
  induction m generalizing k with
  | zero =>
    refine (close k).trans (add_le_add le_rfl ?_)
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ (by unfold δ; positivity))
  | succ m ih =>
    have h := legal ha (k+1) m
    apply (ENNReal.add_le_add_iff_right hf).mp
    refine (add_le_add le_rfl (lower _ (intersection (ha k) h))).trans ?_
    refine (submodular s hb (ha k).1 h.1).trans ?_
    refine (add_le_add (close k) (ih (k+1))).trans ?_
    rw [add_add_add_comm, telescope]
    exact le_of_eq (by ac_rfl)

private theorem tail_legal (ha : ∀ k, A k ∈ admissible B E) (k : ℕ) :
    tail A k ∈ admissible B E := by
  refine ⟨MeasurableSet.iUnion fun m => (legal ha k m).1, fun x hx => ?_⟩
  constructor
  · intro h
    obtain ⟨m, hm⟩ := mem_iUnion.mp h
    exact ((legal ha k m).2 x hx).mp hm
  intro h
  exact mem_iUnion.mpr ⟨0, ((legal ha k 0).2 x hx).mpr h⟩

private theorem tail_limit (A : ℕ → Set (Space n)) (k : ℕ) :
    setLimit (block A k) (tail A k) := by
  have hstep (k m : ℕ) : block A k m ⊆ block A k (m+1) := by
    induction m generalizing k with
    | zero => exact subset_union_left
    | succ m ih => exact union_subset_union_right _ (ih (k+1))
  have hmono := monotone_nat_of_le_succ (hstep k)
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ tail A k
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    filter_upwards [eventually_ge_atTop m] with j hj
    exact iff_of_true (hmono hj hm) hx
  exact Eventually.of_forall fun j =>
    iff_of_false (fun hj => hx (mem_iUnion.mpr ⟨j,hj⟩)) hx

private theorem limit (A : ℕ → Set (Space n)) :
    setLimit (tail A) (⋂ k, tail A k) := by
  have hanti : Antitone (tail A) := by
    refine antitone_nat_of_succ_le fun k x h => ?_
    obtain ⟨m, hm⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨m+1, Or.inr hm⟩
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ ⋂ k, tail A k
  · exact Eventually.of_forall fun j => iff_of_true (mem_iInter.mp hx j) hx
  have hn := hx
  simp only [mem_iInter, not_forall] at hn
  obtain ⟨k, hk⟩ := hn
  filter_upwards [eventually_ge_atTop k] with j hj
  exact iff_of_false (fun h => hk (hanti hj h)) hx

private theorem exists_optimal (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E) :
    ∃ F ∈ admissible B E, perimeter s B F =
      sInf (perimeter s B '' admissible B E) := by
  let S := perimeter s B '' admissible B E
  let a := sInf S
  have hE : E ∈ admissible B E := ⟨he, fun _ _ => Iff.rfl⟩
  have hlo (F) (hF : F ∈ admissible B E) : a ≤ perimeter s B F :=
    sInf_le ⟨F, hF, rfl⟩
  by_cases ht : a = ∞
  · exact ⟨E, hE, le_antisymm (le_top.trans_eq ht.symm) (hlo _ hE)⟩
  have hex (k : ℕ) : ∃ F ∈ admissible B E, perimeter s B F ≤ a + defect k := by
    have hpos : 0 < defect k := ENNReal.ofReal_pos.mpr (sub_pos.mpr (decrease k))
    have hlt : a < a + defect k := ENNReal.lt_add_right ht hpos.ne'
    obtain ⟨_, ⟨F,hF,rfl⟩, h⟩ :=
      exists_lt_of_csInf_lt (show S.Nonempty from ⟨_, E, hE, rfl⟩) hlt
    exact ⟨F,hF,h.le⟩
  choose A ha hclose using hex
  have hT (k) := tail_legal ha k
  have hle (k : ℕ) : perimeter s B (tail A k) ≤ a + ENNReal.ofReal (δ k) := by
    apply (perimeterLiminf s hb (fun m => (legal ha k m).1) (tail_limit A k)).trans
    exact (liminf_le_liminf (Eventually.of_forall (upper hb ha ht hlo hclose k))).trans
      (tendsto_const_nhds (f := atTop) (x := a + ENNReal.ofReal (δ k))).liminf_eq.le
  let F := ⋂ k, tail A k
  have hF : F ∈ admissible B E := by
    refine ⟨MeasurableSet.iInter fun k => (hT k).1, fun x hx => ?_⟩
    exact ⟨fun h => ((hT 0).2 x hx).mp (mem_iInter.mp h 0),
      fun h => mem_iInter.mpr fun k => ((hT k).2 x hx).mpr h⟩
  refine ⟨F,hF,le_antisymm ?_ (hlo F hF)⟩
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun k => a + ENNReal.ofReal (δ k)) atTop (𝓝 a) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero, add_zero] using
      tendsto_const_nhds (x := a) |>.add (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hd)
  apply (perimeterLiminf s hb (fun k => (hT k).1) (limit A)).trans
  exact (liminf_le_liminf (Eventually.of_forall hle)).trans hl.liminf_eq.le

-- claim: F5-t3-2@1
/-- Theorem 3.2 on p. 4, stated for any measurable domain. Exterior
agreement is setwise. The minimum is attained as an extended nonnegative
integral, and is finite whenever one competitor has finite energy. -/
theorem existence (s : ℝ) (hb : MeasurableSet B)
    (he : MeasurableSet E) (hext : E ⊆ Bᶜ) :
    ∃ F : Set (Space n), MeasurableSet F ∧ F ∩ Bᶜ = E ∧
      perimeter s B F = sInf (perimeter s B '' {G | MeasurableSet G ∧ G ∩ Bᶜ = E}) ∧
      (∀ G, MeasurableSet G → G ∩ Bᶜ = E → perimeter s B G ≠ ∞ → perimeter s B F ≠ ∞) := by
  have had : admissible B E = {G | MeasurableSet G ∧ G ∩ Bᶜ = E} := by
    ext G
    constructor
    · rintro ⟨hg,h⟩
      refine ⟨hg, ?_⟩
      ext x
      exact ⟨fun hx => (h x hx.2).mp hx.1, fun hx => ⟨(h x (hext hx)).mpr hx, hext hx⟩⟩
    rintro ⟨hg,h⟩
    refine ⟨hg, fun x hx => ?_⟩
    rw [← h, mem_inter_iff, mem_compl_iff, and_iff_left hx]
  obtain ⟨F,hF,hmin⟩ := exists_optimal s hb he
  rw [had] at hF hmin
  refine ⟨F,hF.1,hF.2,hmin, fun G hg h hfin => ?_⟩
  exact ne_top_of_le_ne_top hfin (hmin.trans_le (sInf_le ⟨G,⟨hg,h⟩,rfl⟩))

#print axioms existence

end NonLocalLib.Application.F5Minimum
