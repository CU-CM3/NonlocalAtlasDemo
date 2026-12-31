module

public import NonLocalLib.Application.G6Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal centers, positive cells and zero mass on ties
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

def ties (z : I → H) (i j : I) :=
  {x | nearest z x = dist x (z i) ∧ nearest z x = dist x (z j)}

omit [InnerProductSpace ℝ H] [Fintype I] [Nonempty I] in
theorem closed_ties (z : I → H) (i j : I) : IsClosed (ties z i j) := by
  have hc : Continuous (nearest z) := (lipschitz_infDist_pt _).continuous
  exact (isClosed_eq hc (continuous_id.dist continuous_const)).inter
    (isClosed_eq hc (continuous_id.dist continuous_const))

omit [InnerProductSpace ℝ H] [Fintype I] [Nonempty I] in
theorem test_center (z : I → H) (x : H) (i : I) : nearest z x ^ 2 ≤ dist x (z i) ^ 2 :=
  pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem (mem_range_self i)) _

/-- A deterministic two-sided move of just the i-th center. Away from
a tie the linear terms cancel. On a tie one may leave the point with
the other center in the less favorable move. -/
theorem perturb_pair (z : I → H) {i j : I} (hij : j ≠ i) (t : ℝ) (x : H) :
    let d := z j - z i
    let p := Function.update z i (z i + t • d)
    let q := Function.update z i (z i - t • d)
    nearest p x ^ 2 + nearest q x ^ 2 +
      (ties z i j).indicator (fun _ => t * ‖d‖ ^ 2) x ≤
      nearest z x ^ 2 + nearest z x ^ 2 + 2 * t^2 * ‖d‖^2 := by
  intro d p q
  have hp := test_center p x i
  have hq := test_center q x i
  rw [show p i = z i + t • d from Function.update_self ..,dist_eq_norm,← sub_sub,
    norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hp
  rw [show q i = z i - t • d from Function.update_self ..,dist_eq_norm,sub_sub_eq_add_sub,
    add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at hq
  by_cases hx : x ∈ ties z i j
  · rw [indicator_of_mem hx]
    have hc := test_center q x j
    rw [show q j = z j from Function.update_of_ne hij _ _ ,← hx.2] at hc
    have he := congrArg (fun a : ℝ => a ^ 2) (hx.2.symm.trans hx.1)
    simp only [dist_eq_norm,show x - z j = x - z i - d by dsimp [d]; abel,
      norm_sub_sq_real (x - z i) d] at he
    rw [hx.1,dist_eq_norm] at hc ⊢
    linarith only [hc,hp,congrArg (t * ·) he, mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)]
  rw [indicator_of_notMem hx,add_zero]
  obtain ⟨l,hl⟩ := hit z x
  by_cases hl' : l = i
  · subst l
    rw [hl,dist_eq_norm]
    linarith only [hp,hq]
  have ha := test_center p x l
  have hb := test_center q x l
  rw [show p l = z l from Function.update_of_ne hl' _ _,← hl] at ha
  rw [show q l = z l from Function.update_of_ne hl' _ _,← hl] at hb
  linarith only [ha,hb,mul_nonneg (sq_nonneg t) (sq_nonneg ‖d‖)]

#print axioms closed_ties
#print axioms test_center
#print axioms perturb_pair

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

variable [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsProbabilityMeasure ν]

variable {z : I → H}

def Best (ν : Measure H) (z : I → H) := ∀ w : I → H, cost ν z ≤ cost ν w

omit [InnerProductSpace ℝ H] [BorelSpace H] in
theorem Best.distinct (best : Best ν z) (hx : MemLp id 2 ν) (embed : I ↪ ν.support) :
    Function.Injective z := by
  intro i j hij
  by_contra hn
  have inrange (k : I) : ∃ l, z l = (embed k).val := by
    let a := (embed k).val
    let w := Function.update z i a
    have hl (x) : nearest w x ^ 2 ≤ nearest z x ^ 2 := by
      obtain ⟨l,he⟩ := hit z x
      rw [he]
      by_cases hli : l = i
      · rw [hli,hij,← show w j = z j from Function.update_of_ne (Ne.symm hn) _ _]
        exact test_center _ _ _
      rw [← show w l = z l from Function.update_of_ne hli _ _]
      exact test_center _ _ _
    let d (x : H) := nearest z x ^ 2 - nearest w x ^ 2
    have hz : Integrable (fun x => nearest z x ^ 2) ν := (square_integrable hx z).integrable_sq
    have hw : Integrable (fun x => nearest w x ^ 2) ν := (square_integrable hx w).integrable_sq
    have hnn : 0 ≤ d := fun x => sub_nonneg.mpr (hl x)
    have he : d =ᵐ[ν] 0 := by
      apply (integral_eq_zero_iff_of_nonneg hnn (hz.sub hw)).mp
      apply le_antisymm _ (integral_nonneg hnn)
      unfold d
      rw [integral_sub hz hw]
      exact sub_nonpos.mpr (best w)
    have hd : Continuous d := ((continuous_infDist_pt (range z)).pow 2).sub
      ((continuous_infDist_pt (range w)).pow 2)
    have ha : d a = 0 := by
      by_contra hne
      have hp := (Measure.mem_support_iff_forall _).mp (embed k).property
        {x | d x ≠ 0} (hd.continuousAt.eventually (isOpen_ne.mem_nhds hne))
      exact hp.ne' (ae_iff.mp he)
    obtain ⟨l,hl'⟩ := hit z a
    have hw0 : nearest w a = 0 := infDist_zero_of_mem ⟨i,Function.update_self ..⟩
    unfold d at ha
    rw [hl',hw0,zero_pow (by decide : 2 ≠ 0),sub_zero] at ha
    exact ⟨l,(dist_eq_zero.mp (sq_eq_zero_iff.mp ha)).symm⟩
  choose f hf using inrange
  have hi : Function.Injective f := by
    intro k l he
    exact embed.injective (Subtype.ext ((hf k).symm.trans ((congrArg z he).trans (hf l))))
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective hi i
  obtain ⟨l,hl⟩ := Finite.surjective_of_injective hi j
  have he : k = l := embed.injective (Subtype.ext (by rw [← hf,← hf,hk,hl,hij]))
  exact hn (hk.symm.trans ((congrArg f he).trans hl))

theorem Best.null (best : Best ν z) (hx : MemLp id 2 ν) {i j : I} (h : z j ≠ z i) :
    ν (ties z i j) = 0 := by
  have hs := (closed_ties z i j).measurableSet
  let D := ‖z j - z i‖ ^ 2
  have hd : 0 < D := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have hi (w : I → H) : Integrable (fun x => nearest w x ^ 2) ν :=
    (square_integrable hx w).integrable_sq
  have small (t : ℝ) (ht : 0 < t) : ν.real (ties z i j) ≤ 2*t := by
    let d := z j - z i
    let p := Function.update z i (z i + t • d)
    let q := Function.update z i (z i - t • d)
    have hg := (integrable_const (μ:=ν) (t*D)).indicator hs
    have hr := integrable_const (μ:=ν) (2*t^2*D)
    have H := integral_mono (((hi p).add (hi q)).add hg) (((hi z).add (hi z)).add hr)
      (perturb_pair z (i:=i) (j:=j) (fun he => h (congrArg z he)) t)
    rw [integral_add' ((hi p).add (hi q)) hg,integral_add' (hi p) (hi q),
      integral_indicator_const _ hs,smul_eq_mul,integral_add' ((hi z).add (hi z)) hr,
      integral_add' (hi z) (hi z),integral_const,probReal_univ,one_smul] at H
    change cost ν p + cost ν q + _ ≤ cost ν z + cost ν z + _ at H
    apply (mul_le_mul_iff_left₀ (mul_pos ht hd)).mp
    linarith only [best p,best q,H]
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! ht
  linarith only [ht,small (ν.real (ties z i j) / 4) (by positivity)]

#print axioms Best.distinct
#print axioms Best.null

end NonLocalLib.Application.G6.Clustering

namespace NonLocalLib.Application.G6.Clustering
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost
open scoped RealInnerProductSpace Classical ENNReal NNReal

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype I] [Nonempty I]

def Unambiguous (z : I → H) (x : H) :=
  ∀ i j, nearest z x = dist x (z i) → nearest z x = dist x (z j) → i = j

omit [InnerProductSpace ℝ H] [Nonempty I] in
theorem Unambiguous.eventual {z : I → H} {x : H} (h : Unambiguous z x)
    {v : ℕ → I → H} {u : ℕ → H} (hv : Tendsto v atTop (𝓝 z)) (hu : Tendsto u atTop (𝓝 x))
    {i : I} (hi : nearest z x = dist x (z i)) :
    ∀ᶠ n in atTop, ∀ j, nearest (v n) (u n) = dist (u n) (v n j) → j = i := by
  apply eventually_all.mpr
  intro j
  by_cases he : j = i
  · exact Eventually.of_forall fun _ _ => he
  have hlt : dist x (z i) < dist x (z j) := by
    rw [← hi]
    exact lt_of_le_of_ne (infDist_le_dist_of_mem (mem_range_self _)) fun h' => he (h j i h' hi)
  have hh (l) := hu.dist (tendsto_pi_nhds.mp hv l)
  filter_upwards [((hh i).sub (hh j)).eventually (gt_mem_nhds (sub_neg.mpr hlt))] with n hn he'
  have hl : nearest (v n) (u n) ≤ dist (u n) (v n i) :=
    infDist_le_dist_of_mem (mem_range_self _)
  rw [he'] at hl
  exact ((sub_neg.mp hn).not_ge hl).elim

variable [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [IsProbabilityMeasure ν]

theorem Best.unique {z : I → H} (best : Best ν z) (hx : MemLp id 2 ν)
    (embed : I ↪ ν.support) : ∀ᵐ x ∂ν, Unambiguous z x := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases he : i = j
  · exact Eventually.of_forall fun _ _ _ => he
  have hn : ∀ᵐ x ∂ν, x ∉ ties z i j := by
    rw [ae_iff]
    simpa using best.null hx ((best.distinct hx embed).ne (Ne.symm he))
  exact hn.mono fun _ h hi hj => (h ⟨hi,hj⟩).elim

/-- A deterministic, measurable tie choice for a limiting partition.
All other nearest assignments agree with it almost everywhere. -/
def Cell [LinearOrder I] (z : I → H) (i : I) : Set H :=
  {x | nearest z x = dist x (z i) ∧ ∀ j, j < i → nearest z x ≠ dist x (z j)}

omit [InnerProductSpace ℝ H] [Nonempty I] in
theorem measurable_cell [LinearOrder I] (z : I → H) (i : I) :
    MeasurableSet (Cell z i) := by
  have hc (j : I) : MeasurableSet {x | nearest z x = dist x (z j)} :=
    (isClosed_eq (continuous_infDist_pt (range z)) (continuous_id.dist continuous_const)).measurableSet
  unfold Cell
  rw [ofPred_and]
  refine (hc i).inter ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => (hc j).compl

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem partition [LinearOrder I] (z : I → H) (x : H) : ∃! i, x ∈ Cell z i := by
  let A := Finset.univ.filter fun j => nearest z x = dist x (z j)
  have hm (j) : j ∈ A ↔ nearest z x = dist x (z j) := by simp [A]
  obtain ⟨k,hk⟩ := hit z x
  have ha : A.Nonempty := ⟨k,(hm k).mpr hk⟩
  have hmin := A.min'_mem ha
  refine ⟨A.min' ha,⟨(hm _).mp hmin,fun j hj he =>
    hj.not_ge (A.min'_le _ ((hm j).mpr he))⟩,fun j hj => ?_⟩
  exact le_antisymm (not_lt.mp fun he => hj.2 _ he ((hm _).mp hmin))
    (A.min'_le _ ((hm j).mpr hj.1))

omit [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem matches_cell [LinearOrder I] {z : I → H} {x : H} (h : Unambiguous z x)
    {v : ℕ → I → H} {u : ℕ → H} (hv : Tendsto v atTop (𝓝 z)) (hu : Tendsto u atTop (𝓝 x))
    (i : I) :
    ∀ᶠ n in atTop, ∀ j, nearest (v n) (u n) = dist (u n) (v n j) →
      (j = i ↔ x ∈ Cell z i) := by
  obtain ⟨l,hl,hh⟩ := partition z x
  filter_upwards [h.eventual hv hu hl.1] with n hn j hj
  rw [hn j hj]
  exact ⟨fun he => he ▸ hl,fun hi => (hh i hi).symm⟩

#print axioms Unambiguous.eventual
#print axioms Best.unique
#print axioms measurable_cell
#print axioms partition
#print axioms matches_cell

end NonLocalLib.Application.G6.Clustering
