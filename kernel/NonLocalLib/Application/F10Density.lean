module

public import NonLocalLib.Application.F10Green
public import NonLocalLib.Application.F10Spectral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F10Density

open MeasureTheory Set Filter Metric Topology NonLocalLib.Application.F5
open NonLocalLib.Application.F10Graph NonLocalLib.Application.F10Poincare NonLocalLib.Application.F10BoundaryCost
open scoped ENNReal RealInnerProductSpace ContDiff

variable {n : ℕ} [NeZero n] {Ω : Set (Space n)} {s : ℝ}

local notation "R" => Space n
local notation "X" => Lp ℝ 2 (volume : Measure R)

def Supported (Ω : Set R) (w : X) := ∀ᵐ x ∂volume, x ∉ Ω → w x = 0

theorem dense (hs : 0 < s) (h1 : s < 1) (ho : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {w : X} (hw : Supported Ω w)
    (he : ∀ v, ⟪state Ω s v,w⟫ = 0) : w = 0 := by
  have h : ⇑w =ᵐ[volume] 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((Lp.memLp w).locallyIntegrable (by norm_num)) ?_
    intro ψ hψ hc
    obtain ⟨M,hM⟩ := F10Smooth.smooth (hψ.of_le (by norm_num))
      (hc.exists_bound_of_continuous hψ.continuous) hb
    obtain ⟨v,hv⟩ := lift (admissible_smooth hs h1 hb ho hM)
    rw [← he v,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv.2.1,hw] with x hx hx'
    change state Ω s v x = _ at hx
    by_cases h : x ∈ Ω
    · simp [hx,h,mul_comm]
    simp [hx' h]
  exact Lp.ext (h.trans (Lp.coeFn_zero _ _ _).symm)

theorem pieces (ho : IsOpen Ω) (hp : 0 < volume Ω) (m : ℕ) :
    ∃ B : Fin m → Set R, (∀ i, IsOpen (B i) ∧ B i ⊆ Ω ∧ 0 < volume (B i)) ∧
    (∀ i j, i ≠ j → ∀ x ∈ B i, x ∉ B j) := by
  have hinf : Ω.Infinite := fun h => hp.ne' (h.measure_zero _)
  let z (i : Fin m) := (hinf.natEmbedding Ω i.val).val
  have inj : Function.Injective z := by
    intro i j hij
    exact Fin.ext ((hinf.natEmbedding Ω).injective (Subtype.ext hij))
  let C (i j : Fin m) := {x : R | i ≠ j → dist x (z i) < dist x (z j)}
  let B (i : Fin m) := Ω ∩ ⋂ j, C i j
  refine ⟨B,fun i => ?_,?_⟩
  · have h : IsOpen (B i) := by
      refine ho.inter (isOpen_iInter_of_finite (fun j => ?_))
      by_cases he : i = j
      · simp [C,he]
      simp only [C,he,ne_eq,not_false_eq_true,true_implies]
      exact isOpen_lt (by fun_prop) (by fun_prop)
    refine ⟨h,inter_subset_left,h.measure_pos _ ⟨z i,(hinf.natEmbedding Ω i.val).property,?_⟩⟩
    refine mem_iInter.mpr (fun j hne => ?_)
    rw [dist_self]
    exact dist_pos.mpr (inj.ne hne)
  intro i j hne x hx hy
  exact (mem_iInter.mp hx.2 j hne).not_ge (mem_iInter.mp hy.2 i hne.symm).le


theorem infinite {ι : Type} (ho : IsOpen Ω) (hp : 0 < volume Ω)
    (hb : Bornology.IsBounded Ω) (v : ι → X)
    (hs : ∀ w : X, Supported Ω w → (∀ i, ⟪v i,w⟫ = 0) → w = 0) : Infinite ι := by
  classical
  by_contra hn
  let _ : Fintype ι := @Fintype.ofFinite _ (not_infinite_iff_finite.mp hn)
  let m := Fintype.card ι + 1
  obtain ⟨B,hB,hd⟩ := pieces ho hp m
  have hmem (i : Fin m) : MemLp ((B i).indicator (fun _ => (1:ℝ))) 2 volume :=
    memLp_indicator_const 2 (hB i).1.measurableSet.nullMeasurableSet 1
      (Or.inr (hb.subset (hB i).2.1).measure_lt_top.ne)
  let b (i : Fin m) : X := (hmem i).toLp _
  let U (a : Fin m → ℝ) : X := ∑ i, a i • b i
  let T : (Fin m → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun a j => ⟪v j,U a⟫
      map_add' := by
        intro a c
        ext j
        simp [U,add_smul,Finset.sum_add_distrib,inner_add_right]
      map_smul' := by
        intro r a
        ext j
        simp [U, mul_smul,← Finset.smul_sum,real_inner_smul_right] }
  have hi : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro a ha
    have he : ∀ᵐ x ∂volume, U a x = ∑ i, a i * (B i).indicator (fun _ => (1:ℝ)) x := by
      filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => a i • b i),
        ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (b i)),
        ae_all_iff.mpr (fun i => (hmem i).coeFn_toLp)] with x hx hg hw
      unfold U
      rw [hx,Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hg,Pi.smul_apply,smul_eq_mul]
      exact congrArg _ (hw i)
    have hu : U a = 0 := by
      refine hs _ ?_ (fun j => congrFun ha j)
      filter_upwards [he] with x hx
      intro h
      rw [hx]
      exact Finset.sum_eq_zero (fun i _ => by
        rw [indicator_of_notMem (fun e => h ((hB i).2.1 e)),mul_zero])
    funext i
    have hz : ∀ᵐ x ∂volume, U a x = 0 := by
      rw [hu]; exact Lp.coeFn_zero _ _ _
    obtain ⟨x,hx,he',hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hB i).2.2.ne'
      (ae_restrict_of_ae (he.and hz))
    rw [Finset.sum_eq_single i] at he'
    · rw [indicator_of_mem hx,mul_one] at he'
      exact he'.symm.trans hz'
    · intro j _ hne
      rw [indicator_of_notMem (hd i j hne.symm x hx),mul_zero]
    simp
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hle
  exact Nat.not_succ_le_self _ hle

#print axioms dense
#print axioms infinite

end NonLocalLib.Application.F10Density
