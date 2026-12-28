module

public import NonLocalLib.Application.P5Criterion
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# P5 · Dimension of the constrained displacement space

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4. On any nonempty open patch in the interior, interpolate
arbitrarily many values by smooth compactly supported vector fields.
A relation in L² is a pointwise relation on that patch by continuity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

open scoped ContDiff
variable {U : Set (V d)} {W : Submodule ℝ (H Ω)}

def smoothCore (Ω U : Set (V d)) : Set (H Ω) :=
  {u | ∃ f : V d → V d, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
    (u : V d → V d) =ᵐ[fieldMeasure Ω] f}

theorem core_stays {v : H Ω} (hv : v ∈ closure (smoothCore Ω U)) : Confined U v := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hv
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh : ∀ᵐ x ∂fieldMeasure Ω, ∀ n, x ∉ U → u n x = 0 := by
    apply ae_all_iff.mpr
    intro n
    obtain ⟨f,_,_,hs,he⟩ := hu n
    filter_upwards [he] with x hx ho
    rw [hx]
    exact not_ne_iff.mp (fun h => ho (hs (subset_tsupport f h)))
  filter_upwards [hφ,hh] with x hx he ho
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (he (φ n) ho).symm)

theorem smooth_values {n : ℕ} (x : Fin n → V d) (hx : Function.Injective x)
    (hu : ∀ i, x i ∈ interior U) (c : V d) (i : Fin n) :
    ∃ f : V d → V d, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      f (x i) = c ∧ ∀ j, j ≠ i → f (x j) = 0 := by
  let S := x '' ({i}ᶜ : Set (Fin n))
  have hS : S.Finite := (Set.toFinite _).image x
  have hn : x i ∈ Sᶜ := by
    rintro ⟨j,hj,he⟩
    exact hj (hx he)
  have hh : interior U ∩ Sᶜ ∈ 𝓝 (x i) :=
    inter_mem (isOpen_interior.mem_nhds (hu i)) (hS.isClosed.isOpen_compl.mem_nhds hn)
  obtain ⟨g,hs,hk,hg,_,he⟩ := exists_contDiff_tsupport_subset (n:=⊤) hh
  refine ⟨fun y => g y • c,hg.smul contDiff_const,
    hk.smul_right (f':=fun _ => c),(tsupport_smul_subset_left g (fun _ => c)).trans
      (hs.trans (inter_subset_left.trans interior_subset)),?_,?_⟩
  · simp [he]
  intro j hj
  have hg0 : g (x j) = 0 := by
    by_contra h
    exact (hs (subset_tsupport _ h)).2 ⟨j,hj,rfl⟩
  simp [hg0]

theorem core_free (hΩ : IsOpen Ω) {n : ℕ} {c : V d} (hc : c ≠ 0)
    {x : Fin n → V d} (hx : ∀ i, x i ∈ Ω)
    {v : Fin n → W} {f : Fin n → V d → V d}
    (hf : ∀ i, Continuous (f i)) (he : ∀ i, ((v i).val : V d → V d) =ᵐ[fieldMeasure Ω] f i)
    (h₁ : ∀ i, f i (x i) = c) (h₂ : ∀ i j, j ≠ i → f i (x j) = 0) :
    LinearIndependent ℝ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hz : (∑ j, g j • (v j).val) = 0 := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero] using
      congrArg Subtype.val hg
  have hr : (fun y => ∑ j, g j • f j y) =ᵐ[fieldMeasure Ω] (fun _ => (0:V d)) := by
    have hsum := Lp.coeFn_finsetSum Finset.univ (fun j => g j • (v j).val)
    rw [hz] at hsum
    have hs := ae_all_iff.mpr fun j => Lp.coeFn_smul (g j) (v j).val
    filter_upwards [hsum,hs,ae_all_iff.mpr he,Lp.coeFn_zero (V d) 2 (fieldMeasure Ω)]
      with y hy hsy hey h0
    simp only [Finset.sum_apply,hsy,Pi.smul_apply,hey,h0,Pi.zero_apply] at hy
    exact hy.symm
  have hm : Continuous (fun y => ∑ j, g j • f j y) :=
    continuous_finsetSum _ fun j _ => (hf j).const_smul (g j)
  have hi := Measure.eqOn_open_of_ae_eq hr hΩ hm.continuousOn continuous_const.continuousOn (hx i)
  change (∑ j, g j • f j (x i)) = 0 at hi
  rw [Finset.sum_eq_single i,h₁] at hi
  · exact (smul_eq_zero.mp hi).resolve_right hc
  · intro j _ hj
    rw [h₂ j i (Ne.symm hj),smul_zero]
  simp

theorem core_infinite [NeZero d] (hΩ : IsOpen Ω) (hi : U ⊆ Ω)
    (hu : (interior U).Nonempty) (hW : smoothCore Ω U ⊆ (W : Set (H Ω))) :
    ¬FiniteDimensional ℝ W := by
  intro hfin
  obtain ⟨z,hz⟩ := hu
  obtain ⟨c,hc⟩ := exists_ne (0 : V d)
  let n := Module.finrank ℝ W + 1
  let e := (infinite_of_mem_nhds z (isOpen_interior.mem_nhds hz)).natEmbedding _
  let x : Fin n → V d := fun i => e i.val
  have hinj : Function.Injective x := fun _ _ h => Fin.val_injective (e.injective (Subtype.ext h))
  have hu' (i) : x i ∈ interior U := (e i.val).property
  choose f hf hk hs he he' using smooth_values x hinj hu' c
  have hmem (i) : MemLp (f i) 2 (fieldMeasure Ω) :=
    (hf i).continuous.memLp_of_hasCompactSupport (hk i)
  let v : Fin n → W := fun i => ⟨(hmem i).toLp _,hW ⟨f i,hf i,hk i,hs i,(hmem i).coeFn_toLp⟩⟩
  have hli := core_free (v:=v) hΩ hc (fun i => hi (interior_subset (hu' i)))
    (fun i => (hf i).continuous) (fun i => (hmem i).coeFn_toLp) he he'
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact Nat.not_succ_le_self _ h

#print axioms core_infinite

end NonLocalLib.Application.P5
