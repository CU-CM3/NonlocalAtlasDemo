module

public import NonLocalLib.Application.F5StationaryCompose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, realizing a compact variation as coordinate shears
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

variable {K : Set (Space n)}

theorem rank_div (b : OrthonormalBasis (Fin n) ℝ X) (hf : DifferentiableAt ℝ f x) (e : X) :
    div b (fun z => f z • e) x = fderiv ℝ f x e := by
  rw [show (fun z => f z • e) = f • (fun _ => e) from rfl,
    div_smul b hf (differentiableAt_const _)]
  simp [div]

theorem small_shear (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (e : X) :
    ∀ᶠ t in 𝓝 (0:ℝ), Function.Injective (shear f (t • e)) ∧
      ∀ x, 0 ≤ 1+fderiv ℝ f x (t • e) := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hf (by norm_num)
  obtain ⟨M,hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv (by norm_num))
  have h₁ : Continuous (fun t : ℝ => (L:ℝ)*‖t • e‖) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => M*‖t • e‖) := by fun_prop
  filter_upwards [(h₁.tendsto 0).eventually (gt_mem_nhds (show (L:ℝ)*‖(0:ℝ) • e‖ < 1 by simp)),
    (h₂.tendsto 0).eventually (gt_mem_nhds (show M*‖(0:ℝ) • e‖ < 1 by simp))] with t ht ht'
  constructor
  · intro x y he
    have hd : x-y = (f y-f x) • (t • e) := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by simpa [shear,add_comm] using he)
    by_contra hne
    have hh := hL.dist_le_mul y x
    rw [Real.dist_eq,dist_comm y x,dist_eq_norm] at hh
    have hi : ‖x-y‖ ≤ ((L:ℝ)*‖t • e‖)*‖x-y‖ := by
      calc
        ‖x-y‖ = |f y-f x| *‖t • e‖ := by rw [hd,norm_smul,Real.norm_eq_abs]
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (t • e))]
    exact (not_lt.mpr hi) (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) ht)
  intro x
  have hh := ((fderiv ℝ f x).le_opNorm (t • e)).trans
    (mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  rw [Real.norm_eq_abs] at hh
  linarith [(abs_le.mp hh).1]

def rank_motion (b : OrthonormalBasis (Fin n) ℝ X) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hf : ContDiff ℝ 2 f) (hsub : tsupport f ⊆ K) (e : X) :
    Realization b Ω K (fun z => f z • e) where
  map t := shear f (t • e)
  A _ x v := fderiv ℝ f x e • v - fderiv ℝ f x v • e
  cts := by
    have hc := hf.continuous
    unfold shear
    fun_prop
  rem := by
    have h := hf.continuous_fderiv (by norm_num)
    exact (((h.comp continuous_snd.fst).clm_apply continuous_const).smul continuous_snd.snd).sub
      (((h.comp continuous_snd.fst).clm_apply continuous_snd.snd).smul continuous_const)
  base _ := by simp [shear]
  fixed _ _ hx := shear_fixed (fun hh => hx (hsub hh)) _
  away _ x v hx := by
    have h : x ∉ tsupport f := fun hh => hx (hsub hh)
    have he := (notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq (𝕜 := ℝ)
    simp [he]
  scale t x v r := by rw [map_smul]; module
  first x v := by
    have h := hf.differentiable (by norm_num) x
    rw [rank_div b h,(h.hasFDerivAt.smul_const e).fderiv]
    rfl
  law := by
    have hc : HasCompactSupport f := hk.of_isClosed_subset (isClosed_tsupport _) hsub
    filter_upwards [small_shear hf hc e] with t ht
    have he : drift (fun _ x v => fderiv ℝ f x e • v - fderiv ℝ f x v • e) t =
        cofactor f (t • e) := by
      funext x v
      rw [drift,cofactor,map_smul]
      module
    rw [he]
    exact shear_transfer _ hk hs hf hsub ht.1 ht.2

#print axioms rank_motion

theorem realize (b : OrthonormalBasis (Fin n) ℝ X) (hk : IsCompact K) (hs : K ⊆ Ω)
    (hu : ContDiff ℝ 2 U) (hsub : tsupport U ⊆ K) : Nonempty (Realization b Ω K U) := by
  let g (i : Fin n) (x : X) := ⟪b i,U x⟫
  let W (i : Fin n) (x : X) := g i x • b i
  have hg (i : Fin n) : ContDiff ℝ 2 (g i) := contDiff_const.inner ℝ hu
  have ht (i : Fin n) : tsupport (g i) ⊆ K := by
    refine Subset.trans (closure_mono ?_) hsub
    intro x hx
    by_contra hh
    have he : U x = 0 := not_ne_iff.mp hh
    exact hx (by simp [g,he])
  have hW (i : Fin n) : ContDiff ℝ 1 (W i) :=
    ((hg i).of_le (by norm_num : (1:ℕ∞ω) ≤ 2)).smul contDiff_const
  have hall (s : Finset (Fin n)) :
      ContDiff ℝ 1 (∑ i ∈ s, W i) ∧ Nonempty (Realization b Ω K (∑ i ∈ s, W i)) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact ⟨contDiff_const,⟨trivial_motion _ _ _⟩⟩
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      obtain ⟨hd,⟨G⟩⟩ := ih
      exact ⟨(hW i).add hd,⟨(rank_motion b hk hs (hg i) (ht i) (b i)).append G (hW i) hd⟩⟩
  have he : ∑ i, W i = U := by
    funext x
    simpa only [Finset.sum_apply,W,g,b.repr_apply_apply] using b.sum_repr (U x)
  rw [← he]
  exact (hall _).2

#print axioms realize

end NonLocalLib.Application.F5.ClassicalArea
