module

public import NonLocalLib.Application.N11SpectralIntervals
public import Mathlib.Analysis.Convex.Measure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 · Global slope of a continuous nodal hat

A convex cell with an inball controls the slope of its affine functions.
On an entire segment a strict tilt prevents a maximum before the right
endpoint. Only the incident cells can be active near a positive value.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Filter Topology Metric Set

variable {d : ℕ} {u : Space d → ℝ} {h : ℝ} {T : Set (Space d)} {c : Space d}

def AffineOnCell (u : Space d → ℝ) (T : Set (Space d)) :=
  ∀ x ∈ T, ∀ y ∈ T, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    u ((1-r) • x + r • y) = (1-r)*u x + r*u y

theorem affine_slope (hh : 0 < h) (hb : closedBall c h ⊆ T) (ha : AffineOnCell u T)
    (hu : ∀ x, u x ∈ Icc (0:ℝ) 1) {x y : Space d} (hx : x ∈ T) (hy : y ∈ T) :
    u x - u y ≤ dist x y / h := by
  by_cases he : y = x
  · simp [he]
  let D := ‖y-x‖
  have hd : 0 < D := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  let q := h/D
  have hq : 0 < q := by unfold q; positivity
  let w := c + q • (y-x)
  have hw : w ∈ T := by
    apply hb
    rw [mem_closedBall,show w = c + q • (y-x) from rfl,dist_self_add_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos hq]
    exact le_of_eq (div_mul_cancel₀ _ hd.ne')
  let r := 1/(1+q)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have eq : (1-r) • x + r • w = (1-r) • y + r • c := by
    have he' : r*q = 1-r := by unfold r; field_simp; ring
    unfold w
    rw [smul_add r c,smul_smul,he',smul_sub]
    abel
  have h₁ := ha x hx w hw r hr.le hr'
  have h₂ := ha y hy c (hb (mem_closedBall_self hh.le)) r hr.le hr'
  rw [eq,h₂] at h₁
  have h₃ : q*(u x-u y) = u c-u w := by
    unfold r at h₁
    field_simp at h₁
    linarith only [h₁]
  have h₄ : q*(u x-u y) ≤ 1 := by linarith only [h₃,(hu c).2,(hu w).1]
  rw [dist_comm,dist_eq_norm]
  change u x - u y ≤ D/h
  unfold q at h₄
  field_simp at h₄ ⊢
  linarith

theorem along_segment {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {L : ℝ} (hl : 0 ≤ L)
    (slope : ∀ t ∈ Ico (0:ℝ) 1, 0 < f t → ∀ᶠ s in 𝓝[>] t,
      f t - f s ≤ L * (s-t)) :
    f 0 - f 1 ≤ L := by
  by_contra! h
  obtain ⟨K,hk,hk'⟩ := exists_between h
  let g := fun t => f t + K*t
  have hg : Continuous g := hf.add (continuous_const.mul continuous_id)
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hg.continuousOn)
  have hmax : g 0 ≤ g t := hm (left_mem_Icc.mpr zero_le_one)
  have hm1 : g 1 < g 0 := by unfold g; linarith
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun he => by rw [he] at hmax; exact hm1.not_ge hmax)
  have ht' : 0 < f t := by
    unfold g at hmax
    linarith [hn 1,mul_lt_mul_of_pos_left ht1 (hl.trans_lt hk)]
  obtain ⟨s,hs,hv⟩ := ((show ∀ᶠ s in 𝓝[>] t, s ∈ Ioo t 1 from Ioo_mem_nhdsGT ht1).and
    (slope t ⟨ht.1,ht1⟩ ht')).exists
  have hw : g s ≤ g t := hm (show s ∈ Icc (0:ℝ) 1 from ⟨ht.1.trans hs.1.le,hs.2.le⟩)
  unfold g at hw
  linarith [mul_lt_mul_of_pos_right hk (sub_pos.mpr hs.1)]

variable {ι : Type*} [Finite ι]

theorem global_slope (hh : 0 < h) (hm : Continuous u)
    (hu : ∀ x, u x ∈ Icc (0:ℝ) 1) (cells : ι → Set (Space d))
    (closed : ∀ i, IsClosed (cells i)) (cover : ∀ x, 0 < u x → ∃ i, x ∈ cells i)
    (near : ∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, u x - u y ≤ dist x y/h) :
    Slope u h 1 := by
  have le (x z : Space d) : u x - u (x+z) ≤ ‖z‖/h := by
    let p := fun t : ℝ => x+t • z
    have hp : Continuous p := by unfold p; fun_prop
    have hf := hm.comp hp
    have hl (t : ℝ) (_ : t ∈ Ico (0:ℝ) 1) (ht : 0 < u (p t)) :
        ∀ᶠ s in 𝓝[>] t, u (p t) - u (p s) ≤ ‖z‖ / h * (s-t) := by
      have ev : ∀ᶠ s in 𝓝 t, ∀ i, p s ∈ cells i → p t ∈ cells i := by
        refine eventually_all.mpr fun i => ?_
        by_cases hx : p t ∈ cells i
        · exact Eventually.of_forall fun _ _ => hx
        filter_upwards [hp.continuousAt.preimage_mem_nhds
          ((closed i).isOpen_compl.mem_nhds hx)] with s hs
        exact fun h => False.elim (hs h)
      have pos := (isOpen_lt continuous_const hf).mem_nhds ht
      filter_upwards [self_mem_nhdsWithin,ev.filter_mono nhdsWithin_le_nhds,
        mem_nhdsWithin_of_mem_nhds pos] with s hs he hs'
      obtain ⟨i,hi⟩ := cover (p s) hs'
      refine (near i _ (he i hi) _ hi).trans_eq ?_
      have hst : t < s := hs
      unfold p
      rw [dist_comm,dist_eq_norm,add_sub_add_left_eq_sub,← sub_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hst)]
      ring
    simpa [p,Function.comp_def] using along_segment hf (fun t => (hu _).1)
      (show 0 ≤ ‖z‖/h by positivity) hl
  intro x z
  rw [one_mul,abs_le]
  exact ⟨by linarith [le x z],by simpa using le (x+z) (-z)⟩

#print axioms affine_slope
#print axioms global_slope
end NonLocalLib.Application.N11.Critical
