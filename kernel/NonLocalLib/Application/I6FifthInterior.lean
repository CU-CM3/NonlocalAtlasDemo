module

public import NonLocalLib.Application.I6FifthOrdinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Embedding the horizontal form domain into ordinary H¹ with zero trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}
variable {τ : Measure (Plane d)}
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
namespace Ordinary
variable (O : Ordinary T τ G)

omit [CompleteSpace G] in
theorem compact_zero (f : Field d) (hf : tsupport f.u ⊆ interior (body T)) :
    O.trace (O.smooth (First.lift f)) = 0 := by
  apply Lp.ext
  filter_upwards [O.boundary,O.trace_smooth (First.lift f),Lp.coeFn_zero ℝ 2 τ] with x hx ht hz
  rw [ht,hz]
  exact image_eq_zero_of_notMem_tsupport fun h => hx.2 (hf h)

theorem from_zero {z : PairSpace T} (hz : z ∈ zeroSpace T) :
    ∃ v : G, O.val v = z.1 ∧ O.grad v = z.2 ∧ O.trace v = 0 := by
  obtain ⟨a,ha,ht⟩ := mem_closure_iff_seq_limit.mp hz
  choose f hf he using ha
  let u (n : ℕ) := O.smooth (First.lift (f n))
  have hv (n : ℕ) : O.val (u n) = (a n).1 := by
    rw [← he n]
    exact O.value_smooth _
  have hg (n : ℕ) : O.grad (u n) = (a n).2 := by
    rw [← he n]
    exact O.grad_smooth _
  have hz' (n : ℕ) : O.trace (u n) = 0 := O.compact_zero (f n) (hf n)
  have hb (n : ℕ) : ‖u n‖^2 ≤ ‖(a n).1‖^2 + ‖(a n).2‖^2 := by
    rw [O.norm_sq,hv,hg]
  have hr := (ht.fst_nhds.norm.pow 2).add (ht.snd_nhds.norm.pow 2)
  have h₀ : Tendsto (fun n => O.val (u n)) atTop (𝓝 z.1) := by simp_rw [hv]; exact ht.fst_nhds
  have h₁ : Tendsto (fun n => O.grad (u n)) atTop (𝓝 z.2) := by simp_rw [hg]; exact ht.snd_nhds
  have h₂ : Tendsto (fun n => O.trace (u n)) atTop (𝓝 0) := by
    simp_rw [hz']
    exact tendsto_const_nhds
  obtain ⟨v,hv',hg',_⟩ := pair_limit O.val O.grad O.injective hb hr h₀ h₁
  obtain ⟨w,hw,hw',_⟩ := pair_limit O.val O.trace O.injective hb hr h₀ h₂
  exact ⟨v,hv',hg',by rw [O.injective (hv'.trans hw.symm),hw']⟩

variable (D : Form T B A)

theorem lift_form (u : F) :
    ∃ v : G, O.val v = B.inc u ∧ O.grad v = D.grad u ∧ O.trace v = 0 := by
  apply O.from_zero (z := D.pair u)
  rw [← D.domain]
  exact ⟨u,rfl⟩

def form : F →ₗ[ℝ] G where
  toFun u := (O.lift_form D u).choose
  map_add' u v := by
    apply O.injective
    rw [(O.lift_form D (u+v)).choose_spec.1,map_add,map_add,
      (O.lift_form D u).choose_spec.1,(O.lift_form D v).choose_spec.1]
  map_smul' a u := by
    apply O.injective
    rw [(O.lift_form D (a • u)).choose_spec.1,map_smul,map_smul,
      (O.lift_form D u).choose_spec.1,RingHom.id_apply]

theorem image (u : F) : O.val (O.form D u) = B.inc u := (O.lift_form D u).choose_spec.1

theorem grad_form (u : F) : O.grad (O.form D u) = D.grad u := (O.lift_form D u).choose_spec.2.1

theorem zero (u : F) : O.trace (O.form D u) = 0 := (O.lift_form D u).choose_spec.2.2

theorem incl (ha : 1 ≤ A) (u : F) : ‖O.form D u‖^2 ≤ (‖B.inc‖^2+A) * ‖u‖^2 := by
  rw [O.norm_sq,O.image,O.grad_form,add_mul,← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (B.inc.le_opNorm _) 2)
    (D.gradient_cost ha _)

#print axioms incl
#print axioms zero

end Ordinary

end NonLocalLib.Application.I6.Graded.Fifth
