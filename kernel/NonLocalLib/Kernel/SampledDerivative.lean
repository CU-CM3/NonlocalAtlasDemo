module
public import NonLocalLib.Kernel.SliceJumps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sampling the essential derivative on a prescribed sequence of translates
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-- With respect to the full measure filter, almost every graph point is recurrent
in all its neighbourhoods. No regularity of the chosen representative is required. -/
theorem graph_recurrence (v : ℝ → ℝ) :
    ∀ᵐ t ∂volume, ClusterPt (t,v t) (map (fun x => (x,v x)) (ae volume)) := by
  let g := fun x => (x,v x)
  let Bad := {A : Set (ℝ × ℝ) | IsOpen A ∧ ∀ᵐ t ∂volume, g t ∉ A}
  obtain ⟨L,hc,hl⟩ := TopologicalSpace.isOpen_iUnion_countable (fun a : Bad => a.val)
    (fun a => a.prop.1)
  have ha : ∀ᵐ t ∂volume, ∀ a ∈ L, g t ∉ a.val := (ae_ball_iff hc).mpr fun a _ => a.prop.2
  filter_upwards [ha] with t ht
  rw [clusterPt_iff_frequently]
  intro A hA h
  obtain ⟨B,hb,ho,hg⟩ := _root_.mem_nhds_iff.mp hA
  have hn : ∀ᵐ x ∂volume, g x ∉ B :=
    (show ∀ᵐ x ∂volume, g x ∉ A from h).mono fun _ hx hy => hx (hb hy)
  have hm : g t ∈ ⋃ a ∈ L, a.val := by
    rw [hl]
    exact mem_iUnion.mpr ⟨⟨B,ho,hn⟩,hg⟩
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp hm
  exact ht _ hi he

/-- All the prescribed endpoints can be taken in the recurrent graph, off a single
null set of origins. Pointwise removal of a different exceptional set for each
origin would not justify evaluating the derivative at those endpoints. -/
theorem sampled_derivative (v : ℝ → ℝ) {δ : ℕ → ℝ}
    (hd : ∀ n, 0 < δ n) (hl : Tendsto δ atTop (𝓝 0)) :
    ∀ᵐ x ∂volume, ∀ b : ℝ, EssentialDerivAt v b x →
      Tendsto (fun n => (v (x+δ n)-v x)/δ n) atTop (𝓝 b) := by
  have hs : ∀ᵐ x ∂volume, ∀ n, ClusterPt (x+δ n,v (x+δ n))
      (map (fun x => (x,v x)) (ae volume)) :=
    ae_all_iff.mpr fun n => (measurePreserving_add_right volume (δ n)).quasiMeasurePreserving.ae
      (graph_recurrence v)
  filter_upwards [hs] with x hx
  intro b h
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨U,hu,V,hv,hg⟩ := mem_inf_iff.mp (Metric.tendsto_nhds.mp h (ε/2) (by positivity))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp hu
  have ht : Tendsto (fun n => x+δ n) atTop (𝓝 x) := by simpa using hl.const_add x
  filter_upwards [ht.eventually (ball_mem_nhds _ hr)] with n hn
  have heq : x+δ n ≠ x := ne_of_gt (lt_add_of_pos_right _ (hd n))
  let F (p : ℝ × ℝ) := dist ((p.2-v x)/(p.1-x)) b
  have hf : ContinuousAt F (x+δ n,v (x+δ n)) := by
    unfold F
    have hz : x+δ n-x ≠ 0 := sub_ne_zero.mpr heq
    fun_prop (disch := assumption)
  by_contra! hn'
  have ha : ε/2 < F (x+δ n,v (x+δ n)) := by
    simpa [F] using (half_lt_self he).trans_le hn'
  have hfst : ContinuousAt (@Prod.fst ℝ ℝ) (x+δ n,v (x+δ n)) := continuousAt_fst
  have ha' : ∀ᶠ p : ℝ × ℝ in 𝓝 (x+δ n,v (x+δ n)),
      p.1 ∈ ball x r ∧ p.1 ≠ x ∧ ε/2 < F p :=
    (hfst.eventually (isOpen_ball.mem_nhds (show x+δ n ∈ ball x r from hn))).and
      ((hfst.eventually_ne heq).and (continuousAt_const.eventually_lt hf ha))
  apply (hx n).frequently ha'
  change ∀ᵐ y ∂volume, ¬(y ∈ ball x r ∧ y ≠ x ∧ ε/2 < F (y,v y))
  filter_upwards [hv] with y hy
  rintro ⟨h₁,h₂,h₃⟩
  have h₄ : y ∈ {t | dist (slope v x t) b < ε/2} := by
    rw [hg]
    exact ⟨hs ⟨h₁,h₂⟩,hy⟩
  exact (not_lt.mpr h₃.le) (by simpa only [mem_ofPred_eq,slope_def_field,F] using h₄)

#print axioms graph_recurrence
#print axioms sampled_derivative

end NonLocalLib.Kernel.SliceLimit
