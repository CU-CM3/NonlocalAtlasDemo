module

public import NonLocalLib.Application.C10
public import NonLocalLib.Kernel.LocalFatou
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.LocalFatou
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C10

variable {n : ℕ}

def disk (n k : ℕ) := ball (0:Space n) (k:ℝ)

/-- A local compactness conclusion for every subsequence on a fixed ball. -/
def diskCompact (u : ℕ → Space n → ℝ) :=
  ∀ k : ℕ, ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : Space n → ℝ,
      L1On (volume.restrict (disk n k)) (fun j => u (φ (ψ j))) v

theorem commonIndices (u : ℕ → Space n → ℝ) (h : diskCompact u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ∃ v : Space n → ℝ,
      L1On (volume.restrict (disk n k)) (fun j => u (φ j)) v ∧
      ∀ᵐ x ∂volume.restrict (disk n k), Tendsto (fun j => u (φ j) x) atTop (𝓝 (v x)) := by
  let I := {φ : ℕ → ℕ // StrictMono φ}
  have step (k : ℕ) (φ : I) : ∃ ψ : I, ∃ v : Space n → ℝ,
      L1On (volume.restrict (disk n k)) (fun j => u (φ.val (ψ.val j))) v ∧
      ∀ᵐ x ∂volume.restrict (disk n k),
        Tendsto (fun j => u (φ.val (ψ.val j)) x) atTop (𝓝 (v x)) := by
    obtain ⟨ρ,hρ,v,hv⟩ := h k φ.val φ.property
    have ht : TendstoInMeasure (volume.restrict (disk n k))
        (fun j => u (φ.val (ρ j))) atTop v :=
      tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero hv
    obtain ⟨σ,hσ,hs⟩ := ht.exists_seq_tendsto_ae
    unfold L1On at hv
    exact ⟨⟨ρ ∘ σ,hρ.comp hσ⟩,v,hv.comp hσ.tendsto_atTop,hs⟩
  choose next v good using step
  let a : ℕ → I := Nat.rec ⟨id,strictMono_id⟩
    (fun k φ => ⟨φ.val ∘ (next k φ).val,φ.property.comp (next k φ).property⟩)
  have succ (k j : ℕ) : (a (k+1)).val j = (a k).val ((next k (a k)).val j) := rfl
  let φ := fun j => (a j).val j
  have hφ : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro j
    unfold φ
    rw [succ]
    exact (a j).property ((Nat.lt_succ_self j).trans_le ((next j (a j)).property.id_le _))
  have cofinal (m k : ℕ) (h : m ≤ k) (j : ℕ) :
      ∃ i ≥ j, (a k).val j = (a m).val i := by
    induction k, h using Nat.le_induction generalizing j with
    | base => exact ⟨j,le_rfl,rfl⟩
    | succ k hk ih =>
      rw [succ]
      obtain ⟨i,hi,he⟩ := ih ((next k (a k)).val j)
      exact ⟨i,((next k (a k)).property.id_le j).trans hi,he⟩
  refine ⟨φ,hφ,?_⟩
  intro k
  have lift (P : ℕ → Prop) (hp : ∀ᶠ i in atTop, P ((a (k+1)).val i)) :
      ∀ᶠ i in atTop, P (φ i) := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop (k+1)] with j hj hk
    obtain ⟨i,hi,he⟩ := cofinal _ _ hk j
    unfold φ
    rw [he]
    exact hN i (hj.trans hi)
  obtain ⟨hg,ha⟩ := good k (a k)
  refine ⟨v k (a k),?_,?_⟩
  · intro S hS
    exact lift (fun j => eLpNorm (u j - v k (a k)) 1 (volume.restrict (disk n k)) ∈ S)
      (hg hS)
  · filter_upwards [ha] with x hx
    intro S hS
    exact lift (fun j => u j x ∈ S) (hx hS)


theorem localLimit (u : ℕ → Space n → ℝ) (hu : ∀ j, Measurable (u j))
    (h : diskCompact u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Space n → ℝ, Measurable f ∧
      (∀ᵐ x, Tendsto (fun j => u (φ j) x) atTop (𝓝 (f x))) ∧
      ∀ k, L1On (volume.restrict (disk n k)) (u ∘ φ) f := by
  obtain ⟨φ,hφ,hc⟩ := commonIndices u h
  choose v hv ha using hc
  let g := fun x => limUnder atTop (fun j => u (φ j) x)
  have hg : ∀ᵐ x, Tendsto (fun j => u (φ j) x) atTop (𝓝 (g x)) := by
    have h₁ (k : ℕ) := (ae_restrict_iff' (show MeasurableSet (disk n k) from
      measurableSet_ball)).mp (ha k)
    filter_upwards [ae_all_iff.mpr h₁] with x hx
    obtain ⟨k,hk⟩ := exists_nat_gt (dist x 0)
    have ht := hx k (mem_ball.mpr hk)
    unfold g
    rw [ht.limUnder_eq]
    exact ht
  have hm : AEMeasurable g := aemeasurable_of_tendsto_metrizable_ae atTop
    (f:=fun j => u (φ j)) (fun j => (hu _).aemeasurable) hg
  have hl : ∀ᵐ x, Tendsto (fun j => u (φ j) x) atTop (𝓝 (hm.mk g x)) := by
    filter_upwards [hg,hm.ae_eq_mk] with x hx he
    exact he ▸ hx
  refine ⟨φ,hφ,hm.mk g,hm.measurable_mk,hl,?_⟩
  intro k
  have he : v k =ᵐ[volume.restrict (disk n k)] hm.mk g := by
    filter_upwards [ha k,ae_restrict_of_ae hl] with x hx hx'
    exact tendsto_nhds_unique hx hx'
  unfold L1On at *
  exact (hv k).congr' (Eventually.of_forall fun j =>
    eLpNorm_congr_ae ((EventuallyEq.rfl (f:=u (φ j))).sub he))

-- claim: C10-t3-16@1
/-- Theorem 3.16, p. 22, compactness after obtaining precompactness on
each fixed ball. Construct one strictly increasing diagonal subsequence
with local L¹ and a.e. convergence on all balls, identify a single
measurable limit and recover its global L¹ bound by Fatou. The local
compactness input from fractional variation is separate. -/
theorem localCompactness (u : ℕ → Space n → ℝ) (hu : ∀ j, Measurable (u j))
    (h : diskCompact u) {C : ℝ≥0∞} (hC : C < ∞)
    (hb : ∀ j, ∫⁻ x, ‖u j x‖ₑ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : Space n → ℝ, Integrable f ∧
      (∫⁻ x, ‖f x‖ₑ) ≤ C ∧ ∀ k, L1On (volume.restrict (disk n k)) (u ∘ φ) f := by
  obtain ⟨φ,hφ,f,hf,ha,hl⟩ := localLimit u hu h
  have hlim : ∫⁻ x, ‖f x‖ₑ ≤ C := by
    have he : (fun x => ‖f x‖ₑ) =ᵐ[volume] fun x =>
        liminf (fun j => ‖u (φ j) x‖ₑ) atTop :=
      ha.mono fun _ hx => hx.eNorm.liminf_eq.symm
    rw [lintegral_congr_ae he]
    apply (lintegral_liminf_le (f:=fun j x => ‖u (φ j) x‖ₑ)
      (fun j => (hu _).eNorm)).trans
    apply le_trans (b:=liminf (fun _ : ℕ => C) atTop)
    · exact liminf_le_liminf (Eventually.of_forall fun j => hb (φ j))
    · exact tendsto_const_nhds.liminf_eq.le
  exact ⟨φ,hφ,f,⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
    (hlim.trans_lt hC)⟩,hlim,hl⟩

#print axioms localCompactness

-- claim: C10-t5-8@1
/-- Theorem 5.8, final compactness step, p. 43. For dilated sets with
precompact indicators on each fixed ball, extract one scale subsequence
and show the limit is itself a measurable indicator by a.e. convergence
in the closed two-point set. The perimeter control giving compactness of
the truncated dilates remains an independent geometric estimate. -/
theorem tangentIndicator {E : Set (Space n)} (hE : MeasurableSet E) (a : Space n)
    (r : ℕ → ℝ) (hr : StrictAnti r) (hr' : Tendsto r atTop (𝓝[>] 0))
    (hc : diskCompact (fun j x => E.indicator (fun _ => (1:ℝ)) (a + r j • x))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (r ∘ φ) ∧
      Tendsto (r ∘ φ) atTop (𝓝[>] 0) ∧ ∃ F : Set (Space n), MeasurableSet F ∧
      ∀ k, L1On (volume.restrict (disk n k))
        (fun j x => E.indicator (fun _ => (1:ℝ)) (a + r (φ j) • x))
        (F.indicator (fun _ => (1:ℝ))) := by
  let u := fun j x => E.indicator (fun _ => (1:ℝ)) (a + r j • x)
  have hu (j) : Measurable (u j) :=
    (measurable_const.indicator hE).comp (by fun_prop)
  obtain ⟨φ,hφ,f,hf,ha,hl⟩ := localLimit u hu hc
  let F := {x | f x = 1}
  have hF : MeasurableSet F := measurableSet_eq_fun hf measurable_const
  have he : f =ᵐ[volume] F.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [ha] with x hx
    have h0 : f x ∈ ({0,1} : Set ℝ) := by
      apply (show Set.Finite ({0,1} : Set ℝ) by simp).isClosed.mem_of_tendsto hx
      filter_upwards with j
      unfold u
      by_cases h : a + r (φ j) • x ∈ E <;> simp [h]
    rcases h0 with h0|h1
    · simp [F,h0]
    · have : f x = 1 := h1
      simp [F,this]
  refine ⟨φ,hφ,hr.comp_strictMono hφ,hr'.comp hφ.tendsto_atTop,F,hF,?_⟩
  intro k
  unfold L1On at *
  exact (hl k).congr' (Eventually.of_forall fun j =>
    eLpNorm_congr_ae ((EventuallyEq.rfl (f:=u (φ j))).sub (ae_restrict_of_ae he)))

#print axioms tangentIndicator


end NonLocalLib.Application.C10
