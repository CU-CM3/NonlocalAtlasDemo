module

public import NonLocalLib.Application.G8MaxPrinciple
public import NonLocalLib.Application.G8Labels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A representative at the labels from regularized minimizers

Calder and Slepčev, arXiv:1810.04351v2, Theorem 2.10, PDF pp. 12–13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Set E} {γ ρ : E → ℝ}
  {ι : Type*} {p : ι → E} {g : ι → ℝ} {r : ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m

variable {a b s : ℝ} {ε : ℕ → ℝ}
variable [Nontrivial E] [μ.IsAddHaarMeasure]

open NonLocalLib.Application.G8.Barrier
variable [Fintype ι] {R M β : ℝ}

omit [Nontrivial E] [BorelSpace E] [μ.IsAddHaarMeasure] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E] in
/-- Choose cluster values on the exceptional set of an almost everywhere
convergent subsequence. One representative works for all exponents. -/
theorem cluster_rep {X : ℕ → 𝓥} {x : 𝓥} {U : ℕ → E → ℝ}
    (ht : Tendsto X atTop (𝓝 x))
    (hu : ∀ᶠ n in atTop, ⇑(X n) =ᵐ[m] U n ∧ ∀ z ∈ Ω, |U n z| ≤ M) :
    ∃ u : E → ℝ, ⇑x =ᵐ[m] u ∧
      ∀ z ∈ Ω, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => U (σ n) z) atTop (𝓝 (u z)) := by
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have he : ∀ᵐ z ∂m, Tendsto (fun n => U (φ n) z) atTop (𝓝 (x z)) := by
    have hh : ∀ n, ∀ᵐ z ∂m, ⇑(X n) =ᵐ[m] U n → X n z = U n z := by
      intro n
      by_cases h : ⇑(X n) =ᵐ[m] U n
      · exact h.mono fun _ hz _ => hz
      exact Eventually.of_forall fun _ hc => False.elim (h hc)
    filter_upwards [ha,ae_all_iff.mpr hh] with z hz h
    exact hz.congr' ((hφ.tendsto_atTop.eventually hu).mono fun n hn => h (φ n) hn.1)
  have H (z : E) : ∃ v : ℝ,
      (Tendsto (fun n => U (φ n) z) atTop (𝓝 (x z)) → x z = v) ∧
      (z ∈ Ω → ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => U (σ n) z) atTop (𝓝 v)) := by
    by_cases h : Tendsto (fun n => U (φ n) z) atTop (𝓝 (x z))
    · exact ⟨x z,fun _ => rfl,fun _ => ⟨φ,hφ,h⟩⟩
    by_cases hz : z ∈ Ω
    · have he' : ∀ᶠ n in atTop, U n z ∈ Icc (-M) M :=
        hu.mono fun n hn => abs_le.mp (hn.2 z hz)
      obtain ⟨v,_,hv⟩ := isCompact_Icc.tendsto_subseq' he'.frequently
      exact ⟨v,fun h' => False.elim (h h'),fun _ => hv⟩
    exact ⟨x z,fun _ => rfl,fun h' => False.elim (hz h')⟩
  choose u h₁ h₂ using H
  exact ⟨u,he.mono (fun z hz => h₁ z hz),h₂⟩

/-- A representative of a constrained minimizer, continuous on the
annuli and classical in their interiors, with the bound of (44).
No normal derivatives, regularity on the outer boundary of Ω,
limiting equation or estimates of type (40) enter here. -/
def AnnularSolution (D : Densities μ Ω γ ρ) (p : ι → E) (g : ι → ℝ)
    (a b R M r : ℝ) (x : D.scale.graph) (U : E → ℝ) : Prop :=
  (⇑x.val.1 =ᵐ[m] U ∧ ∀ z ∈ Ω, |U z| ≤ M) ∧
    ∀ i, U (p i) = g i ∧ Punctured (weight ρ (p i) b a) U (p i) (g i) r R

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] in
theorem cluster_estimate {D : Densities μ Ω γ ρ} {X : ℕ → D.scale.graph}
    {U : ℕ → E → ℝ} {u : E → ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ∀ i, ContDiffAt ℝ 1 ρ (p i)) (hp : ∀ i, 0 < ρ (p i))
    (hR : 0 < R) (hΩ : ∀ i, closedBall (p i) R ⊆ Ω)
    (hM : 0 ≤ M) (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, AnnularSolution D p g a b R M (ε n) (X n) (U n))
    (hsub : ∀ z ∈ Ω, ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => U (σ n) z) atTop (𝓝 (u z))) :
    (∀ i, u (p i) = g i) ∧ (∃ C > 0, ∀ i, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β) ∧
      ∀ i, ContinuousWithinAt u Ω (p i) := by
  have hbd (z : E) (hz : z ∈ Ω) : |u z| ≤ M := by
    obtain ⟨σ,hσ,H⟩ := hsub z hz
    exact le_of_tendsto H.abs ((hσ.tendsto_atTop.eventually hu).mono fun _ h => h.1.2 z hz)
  have hi (i : ι) := hΩ i (mem_closedBall_self hR.le)
  have hg (i : ι) : u (p i) = g i := by
    obtain ⟨σ,hσ,H⟩ := hsub (p i) (hi i)
    exact tendsto_nhds_unique H (tendsto_const_nhds.congr'
      ((hσ.tendsto_atTop.eventually hu).mono fun _ h => (h.2 i).1.symm))
  have hloc (i : ι) : ∃ C > 0, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β := by
    obtain ⟨K,hK,H⟩ := uniform_estimate hb ha hβ hlt (hc i) (hp i) hR (add_nonneg hM hM)
    let C := max K ((M+M) / R ^ β)
    have hC := hK.trans_le (show K ≤ C from le_max_left _ _)
    refine ⟨C,hC,fun z hz => ?_⟩
    by_cases h : z = p i
    · rw [h,sub_self,abs_zero]
      positivity
    have hr := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rcases le_or_gt ‖z-p i‖ R with hn|hf
    · obtain ⟨σ,hσ,hv⟩ := hsub z hz
      rw [hg i]
      refine le_of_tendsto ((hv.sub_const (g i)).abs) ?_
      filter_upwards [hσ.tendsto_atTop.eventually (he.and (hu.and
        (ht.eventually (gt_mem_nhds hr))))] with n h'
      obtain ⟨he',hu',ht'⟩ := h'
      refine (H _ _ _ he' (hu'.2 i).2 ?_ z ⟨ht'.le,hn⟩).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
      intro v hv
      have hvΩ := hΩ i (show v ∈ closedBall (p i) R by rw [mem_closedBall,dist_eq_norm]; exact hv.2)
      exact (abs_sub _ _).trans (add_le_add (hu'.1.2 v hvΩ)
        ((congrArg abs (hg i)).ge.trans (hbd _ (hi i))))
    refine ((abs_sub _ _).trans (add_le_add (hbd _ hz) (hbd _ (hi i)))).trans ?_
    exact ((div_le_iff₀ (Real.rpow_pos_of_pos hR β)).mp
      (show (M+M) / R ^ β ≤ C from le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hf.le hβ.le) hC.le)
  choose C hC H using hloc
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨hg,⟨1 + ∑ i, C i,by positivity,fun i z hz => ?_⟩,
    fun i => continuous_at_label hβ (H i)⟩
  have hi : C i ≤ ∑ j, C j := Finset.single_le_sum
    (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
  exact (H i z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Classical representatives are required only in annuli about the
labels. The bound on the values will follow from minimization. -/
def RegularOnHoles (D : Densities μ Ω γ ρ) (p : ι → E) (g : ι → ℝ)
    (a b R r : ℝ) (x : D.scale.graph) : Prop :=
  ∃ U : E → ℝ, ⇑x.val.1 =ᵐ[m] U ∧
    ∀ i, U (p i) = g i ∧ Punctured (weight ρ (p i) b a) U (p i) (g i) r R

omit [Nontrivial E] [μ.IsAddHaarMeasure] [BorelSpace E] [MeasurableSpace E] in
theorem clip_equation {z : E} {V W U : E → ℝ} {t : ℝ}
    (hu : Punctured W U z t r R) (hv : ContinuousOn V (annulus z r R))
    (he : ∀ x, r < ‖x-z‖ → ‖x-z‖ < R → V x = U x)
    (ht : ∀ x, ‖x-z‖ = r → V x = t) :
    Punctured W V z t r R := by
  refine ⟨hv,ht,fun x h₁ h₂ => ?_⟩
  obtain ⟨hd,hd',hdiv⟩ := hu.2.2 x h₁ h₂
  have hn : ContinuousAt (fun y : E => ‖y-z‖) x :=
    (continuousAt_id.sub continuousAt_const).norm
  have heq : V =ᶠ[𝓝 x] U := by
    filter_upwards [hn.eventually (lt_mem_nhds h₁),hn.eventually (gt_mem_nhds h₂)]
      with y ha hb using he y ha hb
  have hflow : current W V =ᶠ[𝓝 x] current W U := by
    filter_upwards [heq.fderiv (𝕜 := ℝ)] with y hy
    rw [current,current,gradient,gradient,hy]
  refine ⟨heq.differentiableAt_iff.mpr hd, hflow.differentiableAt_iff.mpr hd', ?_⟩
  rw [Barrier.div,hflow.fderiv_eq]
  exact hdiv

variable [Nonempty ι]

theorem bounded_solution (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω) (D : Densities μ Ω γ ρ)
    (h : LabelData μ Ω γ p a b s) (hg : ∀ i, |g i| ≤ M) (hM : 0 ≤ M)
    (hΩ : ∀ i, closedBall (p i) R ⊆ Ω)
    (hr : 0 < r) (x : D.scale.graph) (hm : HoleMinimum D.scale p g r x)
    (hreg : RegularOnHoles D p g a b R r x) :
    ∃ U, AnnularSolution D p g a b R M r x U := by
  obtain ⟨U,hu,hs⟩ := hreg
  let cap := fun t : ℝ => min M (max (-M) t)
  have hcap : Continuous cap := continuous_const.min (continuous_const.max continuous_id)
  have hsame {t} (hh : |t| ≤ M) : cap t = t := by
    unfold cap
    rw [max_eq_right (abs_le.mp hh).1,min_eq_right (abs_le.mp hh).2]
  have hbd (t) : |cap t| ≤ M := abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),
    min_le_left _ _⟩
  let V := fun z => cap (U z)
  have hl := label_bounds ho hb hc hd D h (show -M ≤ M by linarith)
    (fun i => abs_le.mp (hg i)) hr x hm
  have he : V =ᵐ[m] U := by
    filter_upwards [hl,hu] with z hz he
    exact hsame (abs_le.mpr (he ▸ hz))
  refine ⟨V,⟨hu.trans he.symm,fun _ _ => hbd _⟩,fun i => ⟨?_,?_⟩⟩
  · change cap _ = _
    rw [(hs i).1,hsame (hg i)]
  have hh := (hs i).2
  have hv := hcap.comp_continuousOn hh.1
  refine clip_equation hh hv ?_ ?_
  · let A := {z | r < ‖z-p i‖ ∧ ‖z-p i‖ < R}
    have hop : IsOpen A := by
      have hn : Continuous (fun z : E => ‖z - p i‖) := (continuous_id.sub continuous_const).norm
      exact (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)
    have hsub : A ⊆ annulus (p i) r R := fun _ hz => ⟨hz.1.le,hz.2.le⟩
    have ha : A ⊆ Ω := by
      intro z hz
      apply hΩ i
      rw [mem_closedBall,dist_eq_norm]
      exact hz.2.le
    have hvu := Measure.eqOn_of_ae_eq
      (he.filter_mono (ae_mono (Measure.restrict_mono ha le_rfl))) (hv.mono hsub)
      (hh.1.mono hsub) (by rw [hop.interior_eq]; exact subset_closure)
    exact fun _ h₁ h₂ => hvu ⟨h₁,h₂⟩
  intro z hz
  change cap _ = _
  rw [hh.2.1 z hz,hsame (hg i)]

-- claim: G8-t2-10@2
/-- Conditional form of equation (40) for the actual weak solution
of (38). The hole minimizers are constructed here. When they have
classical representatives on label annuli as in (41), there is a
single representative of the weak solution continuous at the labels
with all exponents in (40). The bound (44) follows from minimization.
No pointwise convergence, compactness in a Hölder norm or modulus at
a label is assumed. Regularity away from the labels is not concluded. -/
theorem weak_label_estimate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s)
    (hγ : ContinuousOn γ (closure Ω \ range p)) (g : ι → ℝ)
    (hρ : ∀ i, ContDiffAt ℝ 1 ρ (p i)) (hp : ∀ i, 0 < ρ (p i))
    (hR : 0 < R) (hΩ : ∀ i, closedBall (p i) R ⊆ Ω)
    (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hclass : ∀ᶠ n in atTop, ∀ v, HoleMinimum D.scale p g (ε n) v →
      RegularOnHoles D p g a b R (ε n) v) :
    ∃ x : D.scale.graph, WeakField D p g x ∧
      ∃ u : E → ℝ, ⇑x.val.1 =ᵐ[m] u ∧ (∀ i, u (p i) = g i) ∧
        (∀ i, ContinuousWithinAt u Ω (p i)) ∧
        ∀ β : ℝ, 0 < β → β < a+2-finrank ℝ E →
          ∃ C > 0, ∀ i, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β := by
  obtain ⟨hmin,x,hx,hconv⟩ := shrinking_holes ho hb hc hd D h hγ g he ht
  classical
  let M := ∑ i, |g i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg (i) : |g i| ≤ M := Finset.single_le_sum (f := fun j => |g j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hreg : ∀ᶠ n in atTop, ∀ v, HoleMinimum D.scale p g (ε n) v →
      ∃ U, AnnularSolution D p g a b R M (ε n) v U := by
    filter_upwards [he,hclass] with n hn hr
    exact fun v hv => bounded_solution ho hb hc hd D h hg hM hΩ hn v hv (hr v hv)
  let P (n : ℕ) := (∃! v, HoleMinimum D.scale p g (ε n) v) ∧
    (∀ v, HoleMinimum D.scale p g (ε n) v →
      ∃ U, AnnularSolution D p g a b R M (ε n) v U)
  have hP : ∀ᶠ n in atTop, P n := hmin.and hreg
  have H (n : ℕ) : ∃ v U, P n → HoleMinimum D.scale p g (ε n) v ∧
      AnnularSolution D p g a b R M (ε n) v U := by
    by_cases hn : P n
    · obtain ⟨v,hv,_⟩ := hn.1
      obtain ⟨U,hU⟩ := hn.2 v hv
      exact ⟨v,U,fun _ => ⟨hv,hU⟩⟩
    exact ⟨x,fun _ => 0,fun hf => False.elim (hn hf)⟩
  choose X U hu using H
  have hX := hconv X (hP.mono fun n hn => (hu n hn).1)
  have h₁ : Tendsto (fun n => (X n).val.1) atTop (𝓝 x.val.1) :=
    (continuous_fst.comp continuous_subtypeVal).continuousAt.tendsto.comp hX
  obtain ⟨u,heq,hs⟩ := cluster_rep (U := U) h₁ (hP.mono fun n hn => (hu n hn).2.1)
  have H' (β : ℝ) (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E) :=
    cluster_estimate (D := D) (X := X) (g := g) h.length h.exponent hβ hlt hρ hp hR hΩ
      hM he ht (hP.mono fun n hn => (hu n hn).2) hs
  have hpos := sub_pos.mpr h.critical
  have H₀ := H' _ (half_pos hpos) (half_lt_self hpos)
  exact ⟨x,hx,u,heq,H₀.1,H₀.2.2,fun β hβ hlt => (H' β hβ hlt).2.1⟩

#print axioms weak_label_estimate

end NonLocalLib.Application.G8.Balls.Variational
