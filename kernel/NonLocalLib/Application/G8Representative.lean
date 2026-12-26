module

public import NonLocalLib.Application.G8WeakLabels

/-!
# A common representative for the label estimates and interior regularity

Calder and Slepčev, arXiv:1810.04351v2, Theorem 2.10, PDF pp. 12–13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open NonLocalLib.Application.G8.Barrier

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {Ω : Set E}
  {ι : Type*} [Fintype ι] {p : ι → E} {u v : E → ℝ}
local notation "m" => μ.restrict Ω

section
variable [μ.IsOpenPosMeasure]

omit [BorelSpace E] in
/-- Almost everywhere bounds between two continuous functions are pointwise
bounds on an open set. The reference measure must charge every open ball. -/
theorem pointwise_on_open {A : Set E} (h : IsOpen A) (hu : ContinuousOn u A)
    (hv : ContinuousOn v A) (hle : ∀ᵐ z ∂μ.restrict A, u z ≤ v z) :
    ∀ z ∈ A, u z ≤ v z := by
  have he : (fun z => min (u z) (v z)) =ᵐ[μ.restrict A] u :=
    hle.mono fun _ hz => min_eq_left hz
  have heq := Measure.eqOn_open_of_ae_eq he h (fun z hz =>
    (hu z hz).tendsto.min (hv z hz).tendsto) hu
  intro z hz
  exact (heq hz).symm.le.trans (min_le_right _ _)

/-- Use the prescribed values on the finite label set and the continuous
representative off that set. The same function works for every exponent
and the bounds keep exactly the same constants. -/
theorem paste_estimate (ho : IsOpen Ω) (he : u =ᵐ[m] v)
    (hv : ContinuousOn v (Ω \ range p)) :
    ∃ w : E → ℝ, u =ᵐ[m] w ∧ (∀ i, w (p i) = u (p i)) ∧
      (∀ z ∈ Ω \ range p, w =ᶠ[𝓝 z] v) ∧
      ∀ (β C : ℝ), 0 < β → (∀ i, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β) →
        ∀ i, ∀ z ∈ Ω, |w z - w (p i)| ≤ C * ‖z-p i‖ ^ β := by
  classical
  let w := fun z => if z ∈ range p then u z else v z
  have hw : u =ᵐ[m] w := by
    filter_upwards [he] with z hz
    simp only [w, ← hz, ite_self]
  have hi (i : ι) : w (p i) = u (p i) := ite_eq_left (mem_range_self i)
  have hop : IsOpen (Ω \ range p) := ho.sdiff (finite_range p).isClosed
  have hoff (z) (hz : z ∈ Ω \ range p) : w =ᶠ[𝓝 z] v := by
    filter_upwards [hop.mem_nhds hz] with y hy using ite_eq_right hy.2
  refine ⟨w,hw,hi,hoff,?_⟩
  intro β C hβ H i z hz
  rw [hi i]
  by_cases hp : z ∈ range p
  · rw [show w z = u z from ite_eq_left hp]
    exact H i z hz
  have hsub : Ω \ range p ⊆ Ω := sdiff_subset
  have hrest := he.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have ha : ∀ᵐ y ∂μ.restrict (Ω \ range p), |v y - u (p i)| ≤ C * ‖y-p i‖ ^ β := by
    filter_upwards [hrest,ae_restrict_mem hop.measurableSet] with y hy hy'
    rw [← hy]
    exact H i y hy'.1
  have hpow : Continuous (fun y : E => C * ‖y-p i‖ ^ β) :=
    continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      (fun _ => .inr hβ.le))
  rw [show w z = v z from ite_eq_right hp]
  exact pointwise_on_open hop (hv.sub continuousOn_const).abs hpow.continuousOn ha z ⟨hz,hp⟩

end

section
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [Nonempty ι] [μ.IsAddHaarMeasure] {γ ρ : E → ℝ} {a b s R : ℝ} {ε : ℕ → ℝ}

/-- Local regularity data without boundary values. The field is constant
inside the holes only in the almost everywhere sense of minimization. -/
def ClassicalNearHoles (D : Densities μ Ω γ ρ) (p : ι → E) (a b R r : ℝ)
    (x : D.scale.graph) : Prop :=
  ∃ U : E → ℝ, ⇑x.val.1 =ᵐ[m] U ∧
    ∀ i, ContinuousOn U (closedBall (p i) R) ∧
      ∀ z, r < ‖z-p i‖ → ‖z-p i‖ < R →
        DifferentiableAt ℝ U z ∧
        DifferentiableAt ℝ (current (weight ρ (p i) b a) U) z ∧
        Barrier.div (current (weight ρ (p i) b a) U) z = 0

omit [Fintype ι] [Nontrivial E] [Nonempty ι] in
/-- The a.e. constraint in the variational problem fixes the value on the
whole closed hole once continuity across the inner sphere is available. -/
theorem hole_boundary {D : Densities μ Ω γ ρ} {g : ι → ℝ} {r : ℝ}
    {x : D.scale.graph} (hr : 0 < r) (hrR : r ≤ R)
    (hΩ : ∀ i, closedBall (p i) R ⊆ Ω) (hx : HoleMinimum D.scale p g r x)
    (hclass : ClassicalNearHoles D p a b R r x) :
    RegularOnHoles D p g a b R r x := by
  obtain ⟨U,hu,H⟩ := hclass
  refine ⟨U,hu,fun i => ?_⟩
  have hs : closedBall (p i) r ⊆ closedBall (p i) R := closedBall_subset_closedBall hrR
  have ho : ball (p i) r ⊆ Ω := ball_subset_closedBall.trans (hs.trans (hΩ i))
  have heq : U =ᵐ[μ.restrict (ball (p i) r)] (fun _ => g i) := by
    have hsub := ae_mono (Measure.restrict_mono ho (le_refl μ))
    filter_upwards [hu.filter_mono hsub, (hx.1 i).filter_mono hsub,
      ae_restrict_mem isOpen_ball.measurableSet] with z hz he hm
    exact hz.symm.trans (he (mem_ball.mp hm))
  have hc := (H i).1.mono hs
  have hop := Measure.eqOn_open_of_ae_eq heq isOpen_ball (hc.mono ball_subset_closedBall)
    continuousOn_const
  have hcl := hop.of_subset_closure hc continuousOn_const ball_subset_closedBall
    (by rw [closure_ball _ hr.ne'])
  refine ⟨hcl (mem_closedBall_self hr.le), (H i).1.mono ?_, ?_, (H i).2⟩
  · intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact hz.2
  intro z hz
  apply hcl
  rw [mem_closedBall,dist_eq_norm,hz]

-- claim: G8-t2-10@2
/-- The two regularity inputs are separate. Given continuity across
the small spheres and the classical equation on the shrinking annuli,
and continuity of some representative away from the labels, there is one
continuous representative of the weak solution satisfying
(40) simultaneously for all exponents. It agrees locally off the labels with
every continuous representative of that solution, so any interior smoothness
already established for such a representative is preserved. Neither regularity
input, nor the interior Schauder estimate, is proved by this step. -/
theorem solution_representative (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s)
    (hγ : ContinuousOn γ (closure Ω \ range p)) (g : ι → ℝ)
    (hρ : ∀ i, ContDiffAt ℝ 1 ρ (p i)) (hp : ∀ i, 0 < ρ (p i))
    (hR : 0 < R) (hΩ : ∀ i, closedBall (p i) R ⊆ Ω)
    (he : ∀ᶠ n in atTop, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (hclass : ∀ᶠ n in atTop, ∀ v, HoleMinimum D.scale p g (ε n) v →
      ClassicalNearHoles D p a b R (ε n) v)
    (hinterior : ∀ x : D.scale.graph, WeakField D p g x →
      ∃ v : E → ℝ, ⇑x.val.1 =ᵐ[m] v ∧ ContinuousOn v (Ω \ range p)) :
    ∃ x : D.scale.graph, WeakField D p g x ∧
      ∃ w : E → ℝ, ⇑x.val.1 =ᵐ[m] w ∧ (∀ i, w (p i) = g i) ∧ ContinuousOn w Ω ∧
        (∀ β : ℝ, 0 < β → β < a+2-finrank ℝ E →
          ∃ C > 0, ∀ i, ∀ z ∈ Ω, |w z - w (p i)| ≤ C * ‖z-p i‖ ^ β) ∧
        ∀ (A : Set E) (v : E → ℝ), IsOpen A → A ⊆ Ω → ContinuousOn v A →
          ⇑x.val.1 =ᵐ[μ.restrict A] v → ∀ z ∈ A, w =ᶠ[𝓝 z] v := by
  have hreg : ∀ᶠ n in atTop, ∀ v, HoleMinimum D.scale p g (ε n) v →
      RegularOnHoles D p g a b R (ε n) v := by
    filter_upwards [he,ht.eventually (gt_mem_nhds hR),hclass] with n hn hn' hcl
    exact fun v hv => hole_boundary hn hn'.le hΩ hv (hcl v hv)
  obtain ⟨x,hx,u,hu,hl,_,H⟩ := weak_label_estimate ho hb hc hd D h hγ g hρ hp hR hΩ he ht hreg
  obtain ⟨v,heq,hv⟩ := hinterior x hx
  obtain ⟨w,hw,hi,hlocal,htransfer⟩ := paste_estimate ho (hu.symm.trans heq) hv
  have H' (β : ℝ) (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E) :
      ∃ C > 0, ∀ i, ∀ z ∈ Ω, |w z - w (p i)| ≤ C * ‖z-p i‖ ^ β := by
    obtain ⟨C,hC,hest⟩ := H β hβ hlt
    exact ⟨C,hC,htransfer β C hβ hest⟩
  have hpos := sub_pos.mpr h.critical
  obtain ⟨_,_,H₀⟩ := H' _ (half_pos hpos) (half_lt_self hpos)
  have hop : IsOpen (Ω \ range p) := ho.sdiff (finite_range p).isClosed
  have hc' : ContinuousOn w Ω := by
    intro z hz
    by_cases hmem : z ∈ range p
    · obtain ⟨i,rfl⟩ := hmem
      exact continuous_at_label (half_pos hpos) (H₀ i)
    have hz' : z ∈ Ω \ range p := ⟨hz,hmem⟩
    exact ((hv.continuousAt (hop.mem_nhds hz')).congr (hlocal z hz').symm).continuousWithinAt
  have hrep := hu.trans hw
  refine ⟨x,hx,w,hrep,fun i => (hi i).trans (hl i),hc',H',?_⟩
  intro A V hA hsub hcV hV z hz
  have hae := hrep.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have heq' := Measure.eqOn_open_of_ae_eq (hae.symm.trans hV) hA (hc'.mono hsub) hcV
  filter_upwards [hA.mem_nhds hz] with y hy using heq' hy

#print axioms solution_representative

end

end NonLocalLib.Application.G8.Balls.Variational
