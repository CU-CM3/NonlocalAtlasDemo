module

public import NonLocalLib.Application.N4MeshJump
public import NonLocalLib.Application.N4MeshContinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every finite-energy piecewise constant zero extension vanishes above the threshold
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N4.Conforming
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6MildTests E6Conservation E12Energy E5Tests Module
open F1.Endpoint F1.Endpoint.Region

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {s p t a L A B h C R ε : ℝ}
    {u v f g : E → ℝ} {Ω K : Set E} {x y z : E}


theorem separated_values {S : Set ℝ} (hS : S.Finite) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ y ∈ S, |x-y| ≤ C*(x-y)^2 := by
  obtain ⟨C,hC⟩ := ((hS.prod hS).image (fun q : ℝ × ℝ => |q.1-q.2|⁻¹)).bddAbove
  refine ⟨C,?_⟩
  intro x hx y hy
  by_cases he : x = y
  · simp [he]
  have h : |x-y|⁻¹ ≤ C := hC ⟨(x,y),⟨hx,hy⟩,rfl⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg (x-y)))
  rw [← sq_abs,pow_two,inv_mul_cancel_left₀ (abs_ne_zero.mpr (sub_ne_zero.mpr he))]

theorem Grid.finite_range (M : Grid Ω R h) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hu : M.P0 u) : ∃ S : Set ℝ, S.Finite ∧ ∀ᵐ x ∂μ, u x ∈ S := by
  choose c hc using hu.2
  refine ⟨insert 0 (Set.range fun i : M.cells => c i.1 i.2), (Set.finite_range _).insert _,?_⟩
  filter_upwards [M.in_cells μ] with x hx
  by_cases h : x ∈ Ω
  · obtain ⟨K,hK,hi⟩ := hx h
    exact Or.inr ⟨⟨K,hK⟩,(hc K hK _ hi).symm⟩
  exact Or.inl (hu.1 x h)

theorem Grid.step_rigidity [Nontrivial E] (M : Grid Ω R h)
    (hb : Bornology.IsBounded Ω) (hs : 1/2 ≤ s) (hu : M.P0 u)
    (hm : Measurable u) (he : Integrable (fun q => inc u q ^ 2) (pairs μ s)) :
    u =ᵐ[μ] 0 := by
  obtain ⟨S,hS,hv⟩ := M.finite_range μ hu
  obtain ⟨C,hC⟩ := separated_values hS
  have h : ∀ᵐ q ∂μ.prod μ, u q.1 = u q.2 := by
    have ht := gap_control (C := C) MeasurableSet.univ convex_univ hs hm he
    apply Eventually.mono (ht _)
    · exact fun _ hh => hh (mem_univ _) (mem_univ _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv,
      Measure.quasiMeasurePreserving_snd.ae hv] with q hx hy
    exact fun _ _ => hC _ hx _ hy
  have hμ : 0 < μ (closure Ω)ᶜ :=
    isClosed_closure.isOpen_compl.measure_pos μ (nonempty_compl.mpr hb.isCompact_closure.ne_univ)
  by_contra hn
  apply hμ.ne'
  have ha : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, u x = u y := Measure.ae_ae_of_ae_prod h
  rw [ae_iff] at ha
  refine measure_mono_null ?_ ha
  intro x hx hx'
  exact hn (hx'.mono fun y hy => hy.symm.trans (hu.1 x (fun h => hx (subset_closure h))))

#print axioms Grid.step_rigidity

end NonLocalLib.Application.N4.Conforming
