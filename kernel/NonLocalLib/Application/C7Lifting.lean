module

public import NonLocalLib.Application.C7
public import NonLocalLib.Application.C7Cancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C7 · The inhomogeneous projected-bond problem

Encode the two weighted gradients on ordered pairs incident to Ω.
For a zero exterior displacement this mask has no effect. On a
prescribed lifting the norm is the corresponding incident-pair energy.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C7Lifting
open MeasureTheory Set Filter Topology NonLocalLib.Application.C7Graph NonLocalLib.Application.C7Comparison
open NonLocalLib.Application.C7Forms NonLocalLib.Application.C7Truncation NonLocalLib.Application.C7Shift NonLocalLib.Application.C7Cancellation
open NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace ENNReal

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {d : Data E V} {C D P : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))

def incident (d : Data E V) := {z : E × E | z.1 ∈ d.Ω ∨ z.2 ∈ d.Ω}

def encoded (d : Data E V) (g : E → V) (p : Y × Y) :=
  ⇑p.1 =ᵐ[ν] (incident d).indicator (d.grad d.k g) ∧
  ⇑p.2 =ᵐ[ν] (incident d).indicator (d.grad d.t g)

def pair (h : Comparison d C D) : d.space →+ Y × Y :=
  d.field.toLinearMap.toAddMonoidHom.prod (line h).toLinearMap.toAddMonoidHom

def evaluate (h : Comparison d C D) : Y × Y →+ StrongDual ℝ d.space where
  toFun p := (1/2:ℝ) • (pivotLoad d.field p.1) +
    pivotLoad ((projection h).comp d.state) p.2
  map_zero' := by simp
  map_add' p q := by
    simp only [Prod.fst_add,Prod.snd_add,map_add,smul_add]
    exact add_add_add_comm _ _ _ _

theorem pair_injective (h : Comparison d C D)
    (pk : ∀ u : d.space, ‖d.state u‖^2 ≤ P*‖d.field u‖^2) :
    Function.Injective (pair h) := by
  intro u v huv
  have he : d.field u = d.field v := congrArg Prod.fst huv
  have hz : d.field (u-v) = 0 := by rw [map_sub,he,sub_self]
  have hk := pk (u-v)
  rw [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero] at hk
  have hn := d.norm_eq (u-v)
  rw [hz,norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (u-v)]))

theorem pair_encoded (h : Comparison d C D) (u : d.space) :
    encoded d (d.state u) (pair h u) := by
  have h' (k : E × E → ℝ) : d.grad k (d.state u) =ᵐ[ν]
      (incident d).indicator (d.grad k (d.state u)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (d.outside u),
      Measure.quasiMeasurePreserving_snd.ae (d.outside u)] with z hx hy
    by_cases hz : z ∈ incident d
    · rw [indicator_of_mem hz]
    rw [indicator_of_notMem hz,Data.grad,Data.inc,hx (fun ha => hz (Or.inl ha)),
      hy (fun hb => hz (Or.inr hb))]
    simp
  exact ⟨(d.field_eq u).trans (h' _),(line_ae h u).trans (h' _)⟩

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem encoded_add {g f : E → V} {p q : Y × Y} (hp : encoded d g p) (hq : encoded d f q) :
    encoded d (fun x => g x + f x) (p+q) := by
  have add (k : E × E → ℝ) (a b : Y)
      (ha : ⇑a =ᵐ[ν] (incident d).indicator (d.grad k g))
      (hb : ⇑b =ᵐ[ν] (incident d).indicator (d.grad k f)) :
      ⇑(a+b) =ᵐ[ν] (incident d).indicator (d.grad k (fun x => g x + f x)) := by
    refine (Lp.coeFn_add _ _).trans ?_
    filter_upwards [ha,hb] with z h₁ h₂
    by_cases h : z ∈ incident d
    · simp only [Pi.add_apply,h₁,h₂,indicator_of_mem h,Data.grad,Data.inc,
        add_sub_add_comm,inner_add_left,mul_add]
    simp [h₁,h₂,h]
  exact ⟨add _ _ _ hp.1 hq.1,add _ _ _ hp.2 hq.2⟩

private theorem correction {H G F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [AddCommGroup G] [NormedAddCommGroup F]
    (B : H →L[ℝ] H →L[ℝ] ℝ) (J : H →+ G) (T : G →+ StrongDual ℝ H) (D₀ : G →+ F)
    (r : ∀ u, T (J u) = B u) (inj : Function.Injective J) (p : H → ℝ)
    {P A : ℝ} (hP : 0 ≤ P) (hA : 0 ≤ A)
    (n : ∀ u, ‖u‖^2 = p u ^ 2 + ‖D₀ (J u)‖^2)
    (pk : ∀ u, p u ^ 2 ≤ P*‖D₀ (J u)‖^2)
    (hc : ∀ u, ‖D₀ (J u)‖^2/2 ≤ B u u)
    (f : StrongDual ℝ H) (g : G)
    (hb : ∀ u, |T g u| ≤ ‖D₀ g‖*‖D₀ (J u)‖ + A*‖D₀ g‖*p u) :
    (∃! v : H, T (g + J v) = f) ∧
      let c := 1 / (2*(P+1))
      ∀ v : H, T (g + J v) = f →
        ‖D₀ g+D₀ (J v)‖^2 ≤ ((1/c)^2 + ((1+A)/c+1)^2) * (‖f‖^2+‖D₀ g‖^2) := by
  obtain ⟨hex,est⟩ := C7.projectedLifting B J T D₀ r p hP hA n pk hc f g hb
  have hp (v : H) : g + J v - g ∈ Set.range J := ⟨v,by simp⟩
  refine ⟨?_,fun v hv => by rw [← map_add]; exact est _ (hp v) hv⟩
  obtain ⟨z,⟨⟨v,hv⟩,hz⟩,uniq⟩ := hex
  have he : g + J v = z := by rw [hv,add_sub_cancel]
  refine ⟨v, (congrArg T he).trans hz, ?_⟩
  intro w hw
  exact inj (add_left_cancel ((uniq _ ⟨hp w,hw⟩).trans he.symm))

theorem solve_exterior (h : Comparison d C D) (hc : Cancellation d) (hP : 0 ≤ P)
    (pk : ∀ u : d.space, ‖d.state u‖^2 ≤ P*‖d.field u‖^2)
    (f : StrongDual ℝ d.space) (p : Y × Y)
    (hb : ‖p.2‖ ≤ C*‖p.1‖) :
    (∃! v : d.space, evaluate h (p + pair h v) = f) ∧
      let c := 1 / (2*(P+1))
      ∀ v : d.space, evaluate h (p + pair h v) = f →
        ‖p.1+d.field v‖^2 ≤ ((1/c)^2 + ((1+C*D)/c+1)^2) * (‖f‖^2+‖p.1‖^2) := by
  have hcancel (v : d.space) : ‖d.field v‖^2 / 2 ≤ form h v v := by
    rw [form_apply,real_inner_self_eq_norm_sq]
    linarith [skew_nonneg h hc v]
  have hbound (v : d.space) :
      |evaluate h p v| ≤ ‖p.1‖ * ‖d.field v‖ + C*D * ‖p.1‖ * ‖d.state v‖ := by
    change |(1/2:ℝ)*⟪p.1,d.field v⟫ + ⟪p.2,projection h (d.state v)⟫| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans
        (abs_real_inner_le_norm _ _)
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact (mul_le_mul hb (projection_bound h _) (norm_nonneg _)
      (mul_nonneg h.pos₁ (norm_nonneg _))).trans_eq (by ring)
  have heq (v : d.space) : evaluate h (pair h v) = form h v := by
    ext x
    rw [form_apply]
    rfl
  exact correction (form h) (pair h) (evaluate h) (AddMonoidHom.fst Y Y)
    heq (pair_injective h pk) (fun v => ‖d.state v‖) hP
    (mul_nonneg h.pos₁ h.pos₂) (d.norm_eq) pk hcancel f p hbound

-- claim: C7-result-5@2
/-- Theorem 2.11 with controlled cancellation. Parametrize the solution
as g+v with zero-exterior v. The estimate is in the energy norm counting
both orientations of exterior bonds. The comparison constant C covers
both (2.1) and the lifting in (2.18). -/
theorem exterior (Ω : Set E) (k a t : E × E → ℝ)
    (h : Comparison (system Ω k a t) C D)
    (hc : Cancellation (system Ω k a t)) (hP : 0 ≤ P)
    (pk : ∀ u : (system Ω k a t).space,
      ‖(system Ω k a t).state u‖^2 ≤ P * ‖(system Ω k a t).field u‖^2)
    (f : StrongDual ℝ (system Ω k a t).space)
    (g : E → E) (p : Y × Y) (hg : encoded (system Ω k a t) g p)
    (hb : ‖p.2‖ ≤ C * ‖p.1‖) :
    (∃! v : (system Ω k a t).space, evaluate h (p+pair h v) = f) ∧
    let c := 1 / (2*(P+1))
    ∀ v : (system Ω k a t).space, evaluate h (p+pair h v) = f →
      encoded (system Ω k a t) (fun x => g x + (system Ω k a t).state v x) (p+pair h v) ∧
      (∀ᵐ x ∂volume, x ∉ Ω → g x + (system Ω k a t).state v x = g x) ∧
      ‖(p+pair h v).1‖^2 ≤ ((1/c)^2 + ((1+C*D)/c+1)^2) * (‖f‖^2+‖p.1‖^2) := by
  obtain ⟨H,H'⟩ := solve_exterior h hc hP pk f p hb
  refine ⟨H,fun v hv => ⟨encoded_add hg (pair_encoded h v),?_,H' v hv⟩⟩
  filter_upwards [(system Ω k a t).outside v] with x hx
  intro he
  rw [hx he,add_zero]

#print axioms exterior

end NonLocalLib.Application.C7Lifting
