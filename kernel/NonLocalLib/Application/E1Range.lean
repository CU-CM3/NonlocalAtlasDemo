module

public import NonLocalLib.Application.E1Best
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E1 · Closed range of the weighted Dirichlet increments

A limit in the product Lp space still comes from a single scalar function.
Choose a single exterior point with a good row, use its prescribed value
to recover the almost-everywhere limit, then identify all the increments.
This also removes the additive constant in uniqueness.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Range
open MeasureTheory Real Filter Set Topology E1Best
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {Ω : Set X} {p : ℝ}
    {K : X → X → ℝ} {g u v : X → ℝ} {q : ℝ≥0∞}

def Exterior (μ : Measure X) (Ω : Set X) (g u : X → ℝ) : Prop :=
  ∀ᵐ x ∂μ, x ∉ Ω → u x = g x

def increment (p : ℝ) (K : X → X → ℝ) (u : X → ℝ) (z : X × X) :=
  K z.1 z.2 ^ p⁻¹ * (u z.1 - u z.2)

def Represents (μ : Measure X) (p : ℝ) (K : X → X → ℝ) (u : X → ℝ)
    (G : Lp ℝ q (μ.prod μ)) : Prop :=
  (G : X × X → ℝ) =ᵐ[μ.prod μ] increment p K u

def Range (μ : Measure X) (Ω : Set X) (p : ℝ) (q : ℝ≥0∞)
    (K : X → X → ℝ) (g : X → ℝ) : Set (Lp ℝ q (μ.prod μ)) :=
  {G | ∃ u : X → ℝ, Measurable u ∧ Exterior μ Ω g u ∧ Represents μ p K u G}

theorem anchor (hΩ : μ Ωᶜ ≠ 0) {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∃ x ∉ Ω, P x := by
  by_contra! hbad
  apply hΩ
  apply measure_mono_null _ (ae_iff.mp h)
  exact fun x hx => hbad x hx

theorem stable : Stable (Range μ Ω p q K g) := by
  rintro A ⟨u,hu,he,ha⟩ B ⟨v,hv,hf,hb⟩
  let C := (1/2 : ℝ) • (A+B)
  have hc : ∀ᵐ z ∂μ.prod μ, C z = (A z+B z)/2 := by
    filter_upwards [Lp.coeFn_smul (1/2 : ℝ) (A+B),Lp.coeFn_add A B] with z hx hy
    simp only [C,hx,Pi.smul_apply,hy,Pi.add_apply,smul_eq_mul]
    ring
  refine ⟨C,⟨fun x => (u x+v x)/2,(hu.add hv).div_const _,?_,?_⟩,hc⟩
  · filter_upwards [he,hf] with x hx hy
    intro h
    rw [hx h,hy h]
    ring
  filter_upwards [ha,hb,hc] with z hx hy hz
  rw [hz,hx,hy]
  unfold increment
  ring

variable [SFinite μ]

theorem injective (hΩ : μ Ωᶜ ≠ 0) (hK : ∀ᵐ z ∂μ.prod μ, 0 < K z.1 z.2)
    (hu : Exterior μ Ω g u) (hv : Exterior μ Ω g v)
    {G : Lp ℝ q (μ.prod μ)} (ha : Represents μ p K u G) (hb : Represents μ p K v G) :
    u =ᵐ[μ] v := by
  obtain ⟨y,hy,hy₁,hy₂,hy₃,hy₄⟩ := anchor hΩ
    (hu.and (hv.and ((Measure.ae_ae_of_ae_prod hK).and
      (Measure.ae_ae_of_ae_prod (ha.symm.trans hb)))))
  filter_upwards [hy₃,hy₄] with x hx he
  change K y x ^ p⁻¹ * (u y-u x) = K y x ^ p⁻¹ * (v y-v x) at he
  rw [hy₁ hy,hy₂ hy] at he
  exact sub_right_inj.mp (mul_left_cancel₀ (rpow_pos_of_pos hx p⁻¹).ne' he)

theorem recover (hΩ : μ Ωᶜ ≠ 0) (hm : Measurable (fun z : X × X => K z.1 z.2))
    (hK : ∀ᵐ z ∂μ.prod μ, 0 < K z.1 z.2)
    {u : ℕ → X → ℝ} (he : ∀ n, Exterior μ Ω g (u n))
    {F : X × X → ℝ} (hF : Measurable F)
    (h : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => increment p K (u n) z) atTop (𝓝 (F z))) :
    ∃ v : X → ℝ, Measurable v ∧ Exterior μ Ω g v ∧ F =ᵐ[μ.prod μ] increment p K v := by
  obtain ⟨y,hy,hy₁,hy₂,hy₃⟩ := anchor hΩ
    ((ae_all_iff.mpr he).and ((Measure.ae_ae_of_ae_prod hK).and
      (Measure.ae_ae_of_ae_prod h)))
  let v := fun x => g y - F (y,x) / K y x ^ p⁻¹
  have h₁ : Measurable v := by
    have h₀ : Measurable (fun x => K y x) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact measurable_const.sub ((hF.comp (measurable_const.prodMk measurable_id)).div
      (h₀.pow_const _))
  have hv : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    filter_upwards [hy₂,hy₃] with x hx hlim
    have hpos : 0 < K y x ^ p⁻¹ := rpow_pos_of_pos hx _
    refine (tendsto_const_nhds.sub (hlim.div_const (K y x ^ p⁻¹))).congr'
      (Eventually.of_forall fun i => ?_)
    change g y - K y x ^ p⁻¹ * (u i y-u i x) / K y x ^ p⁻¹ = u i x
    rw [mul_div_cancel_left₀ _ hpos.ne',hy₁ i hy,sub_sub_cancel]
  refine ⟨v,h₁,?_,?_⟩
  · filter_upwards [hv,ae_all_iff.mpr he] with x hx hx'
    intro hout
    exact tendsto_nhds_unique hx
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hx' i hout).symm))
  filter_upwards [h,Measure.quasiMeasurePreserving_fst.ae hv,
    Measure.quasiMeasurePreserving_snd.ae hv] with z hz hx hy
  exact tendsto_nhds_unique hz ((hx.sub hy).const_mul _)

theorem closed [Fact (1 ≤ q)] (hΩ : μ Ωᶜ ≠ 0)
    (hm : Measurable (fun z : X × X => K z.1 z.2))
    (hK : ∀ᵐ z ∂μ.prod μ, 0 < K z.1 z.2)
    (G : ℕ → Lp ℝ q (μ.prod μ)) (F : Lp ℝ q (μ.prod μ))
    (hG : ∀ n, G n ∈ Range μ Ω p q K g)
    (h : Tendsto G atTop (𝓝 F)) : F ∈ Range μ Ω p q K g := by
  choose u _ he ha using hG
  obtain ⟨s,_,hs⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  apply recover hΩ hm hK (fun i => he (s i)) (Lp.stronglyMeasurable F).measurable
  filter_upwards [ae_all_iff.mpr ha,hs] with z hz ht
  exact ht.congr' (Eventually.of_forall fun i => hz (s i))

#print axioms closed

end NonLocalLib.Application.E1Range
