import PaperLib.Analysis.PDE.NonlocalVectorCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
C2-T3.1@1 与 C2-T4.1@1 · 2011 年作者预印本第 7–8、13–14 页 · 未编译草稿

只考虑散度这一支。μ 是 s-有限测度，H 是实内积空间。
PaperLib 的 nonlocalGrad 在此表示散度伴随 D*，请勿与原文的 G 混淆。
通量 N 在内域 x ∈ Ω 上定义，对外部作用域中的 y 积分。
-/

open MeasureTheory PDE
open scoped InnerProductSpace

namespace NonlocalExtended.C2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {μ : Measure X} [SFinite μ] {α f : X → X → H}

/-- 把 PaperLib 的配对公式写成手稿中的 D*u = −(u′ − u)α。 -/
theorem divAdjoint (u : X → ℝ) (hα : IsAntisymKernel α)
    (h₁ : Integrable (fun z : X × X ↦ u z.1 * ⟪f z.1 z.2, α z.1 z.2⟫_ℝ) (μ.prod μ))
    (h₂ : Integrable (fun z : X × X ↦ u z.1 * ⟪f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x, u x * nonlocalDiv μ α f x ∂μ =
      ∫ x, ∫ y, ⟪-((u y - u x) • α x y), f x y⟫_ℝ ∂μ ∂μ :=
  hα.integral_mul_nonlocalDiv_eq (μ := μ) (v := u) (f := f) h₁ h₂

/-- 式 (4.1) 中的 Ω_c。 -/
def collar (Ω : Set X) (α : X → X → H) : Set X :=
  {y | y ∉ Ω ∧ ∃ x ∈ Ω, α x y ≠ 0}

/-- 对内域点 x，外域中不属于 Ω_c 的 y 不产生贡献。 -/
theorem restrictFlux {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hc : MeasurableSet (collar Ω α)) {x : X} (hx : x ∈ Ω) :
    nonlocalDivOn μ Ωᶜ α f x = nonlocalDivOn μ (collar Ω α) α f x := by
  let g (y : X) := ⟪f x y + f y x, α x y⟫_ℝ
  have hz (y : X) (hy : y ∉ Ω ∪ collar Ω α) : g y = 0 := by
    have ha : α x y = 0 := by
      by_contra hne
      exact hy (Or.inr ⟨fun h ↦ hy (Or.inl h), x, hx, hne⟩)
    simp only [g, ha, inner_zero_right]
  have hset : (Ω ∪ collar Ω α) ∩ Ωᶜ = collar Ω α := by
    ext y
    exact ⟨fun h ↦ Or.resolve_left h.1 h.2, fun h ↦ ⟨Or.inr h, h.1⟩⟩
  change (∫ y in Ωᶜ, g y ∂μ) = ∫ y in collar Ω α, g y ∂μ
  calc
    _ = ∫ y in Ω ∪ collar Ω α, g y ∂(μ.restrict Ωᶜ) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = _ := by rw [Measure.restrict_restrict (hΩ.union hc), hset]

/-- 2011 年版内域通量公式。两边的外层积分都在 Ω 上。 -/
theorem innerFlux {Ω : Set X} (hΩ : MeasurableSet Ω)
    (hc : MeasurableSet (collar Ω α)) (hα : IsAntisymKernel α)
    (hint : Integrable (fun z : X × X ↦ ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ) (μ.prod μ)) :
    ∫ x in Ω, nonlocalDiv μ α f x ∂μ =
      ∫ x in Ω, nonlocalDivOn μ (collar Ω α) α f x ∂μ := by
  let g (z : X × X) := ⟪f z.1 z.2 + f z.2 z.1, α z.1 z.2⟫_ℝ
  have hpart (A : Set X) : Integrable g ((μ.restrict Ω).prod (μ.restrict A)) :=
    hint.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  -- 限制到 Ω × Ω 后，反对称性消去全部内部交换。
  have hcancel : (∫ x in Ω, nonlocalDivOn μ Ω α f x ∂μ) = 0 :=
    hα.setIntegral_nonlocalDivOn_eq_zero (μ := μ) (f := f) Ω (hpart Ω)
  have hi : Integrable (nonlocalDivOn μ Ω α f) (μ.restrict Ω) :=
    (hpart Ω).integral_prod_left
  have ho : Integrable (nonlocalDivOn μ Ωᶜ α f) (μ.restrict Ω) :=
    (hpart Ωᶜ).integral_prod_left
  calc
    _ = ∫ x in Ω, (nonlocalDivOn μ Ω α f x + nonlocalDivOn μ Ωᶜ α f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := Ω) hint.prod_right_ae] with x hx
      exact (integral_add_compl hΩ hx).symm
    _ = ∫ x in Ω, nonlocalDivOn μ Ωᶜ α f x ∂μ := by
      rw [integral_add hi ho, hcancel, zero_add]
    _ = _ := setIntegral_congr_fun hΩ fun _ hx ↦ restrictFlux (μ := μ) (f := f) hΩ hc hx

#print axioms divAdjoint
#print axioms innerFlux

end NonlocalExtended.C2
