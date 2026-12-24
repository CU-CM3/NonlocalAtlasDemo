module

public import NonLocalLib.Kernel.BondGradient
public import NonLocalLib.Kernel.BondLimit
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Ring

/-!
# Closed graph of a regional nonlocal gradient

The graph norm is the sum of the squared state and gradient norms,
under a square root. A strong limit in each coordinate admits a common
almost-everywhere subsequence. The translations that evaluate the two
ends of each bond preserve null sets, so the second coordinate is the
gradient of the first one even if the weight has infinite mass.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondGraph

open BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S T : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ : ℝ}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))
local notation "Z" => WithLp 2 (X × Y)

/-- Transfer an almost-everywhere property to both ends of almost every bond. -/
theorem endpoints {P : E → Prop} (good : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z ∂ν, P z.2 ∧ P (z.2 + z.1) := by
  have shear : MeasurePreserving (fun z : E × E => (z.2, z.2 + z.1)) ν ν :=
    measurePreserving_prod_add_swap volume volume
  have one : ∀ᵐ z ∂ν, P z.2 := Measure.quasiMeasurePreserving_snd.ae good
  exact one.and (shear.quasiMeasurePreserving.ae one)

theorem gradient_congr (S : Set E) (k : ℝ → ℝ) (δ : ℝ) (eq : u =ᵐ[volume] v) :
    gradient S k δ u =ᵐ[ν] gradient S k δ v := by
  filter_upwards [endpoints eq] with z hz
  simp only [gradient, increment, hz.1, hz.2]

theorem gradient_limit (S : Set E) (k : ℝ → ℝ) (δ : ℝ)
    {g : ℕ → X} {d : ℕ → Y} {g₀ : X} {d₀ : Y}
    (strong : Tendsto g atTop (𝓝 g₀)) (other : Tendsto d atTop (𝓝 d₀))
    (eq : ∀ n, ⇑(d n) =ᵐ[ν] gradient S k δ (g n)) :
    ⇑d₀ =ᵐ[ν] gradient S k δ g₀ := by
  obtain ⟨ψ, hψ, a⟩ := (tendstoInMeasure_of_tendsto_Lp strong).exists_seq_tendsto_ae
  obtain ⟨χ, hχ, b⟩ := (tendstoInMeasure_of_tendsto_Lp
    (other.comp hψ.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [endpoints a, b, ae_all_iff.mpr eq] with z hz hd he
  have lim : Tendsto (fun n => d (ψ (χ n)) z) atTop (𝓝 (gradient S k δ g₀ z)) := by
    simp_rw [he, gradient, increment]
    by_cases h : z.2 ∈ S ∧ z.2 + z.1 ∈ S
    · simp only [h]
      exact ((hz.2.sub hz.1).comp hχ.tendsto_atTop).const_mul _
    · simp only [h, ↓reduceIte]
      exact tendsto_const_nhds
  exact tendsto_nhds_unique hd lim

def graph (S : Set E) (k : ℝ → ℝ) (δ : ℝ) : Submodule ℝ Z where
  carrier := {a | ⇑a.snd =ᵐ[ν] gradient S k δ a.fst}
  zero_mem' := by
    change ⇑(0 : Y) =ᵐ[ν] gradient S k δ (0 : X)
    apply (Lp.coeFn_zero _ _ _).trans
    apply EventuallyEq.trans _ (gradient_congr S k δ (Lp.coeFn_zero _ _ _)).symm
    filter_upwards with z
    simp [gradient, increment]
  add_mem' := by
    intro a b ha hb
    change ⇑a.snd =ᵐ[ν] gradient S k δ a.fst at ha
    change ⇑b.snd =ᵐ[ν] gradient S k δ b.fst at hb
    change ⇑(a.snd + b.snd) =ᵐ[ν] gradient S k δ ⇑(a.fst + b.fst)
    apply (Lp.coeFn_add _ _).trans
    apply EventuallyEq.trans _ (gradient_congr S k δ (Lp.coeFn_add a.fst b.fst)).symm
    filter_upwards [ha, hb] with z h₁ h₂
    simp only [Pi.add_apply, h₁, h₂, gradient, increment]
    split <;> ring
  smul_mem' := by
    intro c a ha
    change ⇑a.snd =ᵐ[ν] gradient S k δ a.fst at ha
    change ⇑(c • a.snd) =ᵐ[ν] gradient S k δ ⇑(c • a.fst)
    apply (Lp.coeFn_smul _ _).trans
    apply EventuallyEq.trans _ (gradient_congr S k δ (Lp.coeFn_smul c a.fst)).symm
    filter_upwards [ha] with z hz
    simp only [Pi.smul_apply, hz, gradient, increment, smul_eq_mul]
    split <;> ring

theorem graph_closed (S : Set E) (k : ℝ → ℝ) (δ : ℝ) :
    IsClosed (graph S k δ : Set Z) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  have x : Tendsto (fun n => (a n).fst) atTop (𝓝 b.fst) :=
    ((WithLp.fstL 2 ℝ X Y).continuous.tendsto b).comp lim
  have y : Tendsto (fun n => (a n).snd) atTop (𝓝 b.snd) :=
    ((WithLp.sndL 2 ℝ X Y).continuous.tendsto b).comp lim
  exact gradient_limit S k δ x y ha

end NonLocalLib.Kernel.BondGraph
