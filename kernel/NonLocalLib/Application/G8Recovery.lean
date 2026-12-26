module

public import NonLocalLib.Application.G8Holes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximation in weighted energy by functions constant near the labels

Calder and Slepčev, arXiv:1810.04351v2, (42)–(43), PDF p. 13.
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

variable {a b s : ℝ}

namespace Densities
variable (D : Densities μ Ω γ ρ)
variable [μ.IsAddHaarMeasure]

theorem residual (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (w : D.scale.graph) {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hj : IntegrableOn (jetError γ w.val.1 (D.unpack w).2 f) Ω μ) :
    ∃ v : D.scale.graph, ⇑v.val.1 =ᵐ[m] (fun t => w.val.1 t - f t) ∧
      ‖v.val.2‖^2 ≤ (D.hi^2 + 1) * ∫ t in Ω, jetError γ w.val.1 (D.unpack w).2 f t ∂μ := by
  let G := (D.unpack w).2
  obtain ⟨hv,hg⟩ := control_smooth (μ := μ) ho hb hf
  let q : 𝓥 × 𝓓 := (hv.toLp f, hg.toLp (fderiv ℝ f))
  have he : ⇑q.1 =ᵐ[m] f := hv.coeFn_toLp
  have he' : ⇑q.2 =ᵐ[m] fderiv ℝ f := hg.coeFn_toLp
  have hs : q ∈ smoothPairs m := ⟨f,hf.of_le (by simp),he,he'⟩
  let d := D.unpack w - q
  have hd : ⇑d.2 =ᵐ[m] (fun t => G t - fderiv ℝ f t) := by
    filter_upwards [Lp.coeFn_sub G q.2,he'] with t ht ht'
    exact ht.trans (by rw [Pi.sub_apply,ht'])
  have hi : IntegrableOn (fun t => γ t * ‖d.2 t‖^2) Ω μ := by
    apply (Integrable.sub hj ((Lp.memLp w.val.1).sub hv).integrable_sq).congr
    filter_upwards [hd] with t ht
    simp [ht,jetError,G]
  have ha : admissible μ Ω γ d :=
    ⟨(hPairs m).sub_mem (D.finite w).1 ((smoothPairs m).le_topologicalClosure hs),hi⟩
  obtain ⟨v,hv'⟩ := D.covers ha
  refine ⟨v,?_,?_⟩
  · change ⇑(D.unpack v).1 =ᵐ[m] _
    rw [hv']
    filter_upwards [Lp.coeFn_sub w.val.1 q.1,he] with t ht ht'
    exact ht.trans (by rw [Pi.sub_apply,ht'])
  have hD : ‖v.val.2‖^2 = ∫ t in Ω, γ t * ‖d.2 t‖^2 * ρ t^2 ∂μ := by
    have h := D.energy v
    rw [Scale.cost,hv',objective] at h
    linarith
  rw [hD, ← integral_const_mul]
  have hmeas : AEStronglyMeasurable (fun t => γ t * ‖d.2 t‖^2 * ρ t^2) m :=
    hi.aestronglyMeasurable.mul (D.density.pow 2)
  have hle : (fun t => γ t * ‖d.2 t‖^2 * ρ t^2) ≤ᵐ[m]
      (fun t => (D.hi^2+1) * jetError γ w.val.1 G f t) := by
    filter_upwards [D.base,D.bounds,hd] with t ht ht' hd'
    have hp := zero_le_one.trans ht
    rw [hd',mul_comm _ (ρ t ^ 2)]
    exact mul_le_mul ((pow_le_pow_left₀ (D.pos.le.trans ht'.1) ht'.2 2).trans
      (le_add_of_nonneg_right zero_le_one)) (le_add_of_nonneg_left (sq_nonneg _))
      (mul_nonneg hp (sq_nonneg _)) (by positivity)
  have hI := hj.const_mul (D.hi^2+1)
  have hint : Integrable (fun t => γ t * ‖d.2 t‖^2 * ρ t^2) m := by
    apply hI.mono' hmeas
    filter_upwards [hle,D.base] with t ht hγ
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hγ) (sq_nonneg _))
      (sq_nonneg _))]
    exact ht
  exact integral_mono_ae hint hI hle

variable [Nontrivial E] [Fintype ι]

theorem recovery (d : Region Ω) (h : LabelData μ Ω γ p a b s)
    (hc : ContinuousOn γ (closure Ω \ range p))
    (Z : ∀ i, D.scale.Site (p i))
    (x : D.scale.graph) (hx : ∀ i, D.scale.evaluate (Z i) x = g i)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r > 0, ∃ y ∈ D.scale.fixed p g r, ‖x.val.2 - y.val.2‖^2 < δ := by
  obtain ⟨R,hR,z,hz⟩ := D.scale.fixed_exists d (D.collars h) g
  let w := x - z
  have hw (i : ι) : trace μ w.val.1 (p i) = 0 := by
    change D.scale.evaluate (Z i) (x-z) = 0
    rw [map_sub,hx,D.scale.fixed_label hR hz i,sub_self]
  have H := D.finite w
  have hw' : Weighted μ Ω γ w.val.1 (D.unpack w).2 :=
    ⟨graph_h1 H.1,D.base.mono (fun _ ht => zero_le_one.trans ht),H.2⟩
  have hcl := (trace_characterization d.isOpen d.bounded h D.measurable hc hw').mpr hw
  have hd : 0 < D.hi ^ 2 + 1 := by positivity
  obtain ⟨f,hf,h₀,hi,he⟩ := hcl _ (div_pos hδ hd)
  obtain ⟨v,hv,hv'⟩ := D.residual d.isOpen d.bounded w hf hi
  have hball (i : ι) : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t, dist t (p i) < r → f t = 0 := by
    obtain ⟨c,hc',ht⟩ := Metric.mem_nhds_iff.mp (h₀ i)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc')] with r hr
    exact fun t hdist => ht (mem_ball.mpr (hdist.trans hr))
  have hsmall : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < R :=
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR))
  obtain ⟨r,⟨hr,hr'⟩,hrf⟩ := (hsmall.and (Filter.eventually_all.mpr hball)).exists
  refine ⟨r,hr,x-v,?_,?_⟩
  · intro i
    filter_upwards [Lp.coeFn_sub x.val.1 v.val.1, hv, Lp.coeFn_sub x.val.1 z.val.1,hz i]
      with t h₁ h₂ h₃ h₄
    intro ht
    change (x.val.1 - v.val.1 : 𝓥) t = _
    change v.val.1 t = (x.val.1 - z.val.1 : 𝓥) t - f t at h₂
    rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,h₄ (ht.trans hr'),hrf i t ht]
    ring
  change ‖x.val.2 - (x.val.2 - v.val.2)‖^2 < δ
  rw [sub_sub_cancel]
  exact hv'.trans_lt ((lt_div_iff₀' hd).mp he)

end Densities

end NonLocalLib.Application.G8.Balls.Variational
