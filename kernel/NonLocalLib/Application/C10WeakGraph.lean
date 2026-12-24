module

public import NonLocalLib.Application.C10
public import NonLocalLib.Application.C10StrictSobolev
public import NonLocalLib.Application.C10SobolevApproximation
public import NonLocalLib.Application.C10JumpApproximation
public import NonLocalLib.Kernel.LocalFatou
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Translation NonLocalLib.Kernel.Fractional Metric
open scoped RealInnerProductSpace ContDiff NNReal

noncomputable section

namespace NonLocalLib.Application.C10

open scoped FourierTransform Real

namespace Inversion

variable {n : ℕ} {s t : ℝ}

open Derivative NonLocalLib.Kernel.LocalFatou

abbrev VOne (n : ℕ) (E : Type) [NormedAddCommGroup E] := Lp E 1 (volume : Measure (Space n))
abbrev Bundle (n : ℕ) := VOne n ℝ × VOne n (Space n)

def weakGraph (s : ℝ) (n : ℕ) : Set (Bundle n) := {z | represents s z.1 volume z.2}

variable {E : Type} [NormedAddCommGroup E]

theorem oneInt (x : VOne n E) : Integrable (⇑x) :=
  memLp_one_iff_integrable.mp (Lp.memLp x)

def pack (f : Space n → E) (hf : Integrable f) : VOne n E :=
  (memLp_one_iff_integrable.mpr hf).toLp f

theorem packCoe {f : Space n → E} (hf : Integrable f) : ⇑(pack f hf) =ᵐ[volume] f :=
  (memLp_one_iff_integrable.mpr hf).coeFn_toLp

theorem packNorm {f : Space n → E} (hf : Integrable f) :
    ‖pack f hf‖ = ∫ x, ‖f x‖ := by
  rw [Lp.norm_def,eLpNorm_congr_ae (packCoe hf),eLpNorm_one_eq_lintegral_eNorm hf.1,
    integral_norm_eq_lintegral_eNorm hf.1]

theorem distOne (x y : VOne n E) : dist x y = ∫ z, ‖x z-y z‖ := by
  rw [Lp.dist_def,eLpNorm_one_eq_lintegral_eNorm ((oneInt x).sub (oneInt y)).1]
  exact (integral_norm_eq_lintegral_eNorm ((oneInt x).sub (oneInt y)).1).symm

theorem innerTest {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) {g : Space n → Space n} (hg : Integrable g) :
    Integrable (fun x => ⟪φ x,g x⟫) := by
  refine hg.mono (hd.continuous.aestronglyMeasurable.inner hg.1) ?_
  filter_upwards with x
  exact (norm_inner_le_norm (𝕜:=ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb x))

theorem innerLimit {φ : Space n → Space n} (hd : ContDiff ℝ ∞ φ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) {u : ℕ → VOne n (Space n)} {v : VOne n (Space n)}
    (ht : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun i => ∫ x, ⟪φ x,u i x⟫) atTop (𝓝 (∫ x, ⟪φ x,v x⟫)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) (tendsto_iff_dist_tendsto_zero.mp ht)
  have hu := innerTest hd hb (oneInt (u i))
  have hv := innerTest hd hb (oneInt v)
  rw [← integral_sub hu hv,distOne]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hu.sub hv).norm
    ((oneInt (u i)).sub (oneInt v)).norm ?_)
  intro x
  simp only [← inner_sub_right]
  exact (norm_inner_le_norm (𝕜:=ℝ) _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb x))

/-- The graph of the L¹ weak fractional gradient is closed in L¹ × L¹,
including for tests whose nonlocal divergences have noncompact tails. -/
theorem closedGraph [NeZero n] (hs : 0 < s) (hs' : s < 1) :
    IsClosed (weakGraph s n) := by
  apply IsSeqClosed.isClosed
  intro u v hu ht
  refine ⟨oneInt v.2,unrestricted ?_⟩
  intro φ hd hc hb
  have ht₁ : Tendsto (fun i => (u i).1) atTop (𝓝 v.1) := continuous_fst.continuousAt.tendsto.comp ht
  have ht₂ : Tendsto (fun i => (u i).2) atTop (𝓝 v.2) := continuous_snd.continuousAt.tendsto.comp ht
  have h₁ := tendsto_iff_dist_tendsto_zero.mp ht₁
  simp only [distOne] at h₁
  have h₂ := testConvergence hs hs' hd hc hb (oneInt v.1) (fun i => oneInt (u i).1) h₁
  have h₃ := (innerLimit hd hb ht₂).neg
  refine tendsto_nhds_unique h₂ (h₃.congr' ?_)
  filter_upwards with i
  exact ((hu i).2 φ hd hc).symm

#print axioms closedGraph

def energy (s : ℝ) (f : VOne n ℝ) : ENNReal :=
  ∫⁻ p, ‖jump s (⇑f) p‖ₑ ∂pairVolume n

theorem jumpMeas (s : ℝ) (u : VOne n ℝ) : Measurable (jump s (⇑u)) := by
  have hm := (Lp.stronglyMeasurable u).measurable
  unfold jump weight
  fun_prop

theorem finiteEnergy (s : ℝ) (u : VOne n ℝ) :
    energy s u < ⊤ ↔ Integrable (jump s (⇑u)) (pairVolume n) :=
  ⟨fun h => ⟨(jumpMeas s u).aestronglyMeasurable,h⟩,fun h => h.2⟩

/-- Closed sublevel sets hold on the ambient scalar L¹ space. This
will let us pass to the limit even when the gradients converge only
as measures and leave their L¹ graph. -/
theorem energyClosed (s : ℝ) (k : ENNReal) :
    IsClosed {u : VOne n ℝ | energy s u ≤ k} := by
  apply IsSeqClosed.isClosed
  intro u v hu ht
  have h : L1On volume (fun i => ⇑(u i)) (⇑v) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fi:=atTop) u v (Lp.memLp v)).mp (by simpa using ht)
  show energy s v ≤ k
  refine le_trans (b:=liminf (fun i => energy s (u i)) atTop) ?_
    ?_
  rotate_left
  ·
    apply le_trans (b := liminf (fun _ : ℕ => k) atTop)
    · refine liminf_le_liminf ?_
      exact Eventually.of_forall hu
    exact tendsto_const_nhds.liminf_eq.le
  apply lower (F:=fun i p => ‖jump s (⇑(u i)) p‖ₑ) (fun i => (jumpMeas _ _).eNorm)
  intro φ hφ
  obtain ⟨ψ,hψ,he⟩ := h.extract hφ
  refine ⟨ψ,hψ,?_⟩
  have h₀ := (Measure.quasiMeasurePreserving_fst (ν:= (volume : Measure (Space n)))).ae he
  have h₁ := (measurePreserving_add_prod volume volume).quasiMeasurePreserving.ae h₀
  filter_upwards [h₀,h₁] with p hx hy
  exact (((hy.sub hx).abs.mul_const (weight s p.2))).eNorm

#print axioms energyClosed

theorem graphCongr {f : Space n → ℝ} {g : Space n → Space n}
    {z : Bundle n} (h : represents s f volume g)
    (he : ⇑z.1 =ᵐ[volume] f) (he' : ⇑z.2 =ᵐ[volume] g) :
    z ∈ weakGraph s n := by
  refine ⟨oneInt z.2,?_⟩
  intro φ hd hc
  refine (integral_congr_ae (f:=fun x => z.1 x * div s φ x)
    (g:=fun x => f x * div s φ x) ?_).trans
    ((h.2 φ hd hc).trans (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [he] with x hx
    rw [hx]
  · filter_upwards [he'] with x hx
    rw [hx]

theorem graphPack {f : Space n → ℝ} {g : Space n → Space n}
    (hf : Integrable f) (h : represents s f volume g) :
    (pack f hf,pack g h.1) ∈ weakGraph s n :=
  graphCongr h (packCoe hf) (packCoe h.1)

theorem graphLinear [NeZero n] (hs : 0 < s) (hs' : s < 1)
    {x y : Bundle n} (hx : x ∈ weakGraph s n) (hy : y ∈ weakGraph s n) (a b : ℝ) :
    a • x + b • y ∈ weakGraph s n := by
  have he {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u v : VOne n F) :
      ⇑(a • u + b • v) =ᵐ[volume] a • ⇑u + b • ⇑v := by
    exact (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul _ _).add (Lp.coeFn_smul _ _))
  apply graphCongr _ (he x.1 y.1) (he x.2 y.2)
  refine ⟨((oneInt x.2).smul _).add ((oneInt y.2).smul _),unrestricted ?_⟩
  intro φ hd hc hb
  obtain ⟨_,_,hi⟩ := testControl hs hs' hd hc hb
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,inner_add_right,
    real_inner_smul_right]
  rw [integral_add ((hi _ (oneInt x.1)).const_mul a) ((hi _ (oneInt y.1)).const_mul b),
    integral_add ((innerTest hd hb (oneInt x.2)).const_mul a)
      ((innerTest hd hb (oneInt y.2)).const_mul b),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,hx.2 φ hd hc,hy.2 φ hd hc]
  ring

#print axioms graphLinear

end Inversion

end NonLocalLib.Application.C10
