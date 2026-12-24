module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Fatou bounds from local convergence

First take a sequence attaining the lower limit of the integral. Only then
pass to a subsequence converging almost everywhere. A box exhaustion allows
a different extraction on each box.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace NonLocalLib.Kernel.LocalFatou

variable {A : Type*} [MeasurableSpace A] {μ : Measure A}

/-- The subsequence attaining the lower limit need not be monotone. -/
theorem lower {F : ℕ → A → ℝ≥0∞} {G : A → ℝ≥0∞} (hm : ∀ n, Measurable (F n))
    (h : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => F (φ (ψ n)) x) atTop (𝓝 (G x))) :
    ∫⁻ x, G x ∂μ ≤ liminf (fun n => ∫⁻ x, F n x ∂μ) atTop := by
  obtain ⟨φ, ht, hφ⟩ := exists_seq_tendsto_liminf
    (f := atTop) (u := fun n => ∫⁻ x, F n x ∂μ)
  obtain ⟨ψ, hψ, hlim⟩ := h φ hφ
  have he : G =ᵐ[μ] fun x => liminf (fun n => F (φ (ψ n)) x) atTop :=
    hlim.mono fun _ hx => hx.liminf_eq.symm
  rw [lintegral_congr_ae he]
  exact (lintegral_liminf_le (μ := μ) (f := fun n => F (φ (ψ n)))
    (fun _ => hm _)).trans_eq (ht.comp hψ).liminf_eq

/-- A common upper bound on a nested cover gives a global upper bound. -/
theorem exhaust {S : ℕ → Set A} {f : A → ℝ≥0∞} {c : ℝ≥0∞}
    (hm : Measurable f) (hs : ∀ n, MeasurableSet (S n)) (hn : Monotone S)
    (hu : ⋃ n, S n = univ) (h : ∀ n, ∫⁻ x in S n, f x ∂μ ≤ c) :
    ∫⁻ x, f x ∂μ ≤ c := by
  have ht (x : A) : Tendsto (fun n => (S n).indicator f x) atTop (𝓝 (f x)) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ n, S n by rw [hu]; trivial)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop i] with j hj
    exact (indicator_of_mem (hn hj hi) f).symm
  have he : f =ᵐ[μ] fun x => liminf (fun n => (S n).indicator f x) atTop :=
    ae_of_all _ (fun x => (ht x).liminf_eq.symm)
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le (μ := μ) (f := fun n => (S n).indicator f)
    (fun n => hm.indicator (hs n))).trans ?_
  apply le_trans (b := liminf (fun _ : ℕ => c) atTop)
  · refine liminf_le_liminf ?_
    filter_upwards with n
    rw [lintegral_indicator (hs n)]
    exact h n
  · exact tendsto_const_nhds.liminf_eq.le

/-- Convergence of the restricted L¹ distance. -/
def L1On (μ : Measure A) (v : ℕ → A → ℝ) (u : A → ℝ) : Prop :=
  Tendsto (fun n => eLpNorm (v n - u) 1 μ) atTop (𝓝 0)

variable {v : ℕ → A → ℝ} {u : A → ℝ}

theorem L1On.extract (h : L1On μ v u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => v (φ (ψ n)) x) atTop (𝓝 (u x)) := by
  have hh : TendstoInMeasure μ (v ∘ φ) atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero (h.comp hφ)
  obtain ⟨ψ, hψ, he⟩ := hh.exists_seq_tendsto_ae
  exact ⟨ψ, hψ.tendsto_atTop, he⟩

/-- Potential energy with nonnegative real density, taking extended values. -/
def potential (μ : Measure A) (W : ℝ → ℝ) (u : A → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (W (u x)) ∂μ

theorem potential_lower {W : ℝ → ℝ} (hW : Continuous W)
    (hv : ∀ n, Measurable (v n)) (h : L1On μ v u) :
    potential μ W u ≤ liminf (fun n => potential μ W (v n)) atTop := by
  apply lower (F := fun n x => ENNReal.ofReal (W (v n x)))
    (fun n => (hW.measurable.comp (hv n)).ennreal_ofReal)
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := h.extract hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [he] with x hx
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (hW.continuousAt.tendsto.comp hx)

/-- The coefficient can encode the interior/exterior split and a singular kernel. -/
def density (k : A × A → ℝ) (u : A → ℝ) (p : A × A) : ℝ≥0∞ :=
  ENNReal.ofReal (k p * (u p.1 - u p.2) ^ 2)

def pairs (μ : Measure A) (k : A × A → ℝ) (u : A → ℝ) : ℝ≥0∞ :=
  ∫⁻ p, density k u p ∂(μ.prod μ)

variable {k : A × A → ℝ}

theorem density_measurable (hk : Measurable k) (hu : Measurable u) :
    Measurable (density k u) := by
  unfold density
  fun_prop

theorem pairs_lower (hk : Measurable k) (hv : ∀ n, Measurable (v n)) (h : L1On μ v u) :
    pairs μ k u ≤ liminf (fun n => pairs μ k (v n)) atTop := by
  apply lower (F := fun n => density k (v n)) (fun n => density_measurable hk (hv n))
  intro φ hφ
  obtain ⟨ψ, hψ, he⟩ := h.extract hφ
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with p hx hy
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (((hx.sub hy).pow 2).const_mul (k p))

/-- Pair interactions are lower semicontinuous for local L¹ convergence.
The limit and approximating functions need not be globally integrable. -/
theorem pairs_lower_local [SFinite μ] {S : ℕ → Set A} (hs : ∀ n, MeasurableSet (S n))
    (hn : Monotone S) (hall : ⋃ n, S n = univ) (hk : Measurable k)
    (hu : Measurable u) (hv : ∀ n, Measurable (v n))
    (h : ∀ i, L1On (μ.restrict (S i)) v u) :
    pairs μ k u ≤ liminf (fun n => pairs μ k (v n)) atTop := by
  apply exhaust (S := fun i => S i ×ˢ S i) (density_measurable hk hu)
    (fun i => (hs i).prod (hs i)) (fun _ _ he _ hp => ⟨hn he hp.1, hn he hp.2⟩)
    (by rw [iUnion_prod_of_monotone hn hn, hall, univ_prod_univ])
  intro i
  rw [← Measure.prod_restrict]
  refine (pairs_lower hk hv (h i)).trans (liminf_le_liminf ?_)
  filter_upwards with n
  unfold pairs
  rw [Measure.prod_restrict]
  exact setLIntegral_le_lintegral _ _

end NonLocalLib.Kernel.LocalFatou
