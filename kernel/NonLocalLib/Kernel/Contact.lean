module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.Compact

/-!
# A first-contact principle on a compact cylinder

Time continuity alone handles points where the nonlocal equation need
not be differentiated. A derivative test is used at the first contact.
The past inequality at every spatial point is available there.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Contact

open Set Filter Topology
variable {X : Type*} [TopologicalSpace X] {K : Set X} {T t : ℝ} {F : X → ℝ → ℝ}

def Earlier (K : Set X) (F : X → ℝ → ℝ) (t : ℝ) :=
  ∀ x ∈ K, ∀ s ∈ Ico 0 t, 0 < F x s

def At (K : Set X) (F : X → ℝ → ℝ) (x : X) (t : ℝ) :=
  F x t = 0 ∧ Earlier K F t ∧ ∀ y ∈ K, 0 ≤ F y t

theorem slope_nonpositive {f : ℝ → ℝ} {d : ℝ} (ht : 0 < t)
    (past : ∀ s ∈ Ico 0 t, 0 < f s) (now : f t = 0) (h : HasDerivAt f d t) :
    d ≤ 0 := by
  have lim := (hasDerivAt_iff_tendsto_slope.mp h).mono_left (nhdsLT_le_nhdsNE t)
  apply le_of_tendsto lim
  have left : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have pos : ∀ᶠ s in 𝓝[<] t, 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds ht)
  filter_upwards [pos,left] with s hs hst
  rw [slope_def_field,now,sub_zero]
  exact div_nonpos_of_nonneg_of_nonpos (past s ⟨hs.le,hst⟩).le (sub_nonpos.mpr hst.le)

theorem reaches {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0)
    (ht : 0 ≤ t) (h : f t ≤ 0) : ∃ s ∈ Icc 0 t, f s = 0 :=
  intermediate_value_Icc' ht hf.continuousOn (show (0:ℝ) ∈ Icc (f t) (f 0) from ⟨h,h0.le⟩)

theorem first (hk : IsCompact K) (hc : Continuous (Function.uncurry F))
    (initial : ∀ x ∈ K, 0 < F x 0)
    (loss : ∃ x ∈ K, ∃ t ∈ Icc 0 T, F x t ≤ 0) :
    ∃ x ∈ K, ∃ t ∈ Ioc 0 T, At K F x t := by
  have ct (x : X) : Continuous (F x) :=
    hc.comp (continuous_const.prodMk continuous_id)
  let Z := (K ×ˢ Icc 0 T) ∩ (Function.uncurry F) ⁻¹' {0}
  have compact : IsCompact Z :=
    (hk.prod isCompact_Icc).inter_right (isClosed_singleton.preimage hc)
  have ne : Z.Nonempty := by
    obtain ⟨x,hx,t,ht,hle⟩ := loss
    obtain ⟨s,hs,e⟩ := reaches (ct x) (initial x hx) ht.1 hle
    exact ⟨(x,s),⟨hx,hs.1,hs.2.trans ht.2⟩,e⟩
  obtain ⟨⟨x,t⟩,⟨⟨hx,ht⟩,he⟩,minimal⟩ := compact.exists_isMinOn ne continuous_snd.continuousOn
  change F x t = 0 at he
  change t ∈ Icc 0 T at ht
  have ht' : 0 < t := ht.1.lt_of_ne fun e => (initial x hx).ne' (e.symm ▸ he)
  have past : Earlier K F t := by
    intro y hy s hs
    by_contra! bad
    obtain ⟨r,hr,e⟩ := reaches (ct y) (initial y hy) hs.1 bad
    have mem : (y,r) ∈ Z := ⟨⟨hy,hr.1,hr.2.trans (hs.2.le.trans ht.2)⟩,e⟩
    exact (not_le_of_gt (hr.2.trans_lt hs.2)) (minimal mem)
  refine ⟨x,hx,t,⟨ht',ht.2⟩,he,past,?_⟩
  intro y hy
  apply ge_of_tendsto ((ct y).continuousAt.continuousWithinAt (s := Iio t))
  have left : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  have pos : ∀ᶠ s in 𝓝[<] t, 0 < s :=
    nhdsWithin_le_nhds (Ioi_mem_nhds ht')
  filter_upwards [pos,left] with s hs hst
  exact (past y hy s ⟨hs.le,hst⟩).le

theorem strict (hk : IsCompact K) (hc : Continuous (Function.uncurry F))
    (initial : ∀ x ∈ K, 0 < F x 0)
    (test : ∀ x ∈ K, ∀ t ∈ Ioc 0 T, At K F x t → ∃ d : ℝ, HasDerivAt (F x) d t ∧ 0 < d) :
    ∀ x ∈ K, ∀ t ∈ Icc 0 T, 0 < F x t := by
  intro y hy s hs
  by_contra! bad
  obtain ⟨x,hx,t,ht,h⟩ := first hk hc initial ⟨y,hy,s,hs,bad⟩
  obtain ⟨d,hd,hpos⟩ := test x hx t ht h
  exact hpos.not_ge (slope_nonpositive ht.1 (h.2.1 x hx) h.1 hd)

end NonLocalLib.Kernel.Contact
