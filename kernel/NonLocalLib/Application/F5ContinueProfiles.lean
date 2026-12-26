module

public import NonLocalLib.Application.F5ContinueGrowth
public import NonLocalLib.Application.F5ContinueExtraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Extracting an actual graph from thin boundaries

The input Oscillation asks for a modulus only in the tail of the
sequence. This is the part requiring the translated Harnack argument.
No graph, uniform limit, growth bound or limiting direction is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open Set Filter Topology Metric
open NonLocalLib.Application.F5Density
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {s α : ℝ} {E : Set (Space n)} {e : Space n}
  {A : ℕ → Set (Space n)} {k : ℕ → ℕ} {v : ℕ → Space n} {u : Space n → ℝ}
local notation "X" => Space n

def Oscillation (A : ℕ → Set X) (v : ℕ → X) (α : ℝ) (k : ℕ → ℕ) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ j in atTop,
    ∀ x ∈ edge (A j), ∀ y ∈ edge (A j), ‖x‖ ≤ R → ‖y‖ ≤ R →
      dist (shadow (v j) x) (shadow (v j) y) < δ →
        dist (height (v j) α (k j) x) (height (v j) α (k j) y) < ε

def sample (E : Set X) (e x : X) :=
  if h : ∃ z ∈ edge E, shadow e z = shadow e x ∧ ‖z‖ ≤ ‖x‖+1 then h.choose else 0

def sampled (A : ℕ → Set X) (v : ℕ → X) (α : ℝ) (k : ℕ → ℕ) (j : ℕ) (x : X) :=
  height (v j) α (k j) (sample (A j) (v j) x)

theorem sample_spec {R : ℝ} (h : Covers E e R) {x : X} (hx : ‖x‖ ≤ R) :
    sample E e x ∈ edge E ∧ shadow e (sample E e x) = shadow e x ∧
      ‖sample E e x‖ ≤ ‖x‖+1 := by
  unfold sample
  rw [dite_eq_left (h x hx)]
  exact (h x hx).choose_spec

theorem sampled_modulus (ho : Oscillation A v α k)
    (hc : ∀ M > (0:ℝ), ∀ᶠ j in atTop, Covers (A j) (v j) M)
    (hv : ∀ j, ‖v j‖=1) : TailModulus (sampled A v α k) := by
  intro R hR ε hε
  obtain ⟨δ,hδ,hm⟩ := ho (R+1) (by positivity) ε hε
  refine ⟨min δ 1,⟨lt_min hδ zero_lt_one,min_le_right _ _⟩,?_⟩
  filter_upwards [hm,hc R hR] with j hj h
  intro x y hx hy hh
  obtain ⟨h₁,h₂,h₃⟩ := sample_spec h hx
  obtain ⟨h₄,h₅,h₆⟩ := sample_spec h hy
  apply hj _ h₁ _ h₄ (by linarith) (by linarith)
  rw [h₂,h₅]
  exact (shadow_diff (hv j) x y).trans_lt (lt_min_iff.mp hh).1

def Near (A : ℕ → Set X) (v : ℕ → X) (α : ℝ) (k : ℕ → ℕ) (u : X → ℝ) :=
  ∀ R > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ j in atTop,
    ∀ x ∈ edge (A j), ‖x‖ ≤ R →
      dist (height (v j) α (k j) x) (u (shadow (v j) x)) < ε

theorem near_of_sampled (ho : Oscillation A v α k)
    (hc : ∀ M > (0:ℝ), ∀ᶠ j in atTop, Covers (A j) (v j) M)
    (hv : ∀ j, ‖v j‖=1) (h : LocalLimit (sampled A v α k) u) :
    Near A v α k u := by
  intro R hR ε hε
  obtain ⟨δ,hδ,hm⟩ := ho (R+1) (by positivity) _ (half_pos hε)
  filter_upwards [hm,hc R hR,h R hR _ (half_pos hε)] with j hj hcov hlim
  intro x hx hr
  have hr' := (shadow_bound (hv j) x).trans hr
  obtain ⟨h₁,h₂,h₃⟩ := sample_spec hcov hr'
  have h₄ := hj x hx _ h₁ (by linarith) (by linarith)
    (by rw [h₂,shadow_fixed (perpendicular (hv j) x),dist_self]; exact hδ)
  exact (dist_triangle _ _ _).trans_lt
    ((add_lt_add h₄ (hlim _ hr')).trans_eq (add_halves ε))

theorem near_zero (h : Near A v α k u) (h₀ : ∀ j, (0:X) ∈ edge (A j)) :
    u 0 = 0 := by
  apply eq_of_dist_eq_zero
  by_contra hn
  obtain ⟨j,hj⟩ := (h 1 one_pos _ (lt_of_le_of_ne dist_nonneg (Ne.symm hn))).exists
  have ht := hj _ (h₀ j) (by simp)
  simp only [height,inner_zero_right,zero_div,shadow,zero_smul,sub_zero,dist_comm (0:ℝ)] at ht
  exact lt_irrefl _ ht

theorem limit_at (h : LocalLimit (sampled A v α k) u) (x : X) :
    Tendsto (fun j => sampled A v α k j x) atTop (𝓝 (u x)) := by
  exact Metric.tendsto_nhds.mpr fun ε hε =>
    (h (‖x‖+1) (by positivity) ε hε).mono fun j hj => hj _ (by linarith)

theorem horizontal (h : Near A v α k u) (hs : LocalLimit (sampled A v α k) u)
    (hc : ∀ M > (0:ℝ), ∀ᶠ j in atTop, Covers (A j) (v j) M)
    (hv : Tendsto v atTop (𝓝 e)) (hu : Continuous u) (x : X) :
    u x = u (shadow e x) := by
  have ht : Tendsto (fun j => shadow (v j) x) atTop (𝓝 (shadow e x)) := by
    exact tendsto_const_nhds.sub ((hv.inner tendsto_const_nhds).smul hv)
  have hlim := (limit_at hs x).dist ((hu.tendsto _).comp ht)
  refine eq_of_dist_eq_zero (tendsto_nhds_unique hlim (Metric.tendsto_nhds.mpr ?_))
  intro ε hε
  filter_upwards [hc (‖x‖+1) (by positivity), h (‖x‖+1) (by positivity) ε hε] with j hj hj'
  obtain ⟨h₁,h₂,h₃⟩ := sample_spec hj (x:=x) (by linarith)
  have hh := hj' _ h₁ h₃
  rw [h₂] at hh
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  exact hh

structure Profile (A : ℕ → Set X) (v : ℕ → X) (α : ℝ) (k : ℕ → ℕ) (e : X) (u : X → ℝ) : Prop where
  unit : ‖e‖=1
  axes : Tendsto v atTop (𝓝 e)
  continuous : Continuous u
  zero : u 0 = 0
  horizontal : ∀ x, u x = u (shadow e x)
  polynomial : Growth α u
  near : Near A v α k u
  limits : LocalLimit (sampled A v α k) u

variable [NeZero n]

theorem sampled_bound (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j)))
    (l : ℕ) (x : X) (hx : ‖x‖+1 < 2^l) :
    ∀ᶠ j in atTop, |sampled A v α k j x| ≤ (1+tilt α) * ((2:ℝ)^l)^(1+α) := by
  filter_upwards [bound_dyadic hs hs' ha hk hm hv l,
    lift_eventually hs hs' ha hk hm hv (2^l) (by positivity)] with j hj h
  obtain ⟨h₁,_,h₃⟩ := sample_spec h (x:=x) (by linarith)
  exact hj _ h₁ (h₃.trans_lt hx)

theorem graph_limit (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (hk : Tendsto k atTop atTop) (hm : ∀ j, Rescaled (A j) s α (k j))
    (hv : ∀ j, slab (A j) (v j) 1 (amplitude α (k j))) (ho : Oscillation A v α k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ e u, Profile (A ∘ φ) (v ∘ φ) α (k ∘ φ) e u := by
  have hc := lift_eventually hs hs' ha hk hm hv
  have hmod := sampled_modulus ho hc fun j => (hv j).1
  have hb : ∀ x, ∃ B, ∀ᶠ j in atTop, |sampled A v α k j x| ≤ B := by
    intro x
    obtain ⟨l,hl,_⟩ := choose_radius ‖x‖
    exact ⟨_,sampled_bound hs hs' ha hk hm hv l _ hl⟩
  obtain ⟨ψ,hψ,u,hu,hl⟩ := tail_compact hmod hb
  have hin (j : ℕ) : v (ψ j) ∈ sphere (0:X) 1 := by simpa [Metric.mem_sphere] using (hv (ψ j)).1
  obtain ⟨e,he,τ,hτ,ht⟩ := (isCompact_sphere (0:X) 1).tendsto_subseq hin
  let φ := ψ ∘ τ
  have hφ : StrictMono φ := hψ.comp hτ
  have ht' : Tendsto (v ∘ φ) atTop (𝓝 e) := ht
  have hl' : LocalLimit (sampled (A ∘ φ) (v ∘ φ) α (k ∘ φ)) u :=
    fun R hR ε hε => hτ.tendsto_atTop.eventually (hl R hR ε hε)
  have ho' : Oscillation (A ∘ φ) (v ∘ φ) α (k ∘ φ) := by
    intro R hR ε hε
    obtain ⟨δ,hδ,hh⟩ := ho R hR ε hε
    exact ⟨δ,hδ,hφ.tendsto_atTop.eventually hh⟩
  have hc' : ∀ M > (0:ℝ), ∀ᶠ j in atTop, Covers ((A ∘ φ) j) ((v ∘ φ) j) M :=
    fun M hM => hφ.tendsto_atTop.eventually (hc M hM)
  have hn := near_of_sampled ho' hc' (fun j => (hv (φ j)).1) hl'
  refine ⟨φ,hφ,e,u,by simpa [Metric.mem_sphere] using he,ht',hu,
    near_zero hn (fun j => (hm (φ j)).atZero), horizontal hn hl' hc' ht' hu,?_,hn,hl'⟩
  apply growth_of_dyadic ha
  intro l x hx
  exact le_of_tendsto (limit_at hl' x).abs
    (hφ.tendsto_atTop.eventually (sampled_bound hs hs' ha hk hm hv l x hx))

#print axioms graph_limit

end NonLocalLib.Application.F5.Blowup
