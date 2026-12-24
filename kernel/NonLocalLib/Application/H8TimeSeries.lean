module

public import NonLocalLib.Application.H8Series

/-!
# H8 · Absolute convergence and derivatives of the positive-time series

Stynes, O'Riordan and Gracia (2017), PDF pp. 5–6, (2.9b).
The Atlas revision states only the time estimate under explicit modal bounds.
-/

public section
namespace NonLocalLib.Application.H8Series
open Real Set Filter Topology
variable {u v w : ℕ → ℝ → ℝ} {C : ℕ → ℝ} {T α : ℝ}

-- claim: H8-t2-1@2
/-- Termwise differentiation twice at every interior time. Both series of
derivatives converge absolutely. The estimates concern the recorded modal
hypotheses and leave the spatial regularity problem separate. -/
theorem time_series (ha : α < 1) (hs : Summable C) (hc : ∀ n, 0 ≤ C n)
    (hu : ∀ t ∈ Ioo 0 T, Summable (fun n => u n t))
    (hd : ∀ n s, s ∈ Ioo 0 T → HasDerivAt (u n) (v n s) s)
    (hd' : ∀ n s, s ∈ Ioo 0 T → HasDerivAt (v n) (w n s) s)
    (hv : ∀ n s, s ∈ Ioo 0 T → ‖v n s‖ ≤ C n * (1+s^(α-1)))
    (hw : ∀ n s, s ∈ Ioo 0 T → ‖w n s‖ ≤ C n * (1+s^(α-2))) :
    ∀ t ∈ Ioo 0 T,
    Summable (fun n => |v n t|) ∧ Summable (fun n => |w n t|) ∧
    HasDerivAt (fun s => ∑' n, u n s) (∑' n, v n t) t ∧
    HasDerivAt (deriv (fun s => ∑' n, u n s)) (∑' n, w n t) t ∧
    |deriv (fun s => ∑' n, u n s) t| ≤ (∑' n, C n) * (1+t^(α-1)) ∧
    |deriv (deriv (fun s => ∑' n, u n s)) t| ≤ (∑' n, C n) * (1+t^(α-2)) := by
  intro t ht
  have h := fun s (h : s ∈ Ioo 0 T) => time_bounds ha h hs hc (hu s h) hd hd' hv hw
  obtain ⟨d,e,a,b⟩ := h t ht
  have eq : (deriv (fun s => ∑' n, u n s)) =ᶠ[𝓝 t] fun s => ∑' n, v n s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hst
    exact (h s hst).1.deriv
  have e' := e.congr_of_eventuallyEq eq
  refine ⟨?_,?_,d,e',?_,?_⟩
  · exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => hv n t ht)
      (hs.mul_right _)
  · exact Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => hw n t ht)
      (hs.mul_right _)
  · rwa [d.deriv,← Real.norm_eq_abs]
  · rwa [e'.deriv,← Real.norm_eq_abs]

#print axioms time_series

end NonLocalLib.Application.H8Series
