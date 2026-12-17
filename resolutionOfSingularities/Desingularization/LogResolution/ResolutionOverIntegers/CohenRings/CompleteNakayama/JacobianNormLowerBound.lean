import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TeichmullerRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.SectionApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SchwarzLemmaConstNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open NNReal

theorem TeichmullerMonomialUnits.le_biSup_of_mem {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) (f₀ : ι) (h0 : f₀ ∈ T) :
    (g f₀ : ℝ) ≤ ⨆ f ∈ T, (g f : ℝ) := by
  classical
  have e : ∀ f, (⨆ (_ : f ∈ T), (g f : ℝ)) = if f ∈ T then (g f : ℝ) else 0 := by
    intro f
    split_ifs with hf
    · have : Nonempty (f ∈ T) := ⟨hf⟩
      exact ciSup_const
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      exact Real.iSup_of_isEmpty _
  simp_rw [e]
  have hb : ∀ f, (if f ∈ T then (g f : ℝ) else 0) ≤ ∑ f' ∈ T, (g f' : ℝ) := by
    intro f
    split_ifs with hf
    · exact Finset.single_le_sum (f := fun f' => (g f' : ℝ)) (fun _ _ => by positivity) hf
    · exact Finset.sum_nonneg fun _ _ => by positivity
  refine le_trans (le_of_eq ?_) (le_ciSup (f := fun f => if f ∈ T then (g f : ℝ) else 0)
    ⟨∑ f' ∈ T, (g f' : ℝ), ?_⟩ f₀)
  · simp [h0]
  · rintro y ⟨f, rfl⟩
    exact hb f

theorem TeichmullerMonomialUnits.eq_zero_of_forall_le_pow_of_lt_one {x r : ℝ≥0} (hr : r < 1) (h : ∀ N : ℕ, x ≤ r ^ N) :
    x = 0 := by
  by_contra hx
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 hx) hr
  exact absurd (h N) (not_le.2 hN)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
