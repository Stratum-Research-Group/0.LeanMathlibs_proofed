import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.ExtensionStructure
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BestApproximation Cardinal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def residueField (K' : Subfield P) : Subfield (residue P) where
  carrier := {z | ∃ x ∈ K', ‖x‖ ≤ 1 ∧ residueElement x = z}
  zero_mem' := ⟨0, K'.zero_mem, by simp, reduction_zero⟩
  one_mem' := ⟨1, K'.one_mem, by simp, reduction_one⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, K'.add_mem hx hy, (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx1 hy1),
      reduction_add hx1 hy1⟩
  neg_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact ⟨-x, K'.neg_mem hx, by rwa [norm_neg], reduction_neg hx1⟩
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, K'.mul_mem hx hy, by rw [norm_mul]; nlinarith [norm_nonneg x, norm_nonneg y],
      reduction_mul hx1 hy1⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h0 : residueElement x = 0
    · rw [h0, _root_.inv_zero]; exact ⟨0, K'.zero_mem, by simp, reduction_zero⟩
    · have hn : ‖x‖ = 1 := (reduction_ne_zero_iff hx1).1 h0
      have hx0 : x ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
      have hi1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hn, inv_one]
      refine ⟨x⁻¹, K'.inv_mem hx, hi1, ?_⟩
      have := reduction_mul hx1 hi1
      rw [mul_inv_cancel₀ hx0, reduction_one] at this
      exact (eq_inv_of_mul_eq_one_right this.symm)

lemma mem_residue {K' : Subfield P} {z : residue P} : z ∈ residueField K' ↔ ∃ x ∈ K', ‖x‖ ≤ 1 ∧ residueElement x = z := Iff.rfl

end

namespace ExtensionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  {S : ExtensionData k P η M m}

lemma orthogonal_of_linearIndependent {d : ℕ} (z : Fin d → S.Representation) (hz1 : ∀ i, ‖(z i).coordinate‖ ≤ 1)
    (hli : LinearIndependent (residueField S.K') (fun i => residueElement (z i).coordinate)) :
    IsOrthogonal S.K' (fun i => (z i).coordinate) := by
  classical
  refine ⟨hz1, fun c hc i => ?_⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) ⟨i, Finset.mem_univ _⟩
  by_cases h0 : ‖c i₀‖ = 0
  · exact ((hmax i (Finset.mem_univ _)).trans h0.le).trans (norm_nonneg _)
  have hpos : 0 < ‖c i₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  obtain ⟨lam, hlam, hlamn⟩ := S.hval (1 / ‖c i₀‖) (by positivity)
  set c' := fun i => lam * c i with hc'
  have hc'1 : ∀ i, ‖c' i‖ ≤ 1 := fun i => by
    simp only [c', norm_mul, hlamn]
    rw [div_mul_eq_mul_div, one_mul, div_le_one hpos]; exact hmax i (Finset.mem_univ _)
  have hc'i₀ : ‖c' i₀‖ = 1 := by simp only [c', norm_mul, hlamn]; field_simp
  have hge : 1 ≤ ‖∑ i, c' i * (z i).coordinate‖ := by
    by_contra hlt
    push Not at hlt
    have hr : ∑ i, residueElement (c' i) * residueElement (z i).coordinate = 0 := by
      rw [← reduction_eq_zero_of_norm_lt hlt, reduction_sum _ _ fun i _ => by
        rw [norm_mul]; nlinarith [hc'1 i, hz1 i, norm_nonneg (c' i), norm_nonneg (z i).coordinate]]
      exact Finset.sum_congr rfl fun i _ => (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators.reduction_mul (hc'1 i) (hz1 i)).symm
    have hκ : ∀ i, residueElement (c' i) ∈ residueField S.K' := fun i => ⟨c' i, S.K'.mul_mem hlam (hc i), hc'1 i, rfl⟩
    have := Fintype.linearIndependent_iff.1 hli (fun i => ⟨residueElement (c' i), hκ i⟩) hr i₀
    have h2 : residueElement (c' i₀) = 0 := congrArg Subtype.val this
    exact (reduction_ne_zero_iff (hc'1 i₀)).2 hc'i₀ h2
  have hsum : ∑ i, c' i * (z i).coordinate = lam * ∑ i, c i * (z i).coordinate := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [c']; ring
  rw [hsum, norm_mul, hlamn] at hge
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos, one_mul] at hge
  exact (hmax i (Finset.mem_univ _)).trans hge

variable [CompleteSpace P] {A : Subfield P} (hA : S.Smallness A)
include hA

lemma supNorm_lt_one {f : MvPowerSeries (Fin m) P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) :
    supNorm f < 1 := by
  by_cases hf0 : f = 0
  · rw [hf0, supNorm_zero]; exact one_pos
  obtain ⟨I, hI⟩ := exists_norm_eq_supNorm hf hf0
  rw [← hI]; exact h I

end ExtensionData

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ExtensionGenerators
