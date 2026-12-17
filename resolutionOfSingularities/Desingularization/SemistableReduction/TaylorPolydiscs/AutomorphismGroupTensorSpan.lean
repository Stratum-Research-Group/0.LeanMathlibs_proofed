import Desingularization.SemistableReduction.TaylorPolydiscs.TaylorSumSupNorm
open scoped NNReal Cardinal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

lemma isIsometric_of_mem_automorphismGroup {k Q : Type u} [Field k] [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (g : Q ≃ₐ[k] Q) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric g := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · have h := hg x hx
    have e : g x = x + (g x - x) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

section
variable {k L P Q : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [Algebra k P]
  [NormedField Q] [Algebra k Q] {m : ℕ}

lemma map_smul_mvPowerSeries (i : P →+* Q) (c : P) (f : MvPowerSeries (Fin m) P) :
    map i (c • f) = i c • map i f := by
  ext I
  simp [coeff_map, coeff_smul]

lemma map_mem_tensorSpan (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P)
    (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q) (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h))
    {z : MvPowerSeries (Fin m) P} (hz : z ∈ tensorSpan Ψ) : map (i : P →+* Q) z ∈ tensorSpan Ψ' := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    rw [← hΨ']
    exact Submodule.subset_span ⟨h, rfl⟩
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [map_smul_mvPowerSeries]
    exact Submodule.smul_mem _ _ hx

lemma C_mem_tensorSpan (Ψ : L →ₐ[k] MvPowerSeries (Fin m) P) (a : P) : (C a : MvPowerSeries (Fin m) P) ∈ tensorSpan Ψ := by
  have : (C a : MvPowerSeries (Fin m) P) = a • Ψ 1 := by
    rw [map_one]
    ext I
    simp [coeff_C, coeff_one, coeff_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

variable [IsUltrametricDist P]

lemma supNorm_sub_C_lt_norm {B : IntermediateField k L} {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (hctr : IsContractivePolydiscMap B η Ψ) (hAtt : SupNormAttained Ψ) (hCC : NormCoeffLtNormBase η Ψ) {h : L} (hh : h ≠ 0) :
    Desingularization.NonarchimedeanAnalysis.supNorm (Ψ h - C (η h)) < ‖η h‖ := by
  classical
  have hη : η h ≠ 0 := by
    intro h0
    apply hh
    exact (η : L →+* P).injective (by rw [map_zero]; exact h0)
  have hmem : Ψ h - C (η h) ∈ tensorSpan Ψ := sub_mem (Submodule.subset_span ⟨h, rfl⟩) (C_mem_tensorSpan Ψ _)
  obtain ⟨I, hI⟩ := hAtt _ hmem
  rw [← hI]
  by_cases hI0 : I = 0
  · subst hI0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, hctr.const, coeff_zero_C, sub_self, norm_zero]
    exact norm_pos_iff.2 hη
  · rw [map_sub, coeff_C, if_neg hI0, sub_zero]
    exact hCC h hh I hI0

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
