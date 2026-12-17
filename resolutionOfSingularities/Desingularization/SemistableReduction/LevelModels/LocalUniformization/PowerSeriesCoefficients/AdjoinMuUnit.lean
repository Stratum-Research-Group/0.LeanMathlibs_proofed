import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedAdjoinUnit
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma apply_mem_adjoinMuUnit {i : K →ₐ[k] K'} {C : Subalgebra vk.integer K} {μ u : K'} {x : K} (hx : x ∈ C) : i x ∈ adjoinMuUnit i C μ u :=
  Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)

lemma isFractionSubalgebra_adjoinMuUnit {i : K →ₐ[k] K'} {C : Subalgebra vk.integer K}
    (hCfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b) {μ : K'}
    (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (u : K') : IsFractionSubalgebra (adjoinMuUnit i C μ u) := by
  intro x
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.fractionIntermediateField (adjoinMuUnit i C μ u) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | hy)
    · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hCfrac z
      exact ⟨i a, apply_mem_adjoinMuUnit ha, i b, apply_mem_adjoinMuUnit hb, (map_ne_zero i).mpr hb0, map_div₀ i a b⟩
    · rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact ⟨μ, Algebra.subset_adjoin (Or.inr (Or.inl rfl)), 1, Subalgebra.one_mem _, one_ne_zero, (div_one _).symm⟩
  exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.mem_fractionIntermediateField_iff.1 (hle (by rw [hgen]; trivial))

lemma mem_component_of_hasWeight {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading vk K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {x : K'} (e : ℤ) (h : HasWeight i μ e x) :
    x ∈ G.pc (fun _ => e) := by
  rw [← SetLike.mem_coe, hGpc]; exact h

lemma isWeightInvariant_of_isHomogeneousSubalgebra {i : K →ₐ[k] K'} {μ : K'} (G : TorusGrading vk K' 1)
    (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x}) {E : Subalgebra vk.integer K'} (hE : G.IsHomogeneousSubalgebra E) :
    IsWeightInvariant i μ E := by
  intro f hf
  have h := hE hf
  refine Submodule.iSup_induction _ (motive := fun x => x ∈ Submodule.span vk.integer {g | g ∈ E ∧ IsWeightHomogeneous i μ g})
    h ?_ (zero_mem _) (fun x y hx hy => add_mem hx hy)
  intro l x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
  apply Submodule.subset_span
  refine ⟨h2, l 0, ?_⟩
  have h1' : x ∈ (G.pc l : Set K') := h1
  rw [hGpc l] at h1'
  exact h1'

lemma isHomogeneousSubalgebra_bot {j : ℕ} (G : TorusGrading vk K' j) : G.IsHomogeneousSubalgebra (⊥ : Subalgebra vk.integer K') := by
  intro x hx
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
  · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
  · exact (⊥ : Subalgebra vk.integer K').algebraMap_mem c

lemma isHomogeneousSubalgebra_adjoin (hGrad : GradedSubalgebraProperties vk) {j : ℕ} (G : TorusGrading vk K' j) {S : Set K'} (hS : ∀ f ∈ S, IsHomogeneous G f) :
    G.IsHomogeneousSubalgebra (Algebra.adjoin vk.integer S) := by
  have h := hGrad.adjoin (isHomogeneousSubalgebra_bot G) hS
  have he : Algebra.adjoin vk.integer (((⊥ : Subalgebra vk.integer K') : Set K') ∪ S) = Algebra.adjoin vk.integer S := by
    apply le_antisymm
    · exact Algebra.adjoin_le (Set.union_subset (fun x hx => (bot_le : (⊥ : Subalgebra vk.integer K') ≤ _) hx)
        Algebra.subset_adjoin)
    · exact Algebra.adjoin_mono Set.subset_union_right
  rwa [he] at h

lemma isAffineChart_normalizedAdjoinUnit (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) (hNI : NormalizationGradingInvariant vk) (hGrad : GradedSubalgebraProperties vk) {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading vk K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra vk.integer K} (hC : GlobalPrincipalization.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    GlobalPrincipalization.IsAffineChart (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ G.IsHomogeneousSubalgebra (normalizedAdjoinUnit i C (μ ^ M * i c)) ∧ IsUnitIn (normalizedAdjoinUnit i C (μ ^ M * i c)) (μ ^ M * i c) := by
  have hμ : μ ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hu0 : μ ^ M * i c ≠ 0 := mul_ne_zero (pow_ne_zero _ hμ) ((map_ne_zero i).mpr hc)
  have hfg := adjoinMuUnit_fg (i := i) hC.1 μ (μ ^ M * i c)
  have hfr := isFractionSubalgebra_adjoinMuUnit (i := i) hC.2.1 hgen (μ ^ M * i c)
  have hinv : G.IsHomogeneousSubalgebra (adjoinMuUnit i C μ (μ ^ M * i c)) := by
    apply isHomogeneousSubalgebra_adjoin hGrad
    rintro x (⟨y, -, rfl⟩ | rfl | rfl | rfl)
    · exact ⟨_, mem_component_of_hasWeight G hGpc 0 ⟨y, by rw [zpow_zero, mul_one]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc 1 ⟨1, by rw [map_one, zpow_one, one_mul]⟩⟩
    · exact ⟨_, mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩⟩
    · exact ⟨_, G.inv _ _ (mem_component_of_hasWeight G hGpc (M : ℤ) ⟨c, by rw [zpow_natCast, mul_comm]⟩)⟩
  rw [normalizedAdjoinUnit_eq_normalization hB hM hc hcinv]
  refine ⟨(hNF hfg hfr).1, hNI hinv hfg hfr, ?_, hu0, ?_⟩
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl))))
  · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
end

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma comap_normalizedAdjoinUnit_eq_and_comap_mem_spec (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) (hNI : NormalizationGradingInvariant vk) (hGrad : GradedSubalgebraProperties vk) (hGL : InvariantChartComapIsChart vk)
    {i : K →ₐ[k] K'} {μ : K'}
    (ht : Transcendental i.fieldRange μ) (hgen : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    {M : ℕ} (hM : 0 < M) (G : TorusGrading vk K' 1) (hGpc : ∀ l, (G.pc l : Set K') = {x | HasWeight i μ (l 0) x})
    {C : Subalgebra vk.integer K} (hC : GlobalPrincipalization.IsAffineChart C) {c : K} (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    (normalizedAdjoinUnit i C (μ ^ M * i c)).comap (i.restrictScalars vk.integer) = C ∧ ∀ P ∈ spec (normalizedAdjoinUnit i C (μ ^ M * i c)), P.comap (i.restrictScalars vk.integer) ∈ spec C := by
  obtain ⟨hch, hinv, hu⟩ := isAffineChart_normalizedAdjoinUnit hB hNF hNI hGrad ht hgen hM G hGpc hC hc hcinv
  obtain ⟨-, -, h3, h4⟩ := hGL K K' i μ (normalizedAdjoinUnit i C (μ ^ M * i c)) M c ht hgen hM hch (isWeightInvariant_of_isHomogeneousSubalgebra G hGpc hinv) hu
  have hcm : (normalizedAdjoinUnit i C (μ ^ M * i c)).comap (i.restrictScalars vk.integer) = C := by
    have := h4 C
    rw [normalization_eq_self hB hC.2.2] at this
    exact this
  refine ⟨hcm, fun P hP => ?_⟩
  have := h3 P hP
  rwa [hcm] at this
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedAdjoinedUnits
