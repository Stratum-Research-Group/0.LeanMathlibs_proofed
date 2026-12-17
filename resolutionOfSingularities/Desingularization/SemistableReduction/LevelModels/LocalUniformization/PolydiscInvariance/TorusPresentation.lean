import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ScaledExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenamingVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isFractionSubalgebra_of_isLocalizationOf {A R : Subalgebra vk.integer K} (hl : IsLocalizationOf A R) (hR : IsFractionSubalgebra R) : IsFractionSubalgebra A := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hR x
  obtain ⟨a1, ha1, a2, ha2, hu2, rfl⟩ := hl.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hu3, rfl⟩ := hl.2 b hb
  have hb1' : b1 ≠ 0 := by rintro rfl; simp at hb0
  refine ⟨a1 * b2, A.mul_mem ha1 hb2, a2 * b1, A.mul_mem ha2 hb1, mul_ne_zero hu2.2.1 hb1', ?_⟩
  have := hu3.2.1
  field_simp

theorem isSeparablyGenerated_sum_elim_swap {ι κ : Type} {a : ι → K} {b : κ → K} (h : IsSeparablyGenerated vk (Sum.elim a b)) : IsSeparablyGenerated vk (Sum.elim b a) := by
  intro f
  have e : Set.range (Sum.elim b a) = Set.range (Sum.elim a b) := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm]
  rw [e]; exact h f

theorem dominates_map_of_hasCenter (i : K →ₐ[k] K') {A R : Subalgebra vk.integer K} {R₁ : Subalgebra vk.integer K'} {w : SeminormPoint vk K} {w' : SeminormPoint vk K'}
    (hres : ∀ f, w'.v (i f) = w.v f) (hc : w.HasCenter R) (hc' : w'.HasCenter R₁) (hloc : IsLocalizationOf A R)
    (hA : ∀ a ∈ A, i a ∈ R₁) : Dominates R₁ (R.map (i.restrictScalars vk.integer)) := by
  have hmem : ∀ g ∈ R, i g ∈ R₁ := by
    intro g hg
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 g hg
    have hb1 : w'.v (i b) = 1 := by rw [hres]; exact ExtensionFixing.toFun_eq_one_of_isUnitIn hc hbu
    have hbu' := ExtensionFixing.isUnitIn_of_toFun_eq_one hc' (hA b hb) hb1
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem (hA a ha) hbu'.2.2
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact hmem g hg
  · obtain ⟨hf1, hf2⟩ := hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf1
    have hgn : ¬ IsUnitIn R g := fun hu => hf2 ⟨hf1, by simpa using hu.2.1,
      by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨g⁻¹, hu.2.2, rfl⟩⟩
    have hlt : w.v g < 1 := (hc.2 g hg).2.2 hgn
    refine ⟨hmem g hg, fun hu => ?_⟩
    have h1 : w'.v (i g) = 1 := ExtensionFixing.toFun_eq_one_of_isUnitIn hc' hu
    rw [hres] at h1; linarith

@[reducible] noncomputable def torusPresentation (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) : LocalPresentation vk K' where
  N := 1
  τ := (exists_torus_isDeformationMap hPowerSeriesExtension hV).choose
  id0 := (exists_torus_isDeformationMap hPowerSeriesExtension hV).choose_spec.1
  T := 1
  ε := fun _ => true
  expansion_radius := by rw [map_one, map_one]
  lev := by
    obtain ⟨K₀, hK₀⟩ := hlev
    have hs := (exists_torus_isDeformationMap hPowerSeriesExtension hV).choose_spec
    refine ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV hs.1 hK₀ (fun f hf d => ?_) (fun a d => ?_)
    · have hm : i f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![u]) :=
        Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
      rw [hs.2.1]; exact ExtensionFixing.coeff_C_mem_subfield hm d
    · have hv : ![u] a ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range ![u]) :=
        Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
      rw [Matrix.cons_val_fin_one u _ a] at hv ⊢
      rw [hs.2.2]; exact ExtensionFixing.coeff_C_mul_one_add_X_mem_subfield hv _ d

theorem torusPresentation_expansion_apply (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) (f : K) :
    (torusPresentation hPowerSeriesExtension hlev hV).τ (i f) = C (i f) := (exists_torus_isDeformationMap hPowerSeriesExtension hV).choose_spec.2.1 f

theorem torusPresentation_expansion_variable (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) :
    (torusPresentation hPowerSeriesExtension hlev hV).τ u = C u * (1 + X 0) := (exists_torus_isDeformationMap hPowerSeriesExtension hV).choose_spec.2.2

theorem scalesByUnit_torusPresentation (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u]) :
    ScalesByUnit ((⊥ : Subalgebra vk.integer K') : Set K') (torusPresentation hPowerSeriesExtension hlev hV).τ u := by
  classical
  refine ⟨1 + X 0, fun d => ?_, by simp, torusPresentation_expansion_variable hPowerSeriesExtension hlev hV⟩
  rw [map_add, coeff_one, coeff_X]
  split_ifs with h1 h2 h2
  · subst h1; exact absurd h2.symm (Finsupp.single_ne_zero.2 one_ne_zero)
  · simp
  · simp
  · simp

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
