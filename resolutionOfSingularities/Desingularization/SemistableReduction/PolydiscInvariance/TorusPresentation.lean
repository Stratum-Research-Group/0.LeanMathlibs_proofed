import Desingularization.SemistableReduction.PolydiscInvariance.ScaledExtensionRescaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spansFractionField_of_isLocalizationOf {A R : Subalgebra k K} (hl : IsLocalizationOf A R) (hR : SpansFractionField R) : SpansFractionField A := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hR x
  obtain ⟨a1, ha1, a2, ha2, hu2, rfl⟩ := hl.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hu3, rfl⟩ := hl.2 b hb
  have hb1' : b1 ≠ 0 := by rintro rfl; simp at hb0
  refine ⟨a1 * b2, A.mul_mem ha1 hb2, a2 * b1, A.mul_mem ha2 hb1, mul_ne_zero hu2.2.1 hb1', ?_⟩
  have := hu3.2.1
  field_simp

theorem isSeparablyGenerated_sum_swap {ι κ : Type} {a : ι → K} {b : κ → K} (h : IsSeparablyGenerated k (Sum.elim a b)) : IsSeparablyGenerated k (Sum.elim b a) := by
  intro f
  have e : Set.range (Sum.elim b a) = Set.range (Sum.elim a b) := by
    rw [Set.Sum.elim_range, Set.Sum.elim_range, Set.union_comm]
  rw [e]; exact h f

theorem dominates_map_of_hasCenter (i : K →ₐ[k] K') {A R : Subalgebra k K} {R₁ : Subalgebra k K'} {w : Desingularization.LogRegularModels.SeminormPoint k K} {w' : Desingularization.LogRegularModels.SeminormPoint k K'}
    (hres : ∀ f, w'.v (i f) = w.v f) (hc : w.HasCenter R) (hc' : w'.HasCenter R₁) (hloc : IsLocalizationOf A R)
    (hA : ∀ a ∈ A, i a ∈ R₁) : Desingularization.LogRegularModels.Dominates R₁ (R.map i) := by
  have hmem : ∀ g ∈ R, i g ∈ R₁ := by
    intro g hg
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc.2 g hg
    have hb1 : w'.v (i b) = 1 := by rw [hres]; exact ExtendedPresentation.toFun_eq_one_of_isUnitIn hc hbu
    have hbu' := ExtendedPresentation.isUnitIn_of_toFun_eq_one hc' (hA b hb) hb1
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem (hA a ha) hbu'.2.2
  refine ⟨fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact hmem g hg
  · obtain ⟨hf1, hf2⟩ := hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf1
    have hgn : ¬ Desingularization.LogRegularModels.IsUnitIn R g := fun hu => hf2 ⟨hf1, by simpa using hu.2.1,
      by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨g⁻¹, hu.2.2, rfl⟩⟩
    have hlt : w.v g < 1 := (hc.2 g hg).2.2 hgn
    refine ⟨hmem g hg, fun hu => ?_⟩
    have := ExtendedPresentation.toFun_eq_one_of_isUnitIn hc' hu
    rw [hres] at this; linarith

@[reducible] noncomputable def torusPresentation (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) : LocalPresentation k K' where
  N := 1
  τ := (exists_isDeformation_torus hDeformationExtensionProperties hV).choose
  id0 := (exists_isDeformation_torus hDeformationExtensionProperties hV).choose_spec.1
  T := 1
  ε := fun _ => true
  expand_radius := by rw [map_one, map_one]

theorem torusPresentation_expand_algHom (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) (f : K) :
    (torusPresentation hDeformationExtensionProperties hV).τ (i f) = C (i f) := (exists_isDeformation_torus hDeformationExtensionProperties hV).choose_spec.2.1 f

theorem torusPresentation_expand_var (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) :
    (torusPresentation hDeformationExtensionProperties hV).τ u = C u * (1 + X 0) := (exists_isDeformation_torus hDeformationExtensionProperties hV).choose_spec.2.2

theorem torusPresentation_mapsToUnitMultiple (hDeformationExtensionProperties : DeformationExtensionProperties k) {i : K →ₐ[k] K'} {u : K'} (hV : IsPureTranscendentalExtension i ![u]) :
    MapsToUnitMultiple ((⊥ : Subalgebra k K') : Set K') (torusPresentation hDeformationExtensionProperties hV).τ u := by
  classical
  refine ⟨1 + X 0, fun d => ?_, by simp, torusPresentation_expand_var hDeformationExtensionProperties hV⟩
  rw [map_add, coeff_one, coeff_X]
  split_ifs with h1 h2 h2
  · subst h1; exact absurd h2.symm (Finsupp.single_ne_zero.2 one_ne_zero)
  · simp
  · simp
  · simp

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
