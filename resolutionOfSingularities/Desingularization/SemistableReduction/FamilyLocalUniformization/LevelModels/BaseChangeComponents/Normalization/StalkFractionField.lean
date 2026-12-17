import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.NormalStalks
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField S k K)

theorem exists_mul_germ_eq_germ {W : S.Opens} (hW : IsAffineOpen W) {x : S} (hx : x ∈ W) (a : S.presheaf.stalk x) :
    ∃ b t : Γ(S, W), IsUnit ((S.presheaf.germ W x hx).hom t) ∧
      a * (S.presheaf.germ W x hx).hom t = (S.presheaf.germ W x hx).hom b := by
  let _ : Algebra Γ(S, W) (S.presheaf.stalk x) := (S.presheaf.germ W x hx).hom.toAlgebra
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨⟨b, t⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (hW.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl a
  refine ⟨b, t, IsLocalization.map_units (S.presheaf.stalk x) t, ?_⟩
  exact IsLocalization.mk'_spec (S.presheaf.stalk x) b t

theorem spansFractionField_stalkSubalgebra (x : S) : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (M.stalkSubalgebra x) := by
  intro y
  obtain ⟨z, rfl⟩ := M.bij.2 y
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := S.presheaf.stalk x) z
  have hb0 : algebraMap (S.presheaf.stalk x) S.functionField b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  have e : ∀ c : S.presheaf.stalk x,
      M.φ (algebraMap (S.presheaf.stalk x) S.functionField c) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x c := fun _ => rfl
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x a, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_mem_stalkSubalgebra M a, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom M x b, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.stalkHom_mem_stalkSubalgebra M b, ?_, ?_⟩
  · rw [← e]
    exact fun h => hb0 (M.bij.1 (h.trans (map_zero M.φ).symm))
  · rw [map_div₀, e, e]

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel
