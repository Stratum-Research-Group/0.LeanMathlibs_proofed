import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal

section
variable {Q Q' : Type u} [NormedField Q] [IsUltrametricDist Q] [NormedField Q'] [IsUltrametricDist Q']

lemma mk_normResidueField_le_of_norm_map_eq (f : Q →+* Q') (hf : ∀ x, ‖f x‖ = ‖x‖) :
    Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q') := by
  let g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q' :=
    (f.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q).subtype).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') fun x => by
      rw [RingHom.comp_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers, hf]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 x.2
  have : IsLocalHom g := ⟨fun a ha => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff] at ha ⊢
    have hga : ((g a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q') : Q') = f a := rfl
    rwa [hga, hf] at ha⟩
  exact Cardinal.mk_le_of_injective (IsLocalRing.ResidueField.map g).injective
end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : Desingularization.LogResolution.DeckTransformations.QuotientKind}

lemma norm_baseFieldInclusion (Y : Desingularization.LogResolution.DeckTransformations.DescentLevel p η t j hj κ) (c : Y.P₀) : ‖Y.i₀ c‖ = ‖c‖ := by
  rw [← Y.ξ_C, Y.ξ_iso]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C c

lemma cardLtResidueField_range (Y : Desingularization.LogResolution.DeckTransformations.DescentLevel p η t j hj κ) : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := by
  have hR : Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Y.P₀) ≤ Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    mk_normResidueField_le_of_norm_map_eq (Y.i₀ : Y.P₀ →+* P) (norm_baseFieldInclusion Y)
  have e1 : Cardinal.mk (Set.range η) = Cardinal.mk (Set.range Y.ι₀) := by
    rw [Cardinal.mk_range_eq (η : K → P) η.toRingHom.injective,
      Cardinal.mk_range_eq (Y.ι₀ : K → Y.P₀) Y.ι₀.toRingHom.injective]
  obtain ⟨h1, h2⟩ := Y.small₀
  exact ⟨e1 ▸ lt_of_lt_of_le h1 hR, lt_of_lt_of_le h2 hR⟩

end Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal
