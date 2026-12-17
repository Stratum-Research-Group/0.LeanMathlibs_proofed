import Desingularization.LogResolution.ContractionFlows.ConstantNormSubstitution
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma fiberCoeff_map {Q : Type u} [NormedField Q] (φ : P →+* Q) (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)
    (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : DeckTransformations.fiberCoeff hj (map φ f) I = map φ (DeckTransformations.fiberCoeff hj f I) := by
  ext J
  rw [coeff_map]
  rfl

lemma baseMap_of_isBaseChange (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n) (E : DeckTransformations.BigIsometricExtension k P)
    (S' : AlgClosedValuedFields.TangentModelData p (E.i.comp η) t j) (hS' : DeckTransformations.IsBaseChange S E S') (m : Fin j) :
    DeckTransformations.baseMap S' hj m = map (E.i : P →+* E.Q) (DeckTransformations.baseMap S hj m) := by
  unfold DeckTransformations.baseMap
  rw [hS'.2 ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, fiberCoeff_map]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

lemma evalTsum_subst {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    {b : Fin j → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (subst w F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (w m)) F := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb
  have hadm : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]; exact hρ0⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hw m).2), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hadm hρ0 hρ1 hρ hF]

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
