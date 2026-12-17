import Desingularization.LogResolution.OrthonormalFrames.ArtinSchreierTowerOfTaylor
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem taylorExpansionIsTower {p : ℕ} [Fact p.Prime] : TaylorExpansionIsTower.{u} p := by
  intro j P Q _ _ _ _ _ O ξ hO hξ r w w' hw hw'0 hw'
  obtain ⟨-, hwm, ht⟩ := ArtinSchreierIteration.isArtinSchreierTower_pushCoeffs_taylorSubConst O ξ hO hξ r w hw
  convert ht using 1
  funext m
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, hw'0, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m 0)]
    have : (⟨coeff 0 (ArtinSchreierIteration.taylorSubConst w m), hwm m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (ArtinSchreierIteration.taylorSubConst w m) = 0
        rw [coeff_zero_eq_constantCoeff_apply, ArtinSchreierIteration.constantCoeff_taylorSubConst])
    rw [this, map_zero]
  · have hm := hwm m I
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero] at hm
    rw [hw' m I ⟨hasseDeriv I (w m), hm⟩ hI rfl, ArtinSchreierIteration.coeff_pushCoeffs O ξ (hwm m I)]
    congr 1
    apply Subtype.ext
    show hasseDeriv I (w m) = coeff I (ArtinSchreierIteration.taylorSubConst w m)
    rw [ArtinSchreierIteration.coeff_taylorSubConst, if_neg hI, sub_zero]

end Desingularization.LogResolution.DeckTransformations
