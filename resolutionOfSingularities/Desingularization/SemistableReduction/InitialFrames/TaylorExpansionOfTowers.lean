import Desingularization.SemistableReduction.InitialFrames.TaylorTranslationOfTowers
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames

theorem taylorExpansionPreservesTower_of_prime {p : ℕ} [Fact p.Prime] : TaylorExpansionPreservesTower.{u} p := by
  intro j P Q _ _ _ _ _ O ξ hO hξ r w w' hw hw'0 hw'
  obtain ⟨-, hwm, ht⟩ := ArtinSchreierTaylor.isArtinSchreierTower_map_taylorSubConst O ξ hO hξ r w hw
  convert ht using 1
  funext m
  ext I
  by_cases hI : I = 0
  · subst hI
    rw [coeff_zero_eq_constantCoeff_apply, hw'0, ArtinSchreierTaylor.coeff_mapEvaluation O ξ (hwm m 0)]
    have : (⟨coeff 0 (ArtinSchreierTaylor.taylorSubConst w m), hwm m 0⟩ : O) = 0 :=
      Subtype.ext (by
        show coeff 0 (ArtinSchreierTaylor.taylorSubConst w m) = 0
        rw [coeff_zero_eq_constantCoeff_apply, ArtinSchreierTaylor.constantCoeff_taylorSubConst])
    rw [this, map_zero]
  · have hm := hwm m I
    rw [ArtinSchreierTaylor.coeff_taylorSubConst, if_neg hI, sub_zero] at hm
    rw [hw' m I ⟨hasseDeriv I (w m), hm⟩ hI rfl, ArtinSchreierTaylor.coeff_mapEvaluation O ξ (hwm m I)]
    congr 1
    apply Subtype.ext
    show hasseDeriv I (w m) = coeff I (ArtinSchreierTaylor.taylorSubConst w m)
    rw [ArtinSchreierTaylor.coeff_taylorSubConst, if_neg hI, sub_zero]

end Desingularization.SemistableReduction.AffinoidFrames
