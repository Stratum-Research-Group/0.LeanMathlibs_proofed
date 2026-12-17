import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SeparatedModels
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.UnitBallSubalgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.MoveInvariantSeminorm

theorem homogeneousNormConstAlongOpenMoves_of_separated (k : Type u) [CommRing k] (hS : ModelIsSeparated k) (hV : TubePointCoordinatePos k) : HomogeneousNormConstAlongOpenMoves k := by
  intro K K' _ _ _ _ _ _ F₀ l X' p _ O _ _ _ Vp _ t V T r₀ hW J _ hJinv P hP Q hM
  have hCy : UntiltFieldIsValued Vp := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  obtain ⟨⟨W, hWm, hVW⟩, -, hinvV, heqv, -⟩ := hW
  have sep : ∀ R ∈ V, ∀ R' ∈ V, ∀ O : Subalgebra k K', (∀ x : K', x ∈ O ∨ x⁻¹ ∈ O) → Dominates O R →
      Dominates O R' → R = R' :=
    fun R hR R' hR' => hS K' l X'.F W hWm R (hVW.1 hR) R' (hVW.1 hR')
  have hPW : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F W := by
    obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, -⟩ := hP
    exact ⟨h1, h2, ⟨R, hVW.1 hR, hc⟩, h4⟩
  have hpos := hV K K' F₀ l X' p O Vp t W hWm P hPW
  obtain ⟨R, hRV, ⟨hPR, hQR, -⟩, -⟩ := heqv.2 P hP.1 Q hM
  obtain ⟨A, hA, hAinv, hRA, hAV⟩ := hinvV R hRV
  obtain ⟨S, hSA, hShom, hSR⟩ := hJinv A hA hAinv hAV
  have hAR : A ≤ R := by
    obtain ⟨q, -, rfl⟩ := hRA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hSsub : S ⊆ R := fun s hs => hAR (hSA hs)
  have hJR := hSR R hRA
  have uP : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R' → R' = R :=
    fun R' hR' hc => center_unique hCy sep P hR' hRV hc hPR
  have uQ : ∀ R' ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R' → R' = R :=
    fun R' hR' hc => center_unique hCy sep Q hR' hRV hc hQR
  have hsJ : ∀ s ∈ S, s ∈ J R := fun s hs => by
    rw [hJR]
    exact Submodule.subset_span hs
  have heq : ∀ s ∈ S, Q.seminorm s = P.seminorm s := by
    intro s hs
    obtain ⟨d, hd⟩ := hShom s hs
    exact seminorm_homogeneous_eq_of_move hCy hM hpos hd (hPR.1 (hSsub hs)) (hQR.1 (hSsub hs))
  have hP0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P := (valuation_nonneg P 0).trans
    (valuation_le_untiltIdealNorm_of_mem hCy P hRV hPR uP hSsub hJR (by rw [hJR]; exact (Submodule.span R S).zero_mem))
  have hQ0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q := (valuation_nonneg Q 0).trans
    (valuation_le_untiltIdealNorm_of_mem hCy Q hRV hQR uQ hSsub hJR (by rw [hJR]; exact (Submodule.span R S).zero_mem))
  apply le_antisymm
  · exact untiltIdealNorm_le_of_valuation_le_generators hCy Q hRV hQR uQ hSsub hJR _ hP0 fun s hs => by
      rw [heq s hs]
      exact valuation_le_untiltIdealNorm_of_mem hCy P hRV hPR uP hSsub hJR (hsJ s hs)
  · exact untiltIdealNorm_le_of_valuation_le_generators hCy P hRV hPR uP hSsub hJR _ hQ0 fun s hs => by
      rw [← heq s hs]
      exact valuation_le_untiltIdealNorm_of_mem hCy Q hRV hQR uQ hSsub hJR (hsJ s hs)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
