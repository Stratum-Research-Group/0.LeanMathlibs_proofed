import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EquivariancePreservation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

variable {k K K' : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem equivarianceIsPreservedOver {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mt : ℕ} {s : Fin e → k} {t : Fin mt → k}
    {φ : k →+* k} (hD : FrobeniusLiftBase k p κ red s t φ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnEquivariantBlowup k) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase k)
    (Vp : PerfectCompleteValuation p O) (hCy : UntiltFieldIsValued Vp) (F₀ : InvertibleBoundaryVariety k K 0 p t) (N? : Option ℕ) {l : ℕ}
    (X : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (hBO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety N?) : EquivariancePreservedForChain Vp t N? X := by
  intro hAC V V' T I r₀ hW hcase hinv hsnc
  obtain ⟨⟨W, hWm, hVW⟩, -, hinvV, heqv, -⟩ := hW
  rcases hcase with ⟨hTS, hV'o⟩ | ⟨m, hmI, hmInv, hmMono, rfl⟩
  · rcases V'.eq_empty_or_nonempty with h0 | hne
    · subst h0
      refine ⟨fun R hR => absurd hR (Set.notMem_empty R), fun P hP => ?_⟩
      obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP
      exact absurd hR (Set.notMem_empty R)
    have hgood : ∀ R ∈ V', IsLogRegular (pullback X.F.X X.F.π) R := by
      intro R hR
      obtain ⟨C, -⟩ := (hsnc R hR).1
      exact ⟨C⟩
    refine hA K K' p O Vp κ red e mt s t φ hD hAC hCy F₀ N? l X hBO W V V' I hWm hVW hinvV heqv
      ⟨hTS.1, hTS.2.1, hTS.2.2.1⟩ hV'o hne hinv hgood ⟨hTS.1, hTS.2.1, hTS.2.2.1, ?_⟩
    intro P hP Q hQ
    obtain ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩ := hP
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV'o.1 hR
    have hPV : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X.F V := ⟨h1, h2, ⟨R₀, hR₀, UntiltFieldNorm.isCenter_of_dominates hc hd⟩, h4⟩
    obtain ⟨R₁, hR₁, hsg, -⟩ := heqv.2 P hPV Q hQ
    obtain ⟨q1, q2, -, q4⟩ := hQ.2.1
    have hQz : Q ∈ boundaryPoints (Vp := Vp) (t := t) X.F V := ⟨⟨q1, q2, ⟨R₁, hR₁, hsg.2.1⟩, q4⟩, q4⟩
    exact hTS.2.2.2 P ⟨hPV, h4⟩ Q ⟨Or.inl hQ, hQz⟩
  · exact (hB K K' p O Vp κ red e mt s t φ hD hAC hCy F₀ N? l X hBO W V hWm hVW hinvV heqv).2 m hmI hmInv hmMono

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.EquivariancePreservation
