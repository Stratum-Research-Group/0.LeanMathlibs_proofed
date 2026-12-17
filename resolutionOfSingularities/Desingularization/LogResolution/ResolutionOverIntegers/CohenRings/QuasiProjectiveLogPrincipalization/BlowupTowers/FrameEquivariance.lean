import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorOverSncDomain
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantBlowupStability
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

namespace UntiltCenter

theorem untiltCenter_of_dominates {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → Λ} {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t}
    {R R₀ : Subalgebra Λ K} (hc : IsCenter P R) (hd : Dominates R R₀) : IsCenter P R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  have hcf := (hc.2 f (hd.1 hf)).2
  refine ⟨fun hlt hU => hcf.1 hlt ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩, fun hn => ?_⟩
  exact hcf.2 (hd.2 ⟨hf, hn⟩).2

end UntiltCenter

theorem equivarianceIsPreserved_over_frame {Λ K K' : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e mt : ℕ} {s : Fin e → Λ} {t : Fin mt → Λ} {φ : Λ →+* Λ}
    (hFrobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnEquivariantBlowup Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ)
    (Vp : PerfectCompleteValuation p O) (hCy : UntiltFieldIsValued Vp) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t) (N? : Option ℕ) {l : ℕ}
    (X : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (hBO : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety N?) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization.EquivariancePreservedForChain Vp t N? X := by
  intro hAC V V' T I r₀ hW hcase hinv hsnc
  obtain ⟨⟨W, hWm, hVW⟩, -, hinvV, heqv, -⟩ := hW
  rcases hcase with ⟨hTS, hV'o⟩ | ⟨m', hmI, hmInv, hmMono, rfl⟩
  · rcases V'.eq_empty_or_nonempty with h0 | hne
    · subst h0
      refine ⟨fun R hR => absurd hR (Set.notMem_empty R), fun P hP => ?_⟩
      obtain ⟨-, -, ⟨R, hR, -⟩, -⟩ := hP
      exact absurd hR (Set.notMem_empty R)
    have hgood : ∀ R ∈ V', IsLogRegular (pullback X.F.X X.F.π) R := by
      intro R hR
      obtain ⟨C, -⟩ := (hsnc R hR).1
      all_goals exact ⟨C⟩
    refine hA K K' p O Vp κ red e mt s t φ hFrobeniusLiftBase hAC hCy F₀ N? l X hBO W V V' I hWm hVW hinvV heqv
      ⟨hTS.1, hTS.2.1, hTS.2.2.1⟩ hV'o hne hinv hgood ⟨hTS.1, hTS.2.1, hTS.2.2.1, ?_⟩
    intro P hP Q hQ
    obtain ⟨h1, h2, ⟨R, hR, hc⟩, h4⟩ := hP
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV'o.1 hR
    have hPV : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X.F V := ⟨h1, h2, ⟨R₀, hR₀, UntiltCenter.untiltCenter_of_dominates hc hd⟩, h4⟩
    obtain ⟨R₁, hR₁, hsg, -⟩ := heqv.2 P hPV Q hQ
    obtain ⟨q1, q2, -, q4⟩ := hQ.2.1
    have hQz : Q ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.boundaryPoints (Vp := Vp) (t := t) X.F V := ⟨⟨q1, q2, ⟨R₁, hR₁, hsg.2.1⟩, q4⟩, q4⟩
    exact hTS.2.2.2 P ⟨hPV, h4⟩ Q ⟨Or.inl hQ, hQz⟩
  · exact (hB K K' p O Vp κ red e mt s t φ hFrobeniusLiftBase hAC hCy F₀ N? l X hBO W V hWm hVW hinvV heqv).2
      m' hmI hmInv hmMono

theorem equivariancePreservedOnFrames_of_modelsAndLogBlowups (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hA : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariantOfStableOnEquivariantBlowup Λ) (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantClosedUnderOpenAndMonomialBlowupOverBase Λ) : EquivariancePreservedOverBase Λ p κ red s t φ := by
  intro hFrobeniusLiftBase K _ _ _ O _ _ _ V B T _hGA hGV hBO l K₂ _ _ _ _ X2
  have : FaithfulSMul Λ K₂ := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq Λ K K₂]
    exact (algebraMap K K₂).injective.comp (FaithfulSMul.algebraMap_injective Λ K)
  let F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K 0 p t := by
    first
    | exact ⟨B.F, hBO.1, hBO.2.1⟩
    | exact ⟨B.F, hBO.1, hBO.2.1, fun R hR => (B.snc R hR).2⟩
  exact equivarianceIsPreserved_over_frame hFrobeniusLiftBase hA hB V hGV.2.2.1 F₀ (some B.N) X2 ⟨B.N_pos, B.snc⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
