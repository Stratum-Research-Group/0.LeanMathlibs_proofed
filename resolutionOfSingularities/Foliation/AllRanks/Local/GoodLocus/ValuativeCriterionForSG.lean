import Foliation.AllRanks.Local.GoodLocus.StronglyGoodLocusStatements

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus Statement.RationalCharts Foliation.Statement

theorem isStronglyGood_prime_of_isStronglyGood_maximal (h8a : StronglyGoodLocusOpen.{u}) {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {B : Type u} [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (hreg : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q))
    (TT : Submodule B (Derivation k B B)) (hfree : Module.Free B TT) (hfin : Module.Finite B TT)
    (hinv : IsInvolutive TT) (hmax : ∀ (M : Ideal B) [M.IsMaximal], IsStronglyGood (localizeDerivationModule TT M))
    (Q : Ideal B) [hQ : Q.IsPrime] : IsStronglyGood (localizeDerivationModule TT Q) := by
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  obtain ⟨g, hgM, hg⟩ := h8a k B hreg TT hfree hfin hinv M (hmax M)
  exact hg Q (fun hgQ => hgM (hQM hgQ))

theorem preservingDerivationsInValuationSpan_iff_isStronglyGood_of_converseAtClosed_of_isOpen (h4 : ValuationSpanImpliesStronglyGood.{u}) (h8a : StronglyGoodLocusOpen.{u}) (h8b : ValuationSpanOnStronglyGoodLocus.{u}) : ValuationSpanIffStronglyGoodAtClosedPoints.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ hreg TT hfree hfin hinv
  have h2 : (∀ (M : Ideal B) [M.IsMaximal], IsStronglyGood (localizeDerivationModule TT M)) ↔ ∀ (Q : Ideal B) [Q.IsPrime], IsStronglyGood (localizeDerivationModule TT Q) :=
    ⟨fun h Q _ => isStronglyGood_prime_of_isStronglyGood_maximal h8a hreg TT hfree hfin hinv h Q, fun h M _ => h M⟩
  refine ⟨⟨fun hL M hM => ?_, fun hM μ hdiv hcen => ?_⟩, h2⟩
  · exact h4 k B L M (hreg M) TT hfree hfin hinv (fun μ hdiv hc => hL μ hdiv ⟨M, hM.isPrime, hc⟩)
  · obtain ⟨Q, hQ, hc⟩ := hcen
    exact h8b k B L hreg TT hfree hfin hinv Q (h2.1 hM Q) μ hdiv hc

end Foliation.AllRanks.Local.GoodLocus
