import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type u} [CommRing S]

def IsReductionOnTorsorAlgebra {r' : ℕ} (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (j : S →+* WittVector p O) (ξ : Fin n → O)
    (ξe : Fin r' → O) (ϖ : O) (ρ : TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {ϖ}) : Prop :=
  (∀ s : S, ρ (ofChartRing p C J r' s) = Ideal.Quotient.mk _ (WittVector.constantCoeff (j s))) ∧
  (∀ i : ↥J, ∃ l : O, l * WittVector.constantCoeff (j (C.coord i.1)) = ξ i.1 ∧
    ρ (torsorVar p C J r' (Sum.inl i)) = Ideal.Quotient.mk _ l) ∧
  ∀ e, ρ (torsorVar p C J r' (Sum.inr e)) = Ideal.Quotient.mk _ (ξe e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
