import LargeCharacteristic.Taylor
import LargeCharacteristic.PBasisResidue
import LargeCharacteristic.Foundations.PBasisCompletionEquiv
import LargeCharacteristic.PBasisRegular

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

variable {p : ℕ} {R : Type*} [CommRing R] [IsNoetherianRing R] {ι : Type*} {b : ι → R}

theorem IsPBasis.exists_residueField_isPBasis [Fact p.Prime] [CharP R p] (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] :
    ∃ B₀ : Set ι, IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i) :=
  PBasis.exists_residueField_isPBasis hb x

theorem IsPBasis.finite_compl_of_residueField_isPBasis [Fact p.Prime] [CharP R p]
    (hb : IsPBasis p b) (x : Ideal R) [x.IsPrime] (B₀ : Set ι)
    (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) : B₀ᶜ.Finite :=
  pBasisCompletion_finite_compl hb x B₀ hB₀

theorem IsPBasis.exists_adicCompletion_equiv [Fact p.Prime] [CharP R p] (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] (B₀ : Set ι)
    (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    ∃ φ : AdicCompletion (maximalIdeal (Localization.AtPrime x)) (Localization.AtPrime x) ≃+*
        MvPowerSeries (B₀ᶜ : Set ι) x.ResidueField,
      ∀ r : R, φ (AdicCompletion.of _ _ (algebraMap R (Localization.AtPrime x) r)) =
        MvPowerSeries.map (algebraMap R x.ResidueField) (taylorMap b B₀ᶜ r) :=
  pBasisCompletion_exists_equiv hb x B₀ hB₀

theorem IsPBasis.isRegularLocalRing [Fact p.Prime] [CharP R p] (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] : IsRegularLocalRing (Localization.AtPrime x) :=
  PBasisRegular.isRegularLocalRing hb x

theorem IsPBasis.isDomain_isIntegrallyClosed [Fact p.Prime] [CharP R p] (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] :
    IsDomain (Localization.AtPrime x) ∧ IsIntegrallyClosed (Localization.AtPrime x) :=
  ⟨PBasisRegular.isDomain hb x, PBasisRegular.isIntegrallyClosed hb x⟩

theorem IsPBasis.ringKrullDim_localization [Fact p.Prime] [CharP R p] (hb : IsPBasis p b)
    (x : Ideal R) [x.IsPrime] (B₀ : Set ι)
    (hB₀ : IsPBasis p fun i : B₀ => algebraMap R x.ResidueField (b i)) :
    ringKrullDim (Localization.AtPrime x) = (B₀ᶜ.ncard : WithBot ℕ∞) :=
  PBasisRegular.ringKrullDim_localization hb x B₀ hB₀

end LargeCharacteristic

end
