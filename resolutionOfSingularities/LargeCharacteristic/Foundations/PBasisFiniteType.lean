import LargeCharacteristic.PBasis
import LargeCharacteristic.PBasisFinite
import LargeCharacteristic.PBasisAway
import LargeCharacteristic.PBasisRegularPoint

namespace LargeCharacteristic

variable {p : ℕ} {k : Type*} [Field k] {ι : Type*} {b : ι → k}

theorem IsPBasis.finite_compl_of_maximal [Fact p.Prime] [CharP k p] (hb : IsPBasis p b)
    {C : Type*} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] (B₀ : Set ι)
    (hB₀ : Maximal (fun B : Set ι => IsPIndependent p fun i : B =>
      algebraMap k (FractionRing C) (b i)) B₀) : B₀ᶜ.Finite :=
  PBasis.finite_compl_of_maximal hb B₀ hB₀

theorem IsPBasis.exists_isPBasis_away [Fact p.Prime] [CharP k p] (hb : IsPBasis p b)
    {C : Type*} [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C] :
    ∃ (B₀ : Set ι) (e : ℕ) (s : Fin e → C) (g : C), B₀ᶜ.Finite ∧ g ≠ 0 ∧
      IsPBasis p (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
        (fun j => algebraMap C (Localization.Away g) (s j))) :=
  PBasis.exists_isPBasis_away hb

theorem IsPBasis.exists_isPBasis_away_of_isRegularLocalRing [Fact p.Prime] [CharP k p]
    (hb : IsPBasis p b) {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    (q : Ideal A) [q.IsPrime] (hq : IsRegularLocalRing (Localization.AtPrime q)) :
    ∃ g : A, g ∉ q ∧ IsDomain (Localization.Away g) ∧
      ∃ (B₀ : Set ι) (e h : ℕ) (s : Fin e → A) (z : Fin h → A),
        IsPBasis p (Sum.elim (Sum.elim (fun i : B₀ => algebraMap k (Localization.Away g) (b i))
          (fun j => algebraMap A (Localization.Away g) (s j)))
          (fun j => algebraMap A (Localization.Away g) (z j))) ∧
        Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (z j)) =
          q.map (algebraMap A (Localization.Away g)) ∧
        IsPBasis p (Sum.elim
          (fun i : B₀ => Ideal.Quotient.mk (q.map (algebraMap A (Localization.Away g)))
            (algebraMap k (Localization.Away g) (b i)))
          (fun j => Ideal.Quotient.mk (q.map (algebraMap A (Localization.Away g)))
            (algebraMap A (Localization.Away g) (s j)))) :=
  RegularPoint.exists_isPBasis_away hb q hq

end LargeCharacteristic
