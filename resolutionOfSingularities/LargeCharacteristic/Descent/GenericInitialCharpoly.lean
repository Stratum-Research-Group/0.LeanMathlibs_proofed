import LargeCharacteristic.Descent.GenericInitialSystem
import LargeCharacteristic.Descent.VertexReesR
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.Descent.GenericRankInitial

noncomputable section

namespace LargeCharacteristic

namespace Descent

open IsLocalRing

namespace GenericData

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

def initialOmega (z : Ideal B) [z.IsPrime] {f : ℕ}
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z)))) :
    D.polyRing →+* weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n ⧸
      Ideal.span {weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n} :=
  MvPolynomial.eval₂Hom ((Ideal.Quotient.mk _).comp ((algebraMap
    (MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n)).comp
      ((genericInitialLiftU _ D.e f).toRingHom.comp α)))
    fun j => Ideal.Quotient.mk _ (weightedReesY _ (Fin f) D.n j)

theorem initial_charpoly_mod_T (hB : Algebra.FiniteType k B) [IsDomain B] [D.P.IsPrime]
    (hP : D.P.height = D.e) {ι : Type u} {b : ι → D.A} (hb : IsPBasis p b)
    (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) (hzE : EFTLocal k d (Localization.AtPrime z))
    {f : ℕ} (a : Fin f → Localization.AtPrime z)
    (φ : MvPowerSeries (Fin D.e ⊕ Fin f) (ResidueField (Completion (Localization.AtPrime z))) →+*
      Completion (Localization.AtPrime z))
    (hφ : IsProjection (Completion (Localization.AtPrime z)) φ)
    (hY : ∀ j, φ (MvPowerSeries.X (Sum.inl j)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.Y j)))
    (hu : ∀ t, φ (MvPowerSeries.X (Sum.inr t)) =
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z)) (a t))
    (hsurj : Function.Surjective (MvPolynomial.eval₂Hom φ fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))))
    (sys : MonicSystem (MvPowerSeries (Fin D.e ⊕ Fin f)
      (ResidueField (Completion (Localization.AtPrime z)))) (Fin D.m))
    (hchar : IsCharacteristicSystem (Completion (Localization.AtPrime z)) φ (fun i =>
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) (D.x i))) sys)
    (hadm : sys.Admissible 0 (Centre.standard (vertexWeightZero D.n D.N)
      (vertexWeightZero_nonneg D.n D.N)))
    (hfin : letI := D.grAlgebra; Module.Finite D.polyRing D.gr)
    (α : D.A →+* MvPowerSeries (Fin f) (ResidueField (Completion (Localization.AtPrime z))))
    (hα : ∀ b : B, φ (genericInitialLiftU _ D.e f (α (Ideal.Quotient.mk D.P b))) -
      algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))
        (algebraMap B (Localization.AtPrime z) b) ∈
      D.P.map ((algebraMap (Localization.AtPrime z) (Completion (Localization.AtPrime z))).comp
        (algebraMap B (Localization.AtPrime z)))) :
    letI := (vertexRToE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
      (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n φ hY).toAlgebra
    haveI := weightedReesT_span_isPrime (κ := ResidueField (Completion (Localization.AtPrime z)))
      (υ := Fin f) (e := D.n) D.n_pos
    let R := weightedReesRing (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n
    let E := vertexAlgebraE (fun i => algebraMap B (Localization.AtPrime z) (D.x i))
      (fun j => algebraMap B (Localization.AtPrime z) (D.Y j)) D.N D.n
    let J : Ideal R :=
      Ideal.span {weightedReesT (ResidueField (Completion (Localization.AtPrime z))) (Fin f) D.n}
    letI : Algebra (R ⧸ J) (E ⧸ J.map (algebraMap R E)) := Ideal.Quotient.algebraQuotientMapQuotient
    letI : Module (R ⧸ J) (E ⧸ J.map (algebraMap R E)) := Algebra.toModule
    ∃ (hω : Function.Injective (D.initialOmega z α))
      (hfinT : Module.Finite (R ⧸ J) (E ⧸ J.map (algebraMap R E))),
      genericRank (R ⧸ J) (E ⧸ J.map (algebraMap R E)) = D.rank ∧
      ∀ (i : Fin D.m) (Q : Polynomial D.polyRing),
        Q.map (algebraMap D.polyRing (FractionRing D.polyRing)) =
          (letI := D.grAlgebra; haveI := hfin; genericCharpoly D.polyRing D.gr (D.grX i)) →
        (Q.map (D.initialOmega z α)).map (algebraMap (R ⧸ J) (FractionRing (R ⧸ J))) =
          (haveI := hfinT; genericCharpoly (R ⧸ J) (E ⧸ J.map (algebraMap R E))
            (Ideal.Quotient.mk _ (vertexX _ _ D.N D.n i))) := by
  exact D.genericRankInitial_charpoly hB hP hb z hz hzE a φ hφ hY hu hsurj sys hchar hadm hfin α hα

end GenericData

end Descent

end LargeCharacteristic

end
