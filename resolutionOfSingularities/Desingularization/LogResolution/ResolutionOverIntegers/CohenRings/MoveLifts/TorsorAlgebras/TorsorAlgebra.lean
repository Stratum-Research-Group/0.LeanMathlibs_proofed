import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedChartLiftData
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
variable (p : ℕ) [Fact p.Prime]

section
variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable abbrev torsorDenominator (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C) :=
  (∏ i : ↥J, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e)

abbrev TorsorAlgebra (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) : Type u := Localization.Away (torsorDenominator p C J r')

noncomputable abbrev ofChartRing (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) (s : S) : TorsorAlgebra p C J r' :=
  algebraMap _ _ (MvPolynomial.C (Ideal.Quotient.mk _ s : QuotientPMonomial p C) : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C))

noncomputable abbrev torsorVar (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) (v : ↥J ⊕ Fin r') : TorsorAlgebra p C J r' :=
  algebraMap _ _ (MvPolynomial.X v : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C))

noncomputable def torsorCoord (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (a : Fin r) :
    TorsorAlgebra p C J r' :=
  match lab a with
  | Sum.inl i => ofChartRing p C J r' (C.coord i) * torsorVar p C J r' (Sum.inl i)
  | Sum.inr e => torsorVar p C J r' (Sum.inr e)

noncomputable def torsorRadiusCoord (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) (l : Fin n) : TorsorAlgebra p C J r' :=
  if h : l ∈ J then torsorVar p C J r' (Sum.inl ⟨l, h⟩) else ofChartRing p C J r' (C.coord l)

noncomputable def residueFieldToTorsorAlgebra {kb : Type u} [Field kb] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (e : kb →+* QuotientPMonomial p C) (J : Finset (Fin n))
    (r' : ℕ) : kb →+* TorsorAlgebra p C J r' :=
  (algebraMap (MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C)) (TorsorAlgebra p C J r')).comp (MvPolynomial.C.comp e)

noncomputable def polynomialToTorsorAlgebra (kb : Type u) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n))
    {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') : IntegralCoordinateRing kb r n →+* TorsorAlgebra p C J r' :=
  MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom) (Sum.elim (torsorCoord p C J lab) (torsorRadiusCoord p C J r'))
end

structure IsSurjectiveReductionWithKernel {Λ kb : Type u} [CommRing Λ] [CommRing kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) : Prop where
  surj : Function.Surjective red
  ker : RingHom.ker red = Ideal.span (insert (p : Λ) (Set.range t))

section
variable {Λ kb K : Type u} [CommRing Λ] [Field kb] [Field K] [Algebra Λ K] {red : Λ →+* kb} {m : ℕ} {t : Fin m → Λ}
  {π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K} {U : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K}

noncomputable def residueFieldToQuotient (ek : IsSurjectiveReductionWithKernel p red t) {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} (hc : KerLeKerReduction red c) : kb →+* QuotientPMonomial p c.C :=
  red.liftOfSurjective ek.surj ⟨(reductionModPMonomial c).comp (algebraMap Λ c.A), hc⟩

noncomputable abbrev residueFieldToTorsorAlgebraOfChart (ek : IsSurjectiveReductionWithKernel p red t) {c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U} (hc : KerLeKerReduction red c) (J : Finset (Fin c.n))
    (r' : ℕ) : kb →+* TorsorAlgebra p c.C J r' := residueFieldToTorsorAlgebra p c.C (residueFieldToQuotient p ek hc) J r'

noncomputable abbrev ofChartAlgebra (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (J : Finset (Fin c.n)) (r' : ℕ) (a : c.A) : TorsorAlgebra p c.C J r' :=
  algebraMap _ _ (MvPolynomial.C (reductionModPMonomial c a) : MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p c.C))
end

def TorsorAlgebraFormallyUnramified : Prop := ∀ (kb : Type u) (n : ℕ) (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
  (J : Finset (Fin n)) (r r' : ℕ) (lab : Fin r ≃ ↥J ⊕ Fin r'), J ⊆ C.xs → (polynomialToTorsorAlgebra p kb C J lab).FormallyUnramified

def TorsorAlgebraFiniteType (Λ : Type u) [CommRing Λ] : Prop := ∀ (kb : Type u) [Field kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (ek : IsSurjectiveReductionWithKernel p red t) (K : Type u) [Field K] [Algebra Λ K] (π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K) (U : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K)
  (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U) (hc : KerLeKerReduction red c) (J : Finset (Fin c.n)) (r' : ℕ), c.A.FG →
  (residueFieldToTorsorAlgebraOfChart p ek hc J r').FiniteType

def KerLeKerReductionOfBoundary (Λ : Type u) [CommRing Λ] : Prop := ∀ (kb : Type u) [Field kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (K : Type u) [Field K] [Algebra Λ K] (π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ K) (U : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ K) (c : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p π U),
  IsSurjectiveReductionWithKernel p red t → (∀ R ∈ U, ∀ i, algebraMap Λ K (t i) ∈ π R) → KerLeKerReduction red c

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
