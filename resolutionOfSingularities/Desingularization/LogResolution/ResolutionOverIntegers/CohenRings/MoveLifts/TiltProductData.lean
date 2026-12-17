import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

abbrev TiltPairWithChartBasis.toSelf {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj) : TiltPairWithChartBasis V Λ K kb Kb t jj := T

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltProductData (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] (red : Λ →+* kb)
    (K : Type u) [Field K] [Algebra Λ K] {m : ℕ} (t : Fin m → Λ) (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) where
  Kh : Type u
  instFieldLiftField : Field Kh
  instAlgebraLiftField : Algebra Λ Kh
  faKh : FaithfulSMul Λ Kh
  Kb : Type u
  instFieldTiltField : Field Kb
  instAlgebraTiltField : Algebra kb Kb
  ι : K →ₐ[Λ] Kh
  instAlgebraFieldLiftField : Algebra K Kh
  tower : IsScalarTower Λ K Kh
  r : ℕ
  α : Fin r → ℕ
  T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ Kh kb Kb t (jj + r)
  AA : Subalgebra Λ Kh
  AAb : Subalgebra kb Kb
  XA : Fin r → AA
  XbA : Fin r → AAb
  eκ : AA ⧸ Ideal.span {∏ i, XA i ^ α i} ≃+* AAb ⧸ Ideal.span {∏ i, XbA i ^ α i}
  clauses :
      (∀ x : K, algebraMap K Kh x = ι x) ∧ T.red = red ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters T.F t ∧
      (∀ R ∈ T.F.X, ∃ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
      (∀ R₀ ∈ F.X, ∃ R ∈ T.F.X, (∀ x ∈ R₀, ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) ∧
      (∀ i, 1 ≤ α i) ∧
      (∀ R ∈ T.F.X, pullback T.F.X T.F.π R = spanIn R {∏ i, ((XA i : AA) : Kh) ^ α i}) ∧
      (∀ R ∈ T.Fb.X, pullback T.Fb.X T.Fb.π R = spanIn R {∏ i, ((XbA i : AAb) : Kb) ^ α i}) ∧
      (∀ R ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) →
        pullback T.F.X T.F.π R = spanIn R (ι '' pullback F.X F.π R₀)) ∧
      (∀ (l : Fin jj → ℤ) (x : K), x ∈ F.G.pc l → ι x ∈ T.F.G.pc (extendWeight jj r l)) ∧
      (∀ i, ((XA i : AA) : Kh) ∈ T.F.G.pc (torusWeight jj r i) ∧ ((XbA i : AAb) : Kb) ∈ T.Fb.G.pc (torusWeight jj r i)) ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AA ∧ T.F.G.IsHomogeneous AA ∧ T.F.X = spec AA ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart AAb ∧ T.Fb.G.IsHomogeneous AAb ∧ T.Fb.X = spec AAb ∧
      (∀ i, (Ideal.span {XA i} : Ideal AA).IsPrime ∧ (Ideal.span {XbA i} : Ideal AAb).IsPrime) ∧
      (∀ i, eκ (Ideal.Quotient.mk _ (XA i)) = Ideal.Quotient.mk _ (XbA i)) ∧
      (∀ c : Λ, eκ (Ideal.Quotient.mk _ (algebraMap Λ AA c)) = Ideal.Quotient.mk _ (algebraMap kb AAb (red c))) ∧
      (∀ (g : Fin (jj + r) → ℤ) (a : AA), (a : Kh) ∈ T.F.G.pc g →
        ∃ b : AAb, (b : Kb) ∈ T.Fb.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ (g : Fin (jj + r) → ℤ) (b : AAb), (b : Kb) ∈ T.Fb.G.pc g →
        ∃ a : AA, (a : Kh) ∈ T.F.G.pc g ∧ eκ (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b) ∧
      (∀ D ∈ T.ch, IsDoubleChartOfTilt AA AAb α XA XbA eκ D) ∧
      (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∀ O' : PointSpace Λ Kh, IsOpenSubspace O' T.F.X → T.F.G.IsCoveredByHomogeneousCharts O' →
        R ∈ O' → ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α XA XbA eκ D) ∧
      (∀ Rb ∈ T.Fb.X, (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb → ∀ Ob : PointSpace kb Kb, IsOpenSubspace Ob T.Fb.X →
        T.Fb.G.IsCoveredByHomogeneousCharts Ob → Rb ∈ Ob → ∃ D ∈ T.ch, Rb ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α XA XbA eκ D) ∧
      (∀ D ∈ T.ch, ∃ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc ∧
        IsProductDoubleChartOver F T.F.G ι (fun i => ((XA i : AA) : Kh)) D zc) ∧
      (∀ R ∈ T.F.X, (1 : Kh) ∉ pullback T.F.X T.F.π R → ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R) →
        (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R) → ∀ zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc →
        R₀ ∈ spec zc.A → ∀ O' : PointSpace Λ Kh, IsOpenSubspace O' T.F.X → T.F.G.IsCoveredByHomogeneousCharts O' → R ∈ O' →
        ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsGradedDoubleChartOfTilt T.F T.Fb AA AAb α XA XbA eκ D ∧
          IsProductDoubleChartOver F T.F.G ι (fun i => ((XA i : AA) : Kh)) D zc) ∧
      (∀ (Tm : IdealSheaf Λ K) (r₀ : ℕ), 0 < r₀ →
        (∀ R ∈ F.X, ∃ t', Tm R = spanIn R {t'} ∧ pullback F.X F.π R = spanIn R {t' ^ r₀}) →
        ∃ γ : Fin r → ℕ, (∀ i, α i = r₀ * γ i) ∧
          ∀ R' ∈ T.F.X, ∀ R₀ ∈ F.X, (∀ x ∈ R₀, ι x ∈ R') → (∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn R') →
            ∀ t', Tm R₀ = spanIn R₀ {t'} → ∃ u, IsUnitIn R' u ∧ ι t' = u * ∏ i, ((XA i : AA) : Kh) ^ γ i) ∧
      IsLocallyMixedLaurentOver F.X T.F.X ∧ HasGenericPointOfFibers F.X T.F.X ∧
      (∃ φ' : (Fin jj → ℤ) →+ (Fin (jj + r) → ℤ), Function.Injective φ' ∧ ∀ l, φ' l = extendWeight jj r l) ∧
      HasSectionsOverHomogeneousCharts (p := p) F T.F ι ∧
      (∀ D ∈ T.ch, ∀ D' ∈ T.ch, ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ Kh t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), D'.Corresponds V P τP →
        ((∃ j, D.IsChartLift V P j) ↔ (∃ τ, D.IsChartForm V τP τ))) ∧
      (∀ D ∈ T.ch, ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V Λ Kh t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V kb Kb), D.Corresponds V P τP →
        ∀ (O' : PointSpace Λ Kh) (Ob : PointSpace kb Kb) (R : Subalgebra Λ Kh) (Rb : Subalgebra kb Kb),
        IsOpenSubspace O' T.F.X → IsOpenSubspace Ob T.Fb.X → IsCenterOfUntiltPointIn T.F.X P R → IsCenterOfTiltPointIn T.Fb.X τP Rb → R ∈ O' → Rb ∈ Ob →
        ∃ D' ∈ T.ch, D'.Corresponds V P τP ∧ spec D'.R ⊆ O' ∧ spec D'.Rb ⊆ Ob)

attribute [instance] TiltProductData.instFieldLiftField TiltProductData.instAlgebraLiftField TiltProductData.faKh TiltProductData.instFieldTiltField TiltProductData.instAlgebraTiltField
  TiltProductData.instAlgebraFieldLiftField TiltProductData.tower

namespace TiltProductData

variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {K : Type u} [Field K]
  [Algebra Λ K] {m : ℕ} {t : Fin m → Λ} {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj} (TD : TiltProductData V Λ kb red K t jj F)

abbrev coord (i : Fin TD.r) : TD.Kh := (TD.XA i : TD.Kh)

abbrev tiltCoord (i : Fin TD.r) : TD.Kb := (TD.XbA i : TD.Kb)

abbrev residueEquiv := TD.eκ

abbrev IsGradedDoubleChart (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb) : Prop :=
  IsGradedDoubleChartOfTilt TD.T.F TD.T.Fb TD.AA TD.AAb TD.α TD.XA TD.XbA TD.eκ D

end TiltProductData

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
