import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsStandardEtaleGenerator.StandardEtaleGenerator
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalizationAtUniquePrimeIsEtale.LocalizationAtUniquePrimeIsEtale
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.FlatUnramifiedLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.RegularityOfEmbeddings
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResidueMapSurjective
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.residueMap_surjective {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O] (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (z : Ideal S') [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime] [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)]
    (hpz : (p : S') ∈ z)
    (Rb : Subalgebra kb Kb) [IsLocalRing Rb] [IsNoetherianRing Rb] [IsIntegrallyClosed Rb] [IsFractionRing Rb Kb]
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (hιK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.IsCompatibleFractionFieldEmbedding D C' L z ιK)
    (hin : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b ∧
      (x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)))
    (huo : ∀ Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK), Q.IsPrime →
      (∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (x : Kb), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb →
        ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) → y ∈ Q) →
      ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, y ∈ Q ↔ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (ιC : Kb →+* FractionRing O)
    (hemb : ∀ x ∈ Rb, ∃ o : O, ιC x = algebraMap O (FractionRing O) o ∧ (x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb → V.v o < 1))
    (hfs : letI := ιK.toAlgebra
      FiniteDimensional Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) ∧ Algebra.IsSeparable Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)))
    (hone : ∀ (sg₁ sg₂ : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →+* FractionRing O),
      sg₁.comp ιK = ιC → sg₂.comp ιK = ιC →
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ o : O, sg₁ (algebraMap _ _ b) = algebraMap O _ o ∧ (b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) → V.v o < 1)) →
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ o : O, sg₂ (algebraMap _ _ b) = algebraMap O _ o ∧ (b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) → V.v o < 1)) →
      sg₁ = sg₂)
    (hbij : Function.Bijective D.ιb) (hDR : D.Rb ≤ Rb)
    (hft : ∃ algΛ' : Λ →+* S', algΛ'.FiniteType ∧ L.Φ.comp D.algΛ = algΛ') :
    ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ x ∈ Rb, ∃ b' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b' ∧
      b' - b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := by
  classical
  have hin' : ∀ x ∈ Rb, ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b :=
    fun x hx => (hin x hx).imp fun _ h => h.1
  letI iRB : Algebra Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toGeneratedSubring Rb z ιK hin').toAlgebra
  have hRBv : ∀ x : Rb, ((algebraMap Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) x : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x :=
    fun _ => rfl
  haveI hFT : Algebra.FiniteType Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_finiteType D C' L z Rb ιK hin' hιK hbij hDR hft
  haveI hFS : FaithfulSMul Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y h
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' y := congrArg Subtype.val h
    have h3 := congrArg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))) h2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec] at h3
    exact Subtype.ext (ιK.injective h3)
  haveI hfr : IsFractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_isFractionRing Rb z ιK hpz
  letI iKL : Algebra Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := ιK.toAlgebra
  letI iRL : Algebra Rb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) := (ιK.comp (algebraMap Rb Kb)).toAlgebra
  haveI hT1 : @IsScalarTower Rb Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hT2 : @IsScalarTower Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
    IsScalarTower.of_algebraMap_eq (fun x => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq, hRBv, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec]; rfl)
  obtain ⟨hfd, hsep⟩ := hfs
  haveI := hfd
  haveI := hsep
  haveI hAlg : IsAlgClosed (FractionRing O) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.fractionRing_isAlgClosed V hAC
  letI iKC : Algebra Kb (FractionRing O) := ιC.toAlgebra
  haveI hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring_localization_at_prime Rb z ιK hpz
  set q := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubringPrime Rb z ιK with hq
  let e : Localization.AtPrime q ≃ₐ[_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK] _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z :=
    IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)
  have he : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, e (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ y) = (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) := fun y => by
    rw [AlgEquiv.commutes]; rfl
  have heR : ∀ x : Rb, e (algebraMap Rb (Localization.AtPrime q) x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x := fun x => by
    rw [IsScalarTower.algebraMap_apply Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (Localization.AtPrime q), he]; rfl
  have huniq : ∀ Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK), Q.IsPrime → Q.comap (algebraMap Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK)) = maximalIdeal Rb →
      Q = q := by
    intro Q hQ hc
    ext y
    rw [huo Q hQ (fun y x hx hyx => by
      have hy : y = algebraMap Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) ⟨x, hx.1⟩ :=
        Subtype.ext (by rw [hRBv]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_eq Rb z ιK hin' (x := ⟨x, hx.1⟩) hyx).symm)
      rw [hy, ← Ideal.mem_comap, hc]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_nonunits_iff_mem_maximalIdeal Rb ⟨x, hx.1⟩).1 hx) y]
    rfl
  have hover : q.comap (algebraMap Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK)) = maximalIdeal Rb := by
    ext x
    obtain ⟨b, hb, hiff⟩ := hin x x.2
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x = b := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_eq Rb z ιK hin' hb
    rw [Ideal.mem_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_nonunits_iff_mem_maximalIdeal]
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ↔ _
    rw [this, hiff]
  have hVC1 : ∀ x : Rb, algebraMap Kb (FractionRing O) (x : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V := fun x => by
    obtain ⟨o, ho, -⟩ := hemb x x.2
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).2 ⟨o, ho⟩
  have hVC2 : ∀ x ∈ maximalIdeal Rb, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (algebraMap Kb (FractionRing O) (x : Kb)) < 1 := by
    intro x hx
    obtain ⟨o, ho, hlt⟩ := hemb x x.2
    change (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (ιC x) < 1
    rw [ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff]
    exact hlt ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_nonunits_iff_mem_maximalIdeal Rb x).2 hx)
  have hone' : ∀ sg₁ sg₂ : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →ₐ[Kb] FractionRing O,
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, sg₁ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) →
      (∀ b ∈ q, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg₁ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ b)) < 1) →
      (∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, sg₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ b) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) →
      (∀ b ∈ q, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg₂ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) _ b)) < 1) → sg₁ = sg₂ := by
    intro sg₁ sg₂ h1 _ h2 _
    have hc : ∀ sg : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →ₐ[Kb] FractionRing O, sg.toRingHom.comp ιK = ιC := fun sg => by
      ext x; exact sg.commutes x
    have c1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.centered_of_embedding V Rb z hpz ιK ιC hemb huo sg₁.toRingHom (hc sg₁)
      (fun b => by have := h1 b; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq] at this; exact this)
    have c2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.centered_of_embedding V Rb z hpz ιK ιC hemb huo sg₂.toRingHom (hc sg₂)
      (fun b => by have := h2 b; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.algebraMap_generatedSubring_eq] at this; exact this)
    have := hone sg₁.toRingHom sg₂.toRingHom (hc sg₁) (hc sg₂) c1 c2
    exact AlgHom.ext fun x => congrArg (fun f : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →+* FractionRing O => f x) this
  obtain ⟨-, -, -, -, hres⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.unique_prime_over_etale _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsStandardEtaleGenerator _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.standardEtaleLocalizationIsFlatUnramified Rb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) Kb (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (FractionRing O) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) q huniq hover hVC1 hVC2 hone'
  intro b
  obtain ⟨x, hx⟩ := hres (residue (Localization.AtPrime q) (e.symm b))
  refine ⟨x, x.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin' x, (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient_spec Rb z ιK hin' x).symm, ?_⟩
  have h1 : residue (Localization.AtPrime q) (algebraMap Rb (Localization.AtPrime q) x) =
      residue (Localization.AtPrime q) (e.symm b) := by
    rw [← hx]; rfl
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff] at h1
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.toLocalizedQuotient Rb z ιK hin') x - b = e (algebraMap Rb (Localization.AtPrime q) x - e.symm b) := by
    rw [map_sub, heR, AlgEquiv.apply_symm_apply]
  rw [h2, mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  apply (mem_maximalIdeal _).1 h1
  have := hu.map e.symm
  rwa [AlgEquiv.symm_apply_apply] at this

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterCorrespondence.ResidueMapSurjective
