import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.IntegralClosureOfBlowupAlgebra
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.DenominatorsOfBlowupSteps
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChartEquivalences
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.PieceChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.FiniteGenerationOverPerfectFields
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChainSetups
universe u

open Polynomial

section

open AlgebraicGeometry CategoryTheory

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

variable {k : Type u} [Field k] {s j : ℕ}

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.finiteType_sections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) : Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h1 : LocallyOfFiniteType W.variety.s := W.variety.lft
  have h2 : W.variety.s.appTop.hom.FiniteType := HasRingHomProperty.iff_of_isAffine.mp h1
  have h3 : (algebraMap k Γ(W.variety.X, ⊤)).FiniteType :=
    h2.comp (RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  exact RingHom.finiteType_algebraMap.mp h3

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isReduced_sections (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : IsReduced Γ(W.variety.X, ⊤) := by
  have := W.variety.reduced
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.smoothOffBoundary_of_polynomialRees (k A : Type u) [Field k] [PerfectField k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) {r : ℕ} (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ)
    (hd : Even d) (hg : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 IS 𝔡 d) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hQ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q := by
  intro n n' m₁ m₂ h₁ h₂
  have h0 := hSm k A 𝔟 𝔞 IS 𝔡 d 1 1 le_rfl le_rfl hd hg Q hQ n n' m₁ m₂ h₁ h₂
  let instC : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  let := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  show Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))
  convert h0 using 1
  refine Algebra.algebra_ext _ _ (fun p => ?_)
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    Polynomial.aeval_algebraMap_apply, IsScalarTower.algebraMap_apply k[X] (Q.Chart h₁ h₂)]
  rfl

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.smoothOffBoundary_of_goodSetup [PerfectField k] (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {w : W.variety.X}
    (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) : _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k G.reesData := by
  have : Algebra.FiniteType k Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.finiteType_sections W G.isAffine
  have : IsReduced Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isReduced_sections W
  have hPB := G.isGoodBase.2.2.2.2.1
  exact _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.smoothOffBoundary_of_polynomialRees k Γ(W.variety.X, ⊤) hSm G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree hPB.2.1 hPB.2.2.1 G.reesData G.isPolynomialReesData

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.chart_regular_of_goodSetup [PerfectField k] (hXX : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartRegularOffCenter.{u}) (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j}
    {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)
    (hspan : Submodule.span Γ(W.variety.X, ⊤) (Set.range cc) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)))
    (hu : ∀ i, IsUnit (cc i)) (hfac : ∀ i, ∃ c ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G, ∃ c' ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W), cc i = c * c')
    (i : Fin mc)
    (q : Ideal (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := Γ(W.variety.X, ⊤)) (Set.range (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)))
      (Set.range cc) (cc i))) [hqP : q.IsPrime]
    (hq : ¬ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.integralClosureOfBlowupAlgebra (A := Γ(W.variety.X, ⊤))
      (Set.range (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank))) (Set.range cc) (cc i))) ≤ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  have : Algebra.FiniteType k Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.finiteType_sections W G.isAffine
  have : IsReduced Γ(W.variety.X, ⊤) := _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isReduced_sections W
  have hc := hfac i
  refine hc.elim fun c hc => ?_
  refine hc.2.elim fun c' hc' => ?_
  have hFG := (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.fg_of_perfectField k Γ(W.variety.X, ⊤) (G.chartIdeal ^ 1 * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ 1) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree G.reesData G.isPolynomialReesData).1
  have hN := hXX k Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.reesData G.isPolynomialReesData hFG (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.smoothOffBoundary_of_goodSetup hSm G)
    c hc.1 c' hc'.1
  refine _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.isRegularLocalRing_of_normalizedChart (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (Set.range cc) (cc i) (hu i) ?_ q hq
  rw [hspan, hc'.2]
  exact hN

theorem _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.exists_chain_of_goodSetup [PerfectField k] (hXX : _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartRegularOffCenter.{u}) (hSm : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesChartSmoothOffBoundary.{u}) {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j}
    {W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} {w : W.variety.X} (G : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w) {mc : ℕ} (cc : Fin mc → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)
    (hspan : Submodule.span Γ(W.variety.X, ⊤) (Set.range cc) = _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)))
    (hu : ∀ i, IsUnit (cc i)) (hfac : ∀ i, ∃ c ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G, ∃ c' ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W), cc i = c * c')
    (mn : Fin mc → ℕ) (nnG : ∀ i, Fin (mn i) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) (mJ : ∀ i, Fin (mn i) → ℕ)
    (JG : ∀ i l, Fin (mJ i l) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)
    (hAP : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsPrincipalOnCharts G.baseIdeal (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _))
    (hOKS : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsCompatibleChain (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _))
    (hReg : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularOverCenter (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _)) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.IsRegularChain G.baseIdeal (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (⟨mc, cc, mn, nnG, mJ, JG⟩ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData _ _) :=
  _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.pieceChain_ok_of_regular G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) _
    (fun _ hx => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.isUnit_of_mem_nonZeroDivisors_fractionRing (A := MvPolynomial (Fin G.rank) Γ(W.variety.X, ⊤)) hx) hOKS hReg hAP
    (fun i q hqP hq => _root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.chart_regular_of_goodSetup hXX hSm G cc hspan hu hfac i q (hqP := hqP) hq)

end

end Desingularization.FunctorialResolution.NormalizedBlowupCharts.TwoBlowupRegularity.ChainSetups
