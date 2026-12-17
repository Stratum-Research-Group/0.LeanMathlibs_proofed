import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.TrivialGrading
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionBlowupFrame
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.KrullAndTubeAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization 

open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

section
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂] [FaithfulSMul Λ K]
variable {mm : ℕ} {tt : Fin mm → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup.radiusTorsor_normalizedBlowup_eq (hb : ChartAxioms Λ) (hgr : GradingProperties Λ) (hv : VarietyProperties Λ) (hm : ModelProperties Λ) (hk : KrullDomainProperty Λ) (hnf : NormalizationFinite Λ)
    (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hPr : ∀ R ∈ F.X, IsPrincipalAt F.π R)
    {JU JV : IdealSheaf Λ K} (hJU : F.IsAdmissibleIdeal F.X JU) (hJV : F.IsAdmissibleIdeal F.X JV) {U Vc : PointSpace Λ K}
    (hUo : IsOpenSubspace U (normalizedBlowup F.X JU)) (hUinv : F.G.IsCoveredByHomogeneousCharts U)
    (hVo : IsOpenSubspace Vc (normalizedBlowup F.X JV)) (hVne : Vc.Nonempty) (hVinv : F.G.IsCoveredByHomogeneousCharts Vc)
    {mc : IdealSheaf Λ K} (hmc : IsCoherentIdeal U mc) (hVeq : Vc = normalizedBlowup U mc) {r : ℕ} (hr : 0 < r) {T : K₂}
    (hT : Transcendental K T) (hTK : IntermediateField.adjoin K {T} = ⊤) :
    IsCoherentIdeal (radiusTorsor F U r T) (pullToExtension U mc) ∧ radiusTorsor F Vc r T = normalizedBlowup (radiusTorsor F U r T) (pullToExtension U mc) := by
  have : FaithfulSMul Λ K₂ := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := Λ) (K := K)
  have hUne : U.Nonempty := by
    obtain ⟨R, hR⟩ := hVne
    rw [hVeq] at hR
    obtain ⟨R₀, hR₀, -⟩ := hR
    exact ⟨R₀, hR₀⟩
  have hHU := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.radiusTorsorHypotheses_normalizedBlowup hb hv hm hI hN F hPr hJU hUo hUne hUinv hr
  have hHV := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.radiusTorsorHypotheses_normalizedBlowup hb hv hm hI hN F hPr hJV hVo hVne hVinv hr
  have hHV0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.radiusTorsorHypotheses_forgetGrading hHV
  have hUvar : IsNormalVariety U := hv.openVar K U _ (hN.var F.var hJU.1).1 hUo hUne
  have hUover : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X := fun R hR => (hN.var F.var hJU.1).2.1.1 R (hUo.1 hR)
  have hTUvar : IsNormalVariety (radiusTorsor F U r T) :=
    radiusTorsorIsVariety_of_krullDomainProperty (k := Λ) hb hgr hm hk hnf K j F _ U (frameBoundaryIdeal F) unitIdeal r hHU K₂ T hT hTK
  have htr := radiusTorsorRestrictMemSpecOfMemChart_of_krullDomainProperty (k := Λ) hb hk
  have trU : ∀ A n₁ n₂, IsRadiusTorsorChartData F.G U (frameBoundaryIdeal F) unitIdeal A n₁ n₂ → ∀ R' ∈ spec (radiusTorsorChart A n₁ n₂ r T),
      comapBase (K := K) R' ∈ spec A := fun A n₁ n₂ hD R' hR' =>
    htr K j F _ U (frameBoundaryIdeal F) unitIdeal r hHU K₂ T hT hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'
  have trV : ∀ A n₁ n₂, IsRadiusTorsorChartData (trivialGrading : TorusGrading Λ K 0) Vc (frameBoundaryIdeal F) unitIdeal A n₁ n₂ →
      ∀ R' ∈ spec (radiusTorsorChart A n₁ n₂ r T), comapBase (K := K) R' ∈ spec A := fun A n₁ n₂ hD R' hR' =>
    htr K 0 (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.forgetTorus F) _ Vc (frameBoundaryIdeal F) unitIdeal r hHV0 K₂ T hT hTK R' ⟨A, n₁, n₂, hD, hR'⟩ A n₁ n₂ hD hR'
  have setup : ∀ R₀ ∈ U, ∃ (A : Subalgebra Λ K) (n₁ n₂ : K) (S : Set K),
      IsRadiusTorsorChartData F.G U (frameBoundaryIdeal F) unitIdeal A n₁ n₂ ∧ R₀ ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A mc S ∧ (∀ s ∈ S, s ≠ 0) ∧
      S.Nonempty := by
    intro R₀ hR₀
    obtain ⟨A, n₁, n₂, hD, hRA⟩ := RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F _ U (frameBoundaryIdeal F) unitIdeal r hHU R₀ hR₀
    obtain ⟨S, hSf, hSA, ⟨f, hfS, hf0⟩, hS⟩ := hmc A hD.1 hD.2.2.1
    refine ⟨A, n₁, n₂, S \ {0}, hD, hRA, hSf.sdiff, ⟨fun x hx => hSA hx.1, fun R hR => ?_⟩,
      fun s hs h => hs.2 h, ⟨f, hfS, hf0⟩⟩
    rw [hS R hR, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.spanIn_sdiff_zero]
  have blcD : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G U (frameBoundaryIdeal F) unitIdeal A n₁ n₂ → S.Finite →
      IsGeneratedOn A mc S → ∀ t ∈ S, t ≠ 0 → IsRadiusTorsorChartData (trivialGrading : TorusGrading Λ K 0) Vc (frameBoundaryIdeal F) unitIdeal (normalizedBlowupChart A S t) n₁ n₂ := by
    intro A n₁ n₂ S hD hSf hSg t ht ht0
    obtain ⟨hA, -, hAU, hn₁, hn₂, -, -, hgn⟩ := hD
    refine ⟨(hN.blc_chart (s := t) hA hSf).1, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.trivialGrading_inv _, fun R hR => ?_, ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₁,
      ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t hn₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.trivialGrading_hom _, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.TrivialGrading.trivialGrading_hom _, fun R hR => ⟨?_, ?_⟩⟩
    · rw [hVeq]; exact ((hN.charts hUvar hAU hSg).2 ⟨t, ht, ht0, hR⟩).1
    · have hloc := (hb.spec_iff.1 hR).1
      have hAR : A ≤ R := (ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t).trans (RadiusTorsor.le_of_mem_spec hR)
      obtain ⟨R₁, ⟨hR₁A, hd⟩, -⟩ := hb.centre hloc hAR
      show pullback F.X F.π R = _
      rw [← hI.pull_pull F.var hUvar hUover hloc ⟨R₁, hAU hR₁A, hd⟩]
      exact ToricExtensionNormalizedBlowup.pullback_eq_spanIn_of_mem_normalizedBlowupChart hb hI hUvar hAU (fun R hR => (hgn R hR).1) hR
    · have hloc := (hb.spec_iff.1 hR).1
      obtain ⟨R₁, ⟨hR₁A, hd⟩, -⟩ :=
        hb.centre hloc ((ToricExtensionNormalizedBlowup.le_normalizedBlowupChart A S t).trans (RadiusTorsor.le_of_mem_spec hR))
      have hu : IsUnitIn R₁ n₂ := RadiusTorsor.isUnitIn_of_one_mem_spanIn (RadiusTorsor.le_of_mem_spec hR₁A hn₂)
        (by rw [← (hgn R₁ hR₁A).2]; exact R₁.one_mem)
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.spanIn_singleton_eq_of_isUnitIn (LaurentAdjoin.isUnitIn_of_le hd.1 hu)]; rfl
  have genC : ∀ (A : Subalgebra Λ K) n₁ n₂ (S : Set K), IsRadiusTorsorChartData F.G U (frameBoundaryIdeal F) unitIdeal A n₁ n₂ → IsGeneratedOn A mc S →
      IsGeneratedOn (radiusTorsorChart A n₁ n₂ r T) (pullToExtension U mc) (algebraMap K K₂ '' S) := by
    intro A n₁ n₂ S hD hSg
    refine ⟨?_, fun R'' hR'' => ?_⟩
    · rintro _ ⟨f, hf, rfl⟩; exact RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A n₁ n₂ r T ⟨f, hSg.1 hf, rfl⟩
    · have hRA := trU A n₁ n₂ hD R'' hR''
      have hRX := hD.2.2.1 hRA
      have hloc : IsLocalSubalgebra (comapBase (K := K) R'') := (hb.spec_iff.1 hRA).1
      exact ToricExtensionNormalizedBlowup.pullToExtension_eq_of_dominates_unique hRX (RadiusTorsor.dominates_refl _)
        (fun R₃ hR₃ hd₃ => hv.dom_eq hUvar hR₃ hRX hloc hd₃ (RadiusTorsor.dominates_refl _)) (hSg.2 _ hRA)
  have specC : ∀ (A : Subalgebra Λ K) n₁ n₂, IsRadiusTorsorChartData F.G U (frameBoundaryIdeal F) unitIdeal A n₁ n₂ →
      spec (radiusTorsorChart A n₁ n₂ r T) ⊆ radiusTorsor F U r T := fun A n₁ n₂ hD R' hR' => ⟨A, n₁, n₂, hD, hR'⟩
  have heq : radiusTorsor F Vc r T = normalizedBlowup (radiusTorsor F U r T) (pullToExtension U mc) := by
    ext R'
    constructor
    · rintro ⟨A, m₁, m₂, hD, hR'⟩
      have hRA := trV A m₁ m₂ (torsorData_trivialGrading hD) R' hR'
      have hRV : comapBase (K := K) R' ∈ Vc := hD.2.2.1 hRA
      have hRV' := hRV
      rw [hVeq] at hRV'
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := id hRV'
      obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, -, -⟩ := setup R₀ hR₀
      obtain ⟨t, ht, ht0, hRB⟩ := (hN.charts hUvar hD₀.2.2.1 hSg).1
        ⟨hRV', (RadiusTorsor.le_of_mem_spec hR₀A).trans hd₀.1⟩
      have hR'B := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHV0 hT hTK (torsorData_trivialGrading hD) (blcD A₀ n₁ n₂ S hD₀ hSf hSg t ht ht0) hR' hRB
      rw [← Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.normalizedBlowupChart_radiusTorsorChart hb] at hR'B
      exact ((hN.charts hTUvar (specC A₀ n₁ n₂ hD₀) (genC A₀ n₁ n₂ S hD₀ hSg)).2
        ⟨_, ⟨t, ht, rfl⟩, (map_ne_zero _).2 ht0, hR'B⟩).1
    · intro hR'n
      obtain ⟨R₁', hR₁', -, -, -, -, -, -, hdom⟩ := id hR'n
      obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR₁'
      have hR₀ := trU A₁ p₁ p₂ hD₁ R₁' hR₁s
      obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, hS0, -⟩ := setup _ (hD₁.2.2.1 hR₀)
      have hR₁C := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHU hT hTK hD₁ hD₀ hR₁s hR₀A
      obtain ⟨s, ⟨t, ht, rfl⟩, -, hR'B⟩ := (hN.charts hTUvar (specC A₀ n₁ n₂ hD₀) (genC A₀ n₁ n₂ S hD₀ hSg)).1
        ⟨hR'n, (RadiusTorsor.le_of_mem_spec hR₁C).trans hdom.1⟩
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorGenerator.normalizedBlowupChart_radiusTorsorChart hb] at hR'B
      have hbD := blcD A₀ n₁ n₂ S hD₀ hSf hSg t ht (hS0 t ht)
      have hRB := trV _ n₁ n₂ hbD R' hR'B
      have hRV : comapBase (K := K) R' ∈ Vc := hbD.2.2.1 hRB
      obtain ⟨A, m₁, m₂, hD, hRA⟩ :=
        RadiusTorsor.radiusTorsorChartsCover_of_gradingProperties (k := Λ) hb hgr K j F _ Vc (frameBoundaryIdeal F) unitIdeal r hHV _ hRV
      exact ⟨A, m₁, m₂, hD, LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHV0 hT hTK hbD (torsorData_trivialGrading hD) hR'B hRA⟩
  refine ⟨hI.loc (fun R' hR' => ?_), heq⟩
  obtain ⟨A₁, p₁, p₂, hD₁, hR₁s⟩ := hR'
  have hR₀ := trU A₁ p₁ p₂ hD₁ R' hR₁s
  obtain ⟨A₀, n₁, n₂, S, hD₀, hR₀A, hSf, hSg, hS0, ⟨f, hf⟩⟩ := setup _ (hD₁.2.2.1 hR₀)
  have hR'C := LaurentAdjoin.mem_spec_radiusTorsorChart_of_comapBase_mem_spec hb hk hnf hHU hT hTK hD₁ hD₀ hR₁s hR₀A
  obtain ⟨-, -, -, -, -, -, -, -, -, hND, hMono⟩ := id hHU
  obtain ⟨h₁, h₂, -, -⟩ := RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD₀ (hb.top hD₀.1.2.1)
  have hq : n₁ / n₂ ∈ A₀ := hb.mem_local.2 (fun R hR => (RadiusTorsor.ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD₀ hR).2.2.1)
  exact ⟨_, _, RadiusTorsor.isNormalAffineChart_radiusTorsorChart hnf hD₀.1 h₁ h₂ hr hq hTK, hR'C, genC A₀ n₁ n₂ S hD₀ hSg,
    ⟨_, ⟨f, hf, rfl⟩, (map_ne_zero _).2 (hS0 f hf)⟩⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.RadiusTorsorBlowup
