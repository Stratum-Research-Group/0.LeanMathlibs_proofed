import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InvariantGaussPoints
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace GaussPoints
variable {k : Type u} [Field k]

theorem isNormalSeparatedVariety_and_exists_center_of_isGaussPoint (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V W : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hInv : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (hwt : w ∈ F.tube V)
    (hg : c.IsGaussPoint w η) : IsNormalSeparatedVariety V ∧ ∃ z ∈ V, w.HasCenterOn z ∧ ∃ l, c.IsPresentationWordAt z l ∧ η.R ∈ spec z ∧
      (∀ f ∈ z, η.v f = gaussNorm w.v ((wordExpansion l).τ f)) ∧ ∃ ξ ∈ spec z, η.HasCenterOn ξ := by
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, ξ0, hξ0, hc0⟩ := exists_point_eq_gaussNorm_wordExpansion hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hg0 := isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl (hv0 l hl)
  obtain rfl : η = η0 := eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg hg0
  exact ⟨hVv, z, hz, hwz, l, hl, hηR0, hv0 l hl, ξ0, hξ0, hc0⟩
end GaussPoints

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussPointExistsUnique_of_stabilityProperties (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hSt : StabilityProperties k) : GlobalPresentations.GaussPointExistsUnique k := by
  intro K _ _ j F W V c hW hVW hInv w hwt
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : IsNormalSeparatedVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, _, _, _⟩ := GaussPoints.exists_point_eq_gaussNorm_wordExpansion hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l0, hl0⟩ := hC.word_ex c hVv hz
  have hg0 := GaussPoints.isGaussPoint_of_eq_gaussNorm hV c hVv hz hwz hηR0 hl0 (hv0 l0 hl0)
  refine ⟨⟨η0, hg0, fun η' hg' => GaussPoints.eq_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg' hg0⟩, ?_⟩
  intro η hg
  obtain ⟨_, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain ⟨ht, hn⟩ := GaussPoints.mem_tube_and_idealNorm_eq hA hC hG hB hV hP hM hI hIc hSt c hW hVW hVv hInv hwt hz hwz hl hηR hξz hηξ hv
  refine ⟨ht, hn, fun ξ' hξ' hηξ' p hp f hf => ?_⟩
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]
  exact GaussPoints.gaussNorm_expansion_eq_at_center_of_isMember hA hC hG hV c hVv hInv hz (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) hwz hl hξz
    (GaussPoints.isNoetherianRing_of_mem hB hV hVv hξV) hηξ hv hp f hf

theorem GaussPoints.gaussNorm_eq_and_isGenericTranslate (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenterOn z → η.HasCenterOn ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w ((wordExpansion l).τ f)) ∧ IsGenericTranslate (wordExpansion l).τ z ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg z' hz' ξ' hξ' hwz' hηξ' l' hl'
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain rfl : z' = z := hP.cen_uniq hVv hz' hz hwz' hwz
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  have hform := (GaussPoints.support_mem_spec_and_eq_gaussNorm_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg).2 l' hl'
  refine ⟨fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf, ?_⟩
  exact hG.gen (wordExpansion l').τ (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) (GaussPoints.preserves_wordExpansion_and_forall_mem hA hC c hVv hInv hz hl').2 hwz hηξ hξz
    (fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_toFun]; exact hform f hf)

theorem GaussPoints.isInvariantPoint_and_isGaussPoint_self (hA : PowerSeriesMapProperties k) (hC : ChainProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} {W : BirationalSpace k K} (c : PresentationChain F V), F.IsNormalizedBlowup W → IsOpenIn V W → F.G.IsCoveredByGradedCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenterOn ξ → IsInvariantPoint c ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := GaussPoints.isNormalSeparatedVariety_and_exists_center_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  refine ⟨GaussPoints.isInvariantPoint_support hA hC hG hB hV hP c hVv hInv hz hwz hl hηR hξz hηξ hv,
    GaussPoints.isGaussPoint_self hA hC hG hB hV c hVv hInv hz hwz hl hηR hξz hηξ hv, fun ξ' hξ' hηξ' => ?_⟩
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  exact GaussPoints.isInvariantPoint_of_hasCenter hA hC hG hB hV c hVv hInv hz hwz hl hξz hηξ hv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
