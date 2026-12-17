import Desingularization.SemistableReduction.SeriesFamilies.GaussPointUniqueness
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.InvariantGaussPoint
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace GaussPoints
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isNormalVariety_and_exists_hasCenter_of_isGaussPoint (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k) (hM : NormalizedBlowupModelProperties k)
    {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hW : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hInv : F.G.IsCoveredByInvariantCharts V) {w η : Desingularization.LogRegularModels.SeminormPoint k K} (hwt : w ∈ F.tube V)
    (hg : c.IsGaussPoint w η) : Desingularization.LogRegularModels.IsNormalVariety V ∧ ∃ z ∈ V, w.HasCenter z ∧ ∃ l, c.IsPresentationWordAt z l ∧ η.R ∈ Desingularization.LogRegularModels.spec z ∧
      (∀ f ∈ z, η.v f = gaussNorm w.v ((composeList l).τ f)) ∧ ∃ ξ ∈ Desingularization.LogRegularModels.spec z, η.HasCenter ξ := by
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, ξ0, hξ0, hc0⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.exists_gaussPoint hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l, hl⟩ := hC.word_ex c hVv hz
  have hg0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_of_gaussFormula hV c hVv hz hwz hηR0 hl (hv0 l hl)
  obtain rfl : η = η0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_unique hA hC hG hV hP c hVv hInv hz hwz hg hg0
  exact ⟨hVv, z, hz, hwz, l, hl, hηR0, hv0 l hl, ξ0, hξ0, hc0⟩
end GaussPoints

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.gaussPointUnique_of_gaussNormProperties (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k := by
  intro K _ _ j F W V c hW hVW hInv w hwt
  obtain ⟨z, hz, hwz⟩ := hwt.2.2
  have hVv : Desingularization.LogRegularModels.IsNormalVariety V := hV.openVar K V W (hM.var hW).1 hVW ⟨z, hz⟩
  obtain ⟨η0, hηR0, hv0, _, _, _⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.exists_gaussPoint hA hC hG hB hV c hVv hInv hz hwz
  obtain ⟨l0, hl0⟩ := hC.word_ex c hVv hz
  have hg0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_of_gaussFormula hV c hVv hz hwz hηR0 hl0 (hv0 l0 hl0)
  refine ⟨⟨η0, hg0, fun η' hg' => _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_unique hA hC hG hV hP c hVv hInv hz hwz hg' hg0⟩, ?_⟩
  intro η hg
  obtain ⟨_, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isNormalVariety_and_exists_hasCenter_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain ⟨ht, hn⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.mem_tube_and_idealNorm_eq hA hC hG hB hV hP hM hI hIc hSt c hW hVW hVv hInv hwt hz hwz hl hηR hξz hηξ hv
  refine ⟨ht, hn, fun ξ' hξ' hηξ' p hp f hf => ?_⟩
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  rw [GaussPoints.gaussNorm_eq_gaussNorm_valuation]
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussNorm_expand_eq_of_isMember hA hC hG hV c hVv hInv hz (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) hwz hl hξz
    (GaussPoints.isNoetherianRing_of_mem hB hV hVv hξV) hηξ hv hp f hf

namespace GaussPoints
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussFormula_and_isGenericTranslate (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → ∀ z ∈ V, ∀ ξ ∈ V, w.HasCenter z → η.HasCenter ξ →
    ∀ l, c.IsPresentationWordAt z l → (∀ f ∈ z, η.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm w ((composeList l).τ f)) ∧ IsGenericTranslate (composeList l).τ z ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg z' hz' ξ' hξ' hwz' hηξ' l' hl'
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isNormalVariety_and_exists_hasCenter_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  obtain rfl : z' = z := hP.cen_uniq hVv hz' hz hwz' hwz
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  have hform := (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.mem_spec_and_gaussFormula_of_isGaussPoint hA hC hG hV hP c hVv hInv hz hwz hg).2 l' hl'
  refine ⟨fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_valuation]; exact hform f hf, ?_⟩
  exact hG.gen (composeList l').τ (GaussPoints.isNoetherianRing_of_mem hB hV hVv hz) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.preservesCoeffs_composeList_of_isPresentationWordAt hA hC c hVv hInv hz hl').2 hwz hηξ hξz
    (fun f hf => by rw [GaussPoints.gaussNorm_eq_gaussNorm_valuation]; exact hform f hf)
end GaussPoints

namespace GaussPoints
theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isInvariantPoint_of_isGaussPoint (hA : CoeffSpanProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hG : GaussNormProperties k) (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} {W : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V), F.IsNormalizedBlowupModel W → Desingularization.LogRegularModels.IsOpenSubspace V W → F.G.IsCoveredByInvariantCharts V → ∀ w ∈ F.tube V, ∀ η, c.IsGaussPoint w η → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsInvariantPoint c η.R ∧ c.IsGaussPoint η η ∧
    ∀ ξ ∈ V, η.HasCenter ξ → _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsInvariantPoint c ξ := by
  intro K _ _ j F V W c hW hVW hInv w hwt η hg
  obtain ⟨hVv, z, hz, hwz, l, hl, hηR, hv, ξ, hξz, hηξ⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isNormalVariety_and_exists_hasCenter_of_isGaussPoint hA hC hG hB hV hP hM c hW hVW hInv hwt hg
  have hξV : ξ ∈ V := ((hV.gen hVv hz).mp hξz).1
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isInvariantPoint_valuationRing hA hC hG hB hV hP c hVv hInv hz hwz hl hηR hξz hηξ hv,
    _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isGaussPoint_self hA hC hG hB hV c hVv hInv hz hwz hl hηR hξz hηξ hv, fun ξ' hξ' hηξ' => ?_⟩
  obtain rfl : ξ' = ξ := hP.cen_uniq hVv hξ' hξV hηξ' hηξ
  exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isInvariantPoint_of_hasCenter_of_gaussNorm_eq hA hC hG hB hV c hVv hInv hz hwz hl hξz hηξ hv
end GaussPoints

end Desingularization.SemistableReduction.BallFamilies
