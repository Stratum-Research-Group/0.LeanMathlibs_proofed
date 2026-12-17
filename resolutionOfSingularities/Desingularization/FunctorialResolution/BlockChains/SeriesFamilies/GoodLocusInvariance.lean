import Desingularization.SemistableReduction.SeriesFamilies.GoodLocusInvariance
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isStable_complementIdeal_of_isOpen_locus (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (P : Subalgebra k K → Prop) (hW : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByInvariantCharts V)
    (hopen : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | P R} W) (hoff : ∀ R ∈ V, (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R → P R)
    (hdesc : ∀ z ∈ V, ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → P ξ → P z) :
    (c.IsStable V (complementIdeal V {R ∈ V | P R}) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsStrictlyStable c V (complementIdeal V {R ∈ V | P R})) ∧ F.G.IsCoveredByInvariantCharts {R ∈ V | P R} := by
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := restrict_of_subset hWv.2.2.2.1 hVW.1
  have hset : {R ∈ V | P R} = V ∩ {R ∈ W | P R} := by
    ext R
    exact ⟨fun h => ⟨h.1, hVW.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hUV : Desingularization.LogRegularModels.IsOpenSubspace {R ∈ V | P R} V := by
    refine isOpenIn_of_subset (W := W) ?_ (fun R hR => hR.1)
    rw [hset]
    exact hVar.inter hVW hopen
  have htop := hVar.top hVvar
  have hUne : ({R ∈ V | P R} : Desingularization.LogRegularModels.Model k K).Nonempty := by
    refine ⟨⊤, htop, hoff ⊤ htop ?_⟩
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hCoherentIdealProperties.at_pt hVV hQV.1 htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact mul_mem_spanIn Algebra.mem_top (Submodule.subset_span hfT)
  have hcl := hStableIdealSheafProperties.compl c hVvar hVi hUV hUne
    (fun z hz p hp ξ hg hξ => ⟨hz, hdesc z hz p hp ξ hg hξ.1 hξ.2⟩)
  refine ⟨⟨⟨⟨hcl.1.1, (hCoherentIdealProperties.compl hVvar hUV hUne).2.2 F.G hVi hcl.2, ?_⟩, ?_⟩, hcl.1⟩, hcl.2⟩
  · intro R hR f hf
    have hfR : f ∈ R := (hCoherentIdealProperties.at_pt hVV hQV.1 hR).1 hf
    have hmem : f ∈ complementIdeal V {R ∈ V | P R} R := by
      refine ⟨hfR, fun R' hR' hle hnU => ⟨hle hfR, fun hU => hnU ⟨hR', hoff R' hR' ?_⟩⟩⟩
      rw [hCoherentIdealProperties.gen hVvar hQV.1 hR hR' hle, ← inv_mul_cancel₀ hU.2.1]
      exact mul_mem_spanIn hU.2.2 (Submodule.subset_span hf)
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hmem⟩
  · intro m hm R hR p hp f hf d
    exact hIcl.span.2.2.1 (Submodule.subset_span (hcl.1.2 R hR p (Or.inr ⟨m, hm, hp⟩) f hf d))

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.exists_logCoord_of_isGenericTranslate (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hGD : GoodDescendsFromGenericTranslate k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {W V : Desingularization.LogRegularModels.Model k K} (c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F V)
    (hW : F.IsNormalizedBlowupModel W) (hVW : Desingularization.LogRegularModels.IsOpenSubspace V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByInvariantCharts V) :
    ∀ z ∈ V, ∀ p, _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → ∀ C : Desingularization.LogRegularModels.LogCoordinates ξ (Desingularization.LogRegularModels.pullback F.X F.π ξ),
      ∃ C' : Desingularization.LogRegularModels.LogCoordinates z (Desingularization.LogRegularModels.pullback F.X F.π z), ∃ h : C'.r = C.r, ∀ a, a ∈ C'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ C.Q := by
  intro z hz p hp ξ hg hξ C
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (Desingularization.LogRegularModels.pullback F.X F.π) := restrict_of_subset hWv.2.2.2.1 hVW.1
  have hPt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hVar.pt hVvar hz
    exact ⟨A, hA, hzA⟩
  have hat := hCoherentIdealProperties.at_pt hVV hQV.1 hz
  have hle : z ≤ ξ := ((hVar.gen hVvar hz).mp hg.1).2
  obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
  exact (hGD p.τ z ξ (Desingularization.LogRegularModels.pullback F.X F.π) p.id0 hPt (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz hp).1 hg hat.1
    ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ (hCoherentIdealProperties.gen hVvar hQV.1 hz hξ hle)
    ((hChF.pi c hW hVW hVi).2 z hz p hp).1).2.2.2 C

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.goodLocusInvariant (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hStableIdealSheafProperties : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hIcl : IntegralClosureProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) (hGO : GoodLocusIsOpen k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GoodLocusInvariant k := by
  intro K _ _ j F W V c hW hVW hne hVi
  have hWv := hModel.var hW
  have hGoodLocusOpenW := hGO K j F W hW
  have hds := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.exists_logCoord_of_isGenericTranslate k hChF hModel hVar hCoherentIdealProperties hGD c hW hVW hne hVi
  have hgood : ∀ R ∈ V, (1 : K) ∈ Desingularization.LogRegularModels.pullback F.X F.π R → Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := (hWv.2.2.2.2.2 R).mp ⟨hVW.1 hR, h1⟩
    show Nonempty (Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.pullback F.X F.π R))
    rw [hCoherentIdealProperties.pull_self F.var F.idl hRX]
    exact F.reg R hRX h1'
  have hG := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isStable_complementIdeal_of_isOpen_locus k hStableIdealSheafProperties hModel hVar hCoherentIdealProperties hIcl c (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π)) hW hVW hne hVi hGoodLocusOpenW.1 hgood
    (fun z hz p hp ξ hg hξ ⟨C⟩ => by
      obtain ⟨C', -⟩ := hds z hz p hp ξ hg hξ C
      exact ⟨C'⟩)
  have hS := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isStable_complementIdeal_of_isOpen_locus k hStableIdealSheafProperties hModel hVar hCoherentIdealProperties hIcl c (Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π)) hW hVW hne hVi hGoodLocusOpenW.2.2
    (fun R hR h1 => by
      obtain ⟨C⟩ := hgood R hR h1
      exact ⟨C, mem_monoid_iff_nonneg_of_one_mem C h1⟩)
    (fun z hz p hp ξ hg hξ ⟨C, hC⟩ => by
      obtain ⟨C', h, hiff⟩ := hds z hz p hp ξ hg hξ C
      refine ⟨C', fun a => (hiff a).trans ((hC _).trans ⟨fun H i => ?_, fun H i => H _⟩)⟩
      simpa using H (Fin.cast h i))
  exact ⟨hG.1, hS.1, hS.2⟩

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
