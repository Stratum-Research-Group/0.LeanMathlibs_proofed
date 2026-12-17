import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RadicalInUnits
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem isStableIdeal_complementIdeal_of_descends (hStability : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (P : Subalgebra k K → Prop) (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByGradedCharts V)
    (hopen : IsOpenIn {R ∈ W | P R} W) (hoff : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → P R)
    (hdesc : ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → P ξ → P z) :
    (c.IsStableIdeal V (complementIdeal V {R ∈ V | P R}) ∧ IsStrictlyStable c V (complementIdeal V {R ∈ V | P R})) ∧ F.G.IsCoveredByGradedCharts {R ∈ V | P R} := by
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hset : {R ∈ V | P R} = V ∩ {R ∈ W | P R} := by
    ext R
    exact ⟨fun h => ⟨h.1, hVW.1 h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hUV : IsOpenIn {R ∈ V | P R} V := by
    refine isOpenIn_of_subset (W := W) ?_ (fun R hR => hR.1)
    rw [hset]
    exact hVar.inter hVW hopen
  have htop := hVar.top hVvar
  have hUne : ({R ∈ V | P R} : BirationalSpace k K).Nonempty := by
    refine ⟨⊤, htop, hoff ⊤ htop ?_⟩
    obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := (hIdealSheaf.at_pt hVV hQV.1 htop).2.2
    rw [hT, ← inv_mul_cancel₀ hf0]
    exact mul_mem_spanIn Algebra.mem_top (Submodule.subset_span hfT)
  have hcl := hStability.compl c hVvar hVi hUV hUne
    (fun z hz p hp ξ hg hξ => ⟨hz, hdesc z hz p hp ξ hg hξ.1 hξ.2⟩)
  refine ⟨⟨⟨⟨hcl.1.1, (hIdealSheaf.compl hVvar hUV hUne).2.2 F.G hVi hcl.2, ?_⟩, ?_⟩, hcl.1⟩, hcl.2⟩
  · intro R hR f hf
    have hfR : f ∈ R := (hIdealSheaf.at_pt hVV hQV.1 hR).1 hf
    have hmem : f ∈ complementIdeal V {R ∈ V | P R} R := by
      refine ⟨hfR, fun R' hR' hle hnU => ⟨hle hfR, fun hU => hnU ⟨hR', hoff R' hR' ?_⟩⟩⟩
      rw [hIdealSheaf.gen hVvar hQV.1 hR hR' hle, ← inv_mul_cancel₀ hU.2.1]
      exact mul_mem_spanIn hU.2.2 (Submodule.subset_span hf)
    exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hmem⟩
  · intro m hm R hR p hp f hf d
    exact hIcl.span.2.2.1 (Submodule.subset_span (hcl.1.2 R hR p (Or.inr ⟨m, hm, hp⟩) f hf d))

theorem exists_logCoordinates_of_isGenericTranslate (hChF : ChainProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hGD : GoodnessDescendsFromGenericTranslate k)
    {K : Type u} [Field K] [Algebra k K] {j} {F : TorusVarietyWithBoundary k K j} {W V : BirationalSpace k K} (c : PresentationChain F V)
    (hW : F.IsNormalizedBlowup W) (hVW : IsOpenIn V W) (hne : V.Nonempty) (hVi : F.G.IsCoveredByGradedCharts V) :
    ∀ z ∈ V, ∀ p, IsMember c z p → ∀ ξ, IsGenericTranslate p.τ z ξ → ξ ∈ V → ∀ C : LogCoordinates ξ (pullback F.X F.π ξ),
      ∃ C' : LogCoordinates z (pullback F.X F.π z), ∃ h : C'.r = C.r, ∀ a, a ∈ C'.Q ↔ (fun i => a (Fin.cast h.symm i)) ∈ C.Q := by
  intro z hz p hp ξ hg hξ C
  have hWv := hModel.var hW
  have hVvar := hVar.openVar K V W hWv.1 hVW hne
  have hVV := isOpenIn_self hVar hVvar
  have hQV : F.IsAdmissibleIdeal V (pullback F.X F.π) := isAdmissibleIdeal_of_subset hWv.2.2.2.1 hVW.1
  have hPt : IsPoint z := by
    obtain ⟨A, hA, hzA, -⟩ := hVar.pt hVvar hz
    exact ⟨A, hA, hzA⟩
  have hat := hIdealSheaf.at_pt hVV hQV.1 hz
  have hle : z ≤ ξ := ((hVar.gen hVvar hz).mp hg.1).2
  obtain ⟨T, -, ⟨f, hfT, hf0⟩, hT⟩ := hat.2.2
  exact (hGD p.τ z ξ (pullback F.X F.π) p.id0 hPt (hChF.mapsCoeffsInto_of_isMember c hVvar hVi hz hp).1 hg hat.1
    ⟨f, hT ▸ Submodule.subset_span hfT, hf0⟩ (hIdealSheaf.gen hVvar hQV.1 hz hξ hle)
    ((hChF.pi c hW hVW hVi).2 z hz p hp).1).2.2.2 C

theorem goodSncLocusInvariant (hChF : ChainProperties k) (hStability : StabilityProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hIdealSheaf : IdealSheafProperties k) (hIcl : IntegralClosureProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) (hGO : GoodLocusIsOpen k) : GoodSncLocusInvariant k := by
  intro K _ _ j F W V c hW hVW hne hVi
  have hWv := hModel.var hW
  have hGOW := hGO K j F W hW
  have hds := exists_logCoordinates_of_isGenericTranslate k hChF hModel hVar hIdealSheaf hGD c hW hVW hne hVi
  have hgood : ∀ R ∈ V, (1 : K) ∈ pullback F.X F.π R → IsLogRegular (pullback F.X F.π) R := by
    intro R hR h1
    obtain ⟨hRX, h1'⟩ := (hWv.2.2.2.2.2 R).mp ⟨hVW.1 hR, h1⟩
    show Nonempty (LogCoordinates R (pullback F.X F.π R))
    rw [hIdealSheaf.pull_self F.var F.idl hRX]
    exact F.reg R hRX h1'
  have hG := isStableIdeal_complementIdeal_of_descends k hStability hModel hVar hIdealSheaf hIcl c (IsLogRegular (pullback F.X F.π)) hW hVW hne hVi hGOW.1 hgood
    (fun z hz p hp ξ hg hξ ⟨C⟩ => by
      obtain ⟨C', -⟩ := hds z hz p hp ξ hg hξ C
      exact ⟨C'⟩)
  have hS := isStableIdeal_complementIdeal_of_descends k hStability hModel hVar hIdealSheaf hIcl c (IsSimpleNormalCrossingsAt (pullback F.X F.π)) hW hVW hne hVi hGOW.2.2
    (fun R hR h1 => by
      obtain ⟨C⟩ := hgood R hR h1
      exact ⟨C, mem_monoid_iff_nonneg_of_one_mem C h1⟩)
    (fun z hz p hp ξ hg hξ ⟨C, hC⟩ => by
      obtain ⟨C', h, hiff⟩ := hds z hz p hp ξ hg hξ C
      refine ⟨C', fun a => (hiff a).trans ((hC _).trans ⟨fun H i => ?_, fun H i => H _⟩)⟩
      simpa using H (Fin.cast h i))
  exact ⟨hG.1, hS.1, hS.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
