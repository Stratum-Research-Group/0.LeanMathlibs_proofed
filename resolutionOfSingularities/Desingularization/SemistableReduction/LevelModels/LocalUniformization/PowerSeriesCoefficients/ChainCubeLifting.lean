import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeModelSpacePoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeVariableExpansion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeFieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem coeff_mem_closure_of_coeff_generators_mem {σ : Type} (τ : K' →ₐ[k] MvPowerSeries σ K') (h0 : ∀ f, constantCoeff (τ f) = f) (S : Set K')
    (hS : ∀ x ∈ S, ∀ d, coeff d (τ x) ∈ Subfield.closure S) : ∀ f ∈ Subfield.closure S, ∀ d, coeff d (τ f) ∈ Subfield.closure S := by
  classical
  intro f hf
  induction hf using Subfield.closure_induction with
  | mem x hx => exact hS x hx
  | one =>
    intro d
    rw [map_one, coeff_one]
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact Subfield.add_mem _ (hx d) (hy d)
  | neg x _ hx =>
    intro d
    rw [map_neg, map_neg]
    exact Subfield.neg_mem _ (hx d)
  | inv x _ hx =>
    by_cases hx0 : x = 0
    · intro d
      rw [hx0, inv_zero, map_zero, map_zero]
      exact Subfield.zero_mem _
    · let F₀ : MvPowerSeries σ (Subfield.closure S) := fun d => ⟨coeff d (τ x), hx d⟩
      have hF : MvPowerSeries.map (Subfield.subtype _) F₀ = τ x := by
        ext d
        rw [coeff_map]
        rfl
      have hc : constantCoeff F₀ ≠ 0 := by
        intro h
        apply hx0
        rw [← h0 x, ← hF, constantCoeff_map, h, map_zero]
      have e1 : τ x * MvPowerSeries.map (Subfield.subtype _) F₀⁻¹ = 1 := by
        rw [← hF, ← map_mul, MvPowerSeries.mul_inv_cancel _ hc, map_one]
      have e2 : τ x * τ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
      have hne : τ x ≠ 0 := by
        intro h
        rw [h, zero_mul] at e2
        exact zero_ne_one e2
      intro d
      rw [mul_left_cancel₀ hne (e2.trans e1.symm), coeff_map]
      exact (coeff d F₀⁻¹).2
  | mul x y _ _ hx hy =>
    intro d
    rw [map_mul, coeff_mul]
    exact Subfield.sum_mem _ fun q _ => Subfield.mul_mem _ (hx _) (hy _)

theorem coeff_mem_closure_of_extendsPresentationFixingVars {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation vk K} {p' : LocalPresentation vk K'} (h : ExtendsPresentationFixingVars i v p p') (K₀ : Subfield K)
    (hp : ∀ f ∈ K₀, ∀ d, coeff d (p.τ f) ∈ K₀) :
    ∀ f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v), ∀ d,
      coeff d (p'.τ f) ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) := by
  classical
  obtain ⟨⟨hN, -, -, hind⟩, hv⟩ := h
  refine coeff_mem_closure_of_coeff_generators_mem p'.τ p'.id0 _ ?_
  rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩) d
  · obtain ⟨_, e⟩ := hind ⟨g, Algebra.mem_top⟩ d
    have e' : coeff d (p'.τ (i g)) = i (coeff (Finsupp.equivMapDomain (finCongr hN) d) (p.τ g)) := e
    rw [e']
    exact Subfield.subset_closure (Or.inl ⟨_, hp g hg _, rfl⟩)
  · rw [hv, coeff_C]
    split_ifs
    · exact Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
    · exact Subfield.zero_mem _

theorem coeff_mem_closure_of_isTorusPresentation (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) {ι : Type} [Fintype ι] (i : K →ₐ[k] K') (v : ι → K') {j j' : ℕ} (G : TorusGrading vk K j)
    (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι) {tor : LocalPresentation vk K} {tor' : LocalPresentation vk K'}
    (hpc : ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) (ht : IsTorusPresentation G tor)
    (ht' : IsTorusPresentation G' tor') (K₀ : Subfield K) (hp : ∀ f ∈ K₀, ∀ d, coeff d (tor.τ f) ∈ K₀) :
    ∀ f ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v), ∀ d,
      coeff d (tor'.τ f) ∈ Subfield.closure ((i : K → K') '' (K₀ : Set K) ∪ Set.range v) := by
  classical
  obtain ⟨-, -, hN, hτ⟩ := ht
  obtain ⟨-, -, hN', hτ'⟩ := ht'
  refine coeff_mem_closure_of_coeff_generators_mem tor'.τ tor'.id0 _ ?_
  rintro x (⟨g, hg, rfl⟩ | ⟨a, rfl⟩) d
  · rw [TorusCommutationLiftsToCube.expansion_map_eq_rename_mapCoeffs i v G G' σ tor tor' hPowerSeriesExtension hpc hN hN' hτ hτ' g]
    by_cases hd : ∃ d₀, d = Finsupp.embDomain (TorusCommutationLiftsToCube.baseVarEmbedding σ hN hN') d₀
    · obtain ⟨d₀, rfl⟩ := hd
      rw [coeff_embDomain_rename, TorusCommutationLiftsToCube.coeff_mapCoeffs]
      exact Subfield.subset_closure (Or.inl ⟨_, hp g hg _, rfl⟩)
    · rw [TorusCommutationLiftsToCube.coeff_rename_eq_zero_of_forall_ne_embDomain _ _ _ hd]
      exact Subfield.zero_mem _
  · rw [TorusCommutationLiftsToCube.expansion_cubeVariable i v G G' σ tor' hpc hN' hτ' a, coeff_C_mul, map_add, coeff_one, coeff_X]
    refine Subfield.mul_mem _ (Subfield.subset_closure (Or.inr ⟨a, rfl⟩)) (Subfield.add_mem _ ?_ ?_) <;>
    · split_ifs
      · exact Subfield.one_mem _
      · exact Subfield.zero_mem _
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube

namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem chainLiftsToCube_of_chainProperties (hLF : FamilyLiftsToCube vk) (hIC : CommutationLiftsToCube vk) (hTC : TorusCommutationLiftsToCube vk) (hU : LogSubmersiveLiftsToCube vk)
    (hCen : CubePointLiesOverUniquePoint vk) (hGood : CubeOverGoodPointIsGood vk) (hTor : TorusPresentationProperties vk) (hChF : ChainProperties vk) (hKeep : CoeffPreservationProperties vk) (hBase : SpecLocalizationProperties vk)
    (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hIcl : IntegralClosureOfIdealProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) : ChainLiftsToCube vk := by
  intro A K' _ _ i ι _ v N j' F' σ hv hX hπ hwt
  have hEF : Algebra.EssFiniteType k K' := by
    obtain ⟨⟨s, -, ⟨A₀, hA₀⟩, hch, -⟩, -⟩ := F'.var
    obtain ⟨⟨t, ht⟩, hfrac, -⟩ := hch A₀ hA₀
    rw [Algebra.essFiniteType_iff]
    have hsub : ∀ z ∈ A₀, z ∈ Algebra.adjoin k (t : Set K') := fun z hz => by
      rw [← ht] at hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx => exact Algebra.subset_adjoin hx
      | algebraMap c => exact Subalgebra.algebraMap_mem _ (c : k)
      | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
    refine ⟨t, fun x => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    refine ⟨b, hsub b hb, isUnit_iff_ne_zero.2 hb0, ?_⟩
    rw [div_mul_cancel₀ a hb0]
    exact hsub a ha
  obtain ⟨tor', htor'⟩ := hTor.ex F'.G hEF
  obtain ⟨M', hM'⟩ := exists_forall₂ A.c.M (hLF A i ι v N F' hv hX hπ)
  have hpt : ∀ R' ∈ F'.X, ∃ R ∈ A.F.X, ∃ g, A.F.π R = span R {g} ∧ g ∈ R ∧ g ≠ 0 ∧
      Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ R' ∈ spec (cubeChartOfGenerator i R g v N) ∧ (∀ a, v a ∈ R') ∧ CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) ∧
      Dominates (R'.comap (i.restrictScalars vk.integer)) R ∧ pullbackIdeal i A.F.X A.F.π R' = span R' {i g} := fun R' hR' =>
    exists_point_below_of_mem_cubeModelSpace hCen hIdealSheafProperties hVar A i ι v N hv (hX ▸ hR')
  have hlift : ∀ m' ∈ M', ∃ m ∈ A.c.M, ∀ R' ∈ F'.X, ∀ R ∈ A.F.X, CommutativeAlgebra.IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) →
      Dominates (R'.comap (i.restrictScalars vk.integer)) R → ∀ q' ∈ m'.presentationsAt R', ∃ q ∈ m.presentationsAt R, ExtendsPresentationFixingVars i v q q' := by
    intro m' hm'
    obtain ⟨m, hm, h⟩ := forall₂_mem_right hM' hm'
    refine ⟨m, hm, fun R' hR' R hR hloc hdom q' hq' => ?_⟩
    obtain ⟨q, hq, hI⟩ := (h.1 R' hR').1 q' hq'
    rw [hChF.at_dom m A.F.var hR hloc hdom] at hq
    exact ⟨q, hq, hI⟩
  obtain ⟨K₀, hK₀, htorL, hfamL, hcompL, hcommTL, hcommL⟩ := A.c.lev
  have hiK : ∀ f ∈ K₀, i f ∈ Subfield.closure ((i : A.K → K') '' (K₀ : Set A.K) ∪ Set.range v) :=
    fun f hf => Subfield.subset_closure (Or.inl ⟨f, hf, rfl⟩)
  have hvK : ∀ a, v a ∈ Subfield.closure ((i : A.K → K') '' (K₀ : Set A.K) ∪ Set.range v) :=
    fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  refine ⟨{ tor := tor', isTor := htor', M := M', πst := ?_, rad := ?_, commT := ?_,
             comm := ?_, unit := ?_,
             lev := ⟨Subfield.closure ((i : A.K → K') '' (K₀ : Set A.K) ∪ Set.range v), isFieldOfDefinition_cube vk i ι v N hv K₀ hK₀,
               coeff_mem_closure_of_isTorusPresentation hPowerSeriesExtension i v A.F.G F'.G σ hwt A.c.isTor htor' K₀ htorL, ?_, ?_, ?_, ?_⟩ }, hM'.imp (fun _ _ h => h.1)⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := forall₂_mem_right hM' hm'
    exact h.2.1
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := forall₂_mem_right hM' hm'
    exact h.2.2.1
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI |>.1
  · refine pairwise_of_forall₂ hM' A.c.comm (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact (hIC i ι v N R R' p q p' q' hv hdom.1 (hS R hR p hp q hq) hIp hIq).1
  · intro m' hm' R' hR' q' hq' hUq
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, hgR, hg, hg0, hdom, hspec, -, hloc, hdom2, hpull⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    have hqT : q.T ∈ R := (hChF.mapsCoeffsInto_of_isMember A.c A.F.var A.F.inv hR (Or.inr ⟨m, hm, hq⟩)).2.1
    have hUq0 : IsUnitIn R q.T := isUnitIn_of_dominates_map i hqT hdom (by rw [← radius_eq_of_extendsPresentationFixingVars i v hI]; exact hUq)
    have hLS0 : LogSubmersive A.F.π R (expansionOfList [A.c.tor, q]) :=
      (logSubmersive_congr (hIdealSheafProperties.pull_self A.F.var A.F.idl hR)).1 (A.c.unit m hm R hR q hq hUq0)
    have hPtR : IsPoint R := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt A.F.var hR
      exact ⟨B, hB, hRB⟩
    have hπ' : pullback F'.X F'.π R' = F'.π R' := hIdealSheafProperties.pull_self F'.var F'.idl hR'
    have hπg : pullback F'.X F'.π R' = span R' {i g} := by rw [hπ', hπ, hpull]
    have hGood' : HasLogCoordinates (pullback F'.X F'.π) R' :=
      hGood i ι v N R A.F.π g (pullback F'.X F'.π) hv hPtR hg hg0 hgR (hasLogCoordinates_of_logSubmersive hLS0) R' hspec hdom hπg
    have hPt' : IsPoint R' := by
      obtain ⟨B, hB, hRB, -⟩ := hVar.pt F'.var hR'
      exact ⟨B, hB, hRB⟩
    have hTorusMapsCoeffs : MapsCoeffsInto tor'.τ R' := hTor.keeps_sp htor' F'.inv R' hR'
    have hKq : MapsCoeffsInto q'.τ R' := by
      obtain ⟨l, rfl, hl'⟩ := (hChF.at_iff m' F'.var hR').1 hq'
      obtain ⟨-, -, halg, -⟩ := m'.chart l
      exact hKeep.kloc (m'.p l).τ (m'.p l).id0 (hKeep.kalg halg).1 (hBase.spec_iff.1 hl').2
    have hsub : F'.π R' ⊆ R' := (hIdealSheafProperties.at_pt (isOpenSubspace_self hVar F'.var) F'.idl hR').1
    have hKπ : MapsCoeffsInto tor'.τ (F'.π R') := (hTor.invIdl_iff htor' F'.inv F'.idl).1 F'.πinv R' hR'
    obtain ⟨m₀, -, hm₀⟩ := forall₂_mem_right hM' hm'
    have hst := hm₀.2.1 R' hR' q' hq'
    have hRad : ∀ f ∈ pullback F'.X F'.π R', HasCoeffsIn (radical R' (pullback F'.X F'.π R')) (tor'.τ f) ∧
        HasCoeffsIn (radical R' (pullback F'.X F'.π R')) (q'.τ f) := by
      intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hπ'] at hf ⊢
        have h1 := hKπ f hf d
        exact ⟨hsub h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
      · have hsub' : pullback F'.X F'.π R' ⊆ R' := hπ' ▸ hsub
        exact hIcl.sub (hBase.pt hPt').2.1 hsub' (hst f hf d)
    have hqL : ∀ f ∈ K₀, ∀ d, coeff d (q.τ f) ∈ K₀ := by
      obtain ⟨a, rfl, -⟩ := hq
      exact (hfamL m hm a).2
    exact hU i ι v N A.F.G F'.G σ R R' A.F.π (pullback F'.X F'.π) g A.c.tor q tor' q' hv hwt A.c.isTor
      htor' hI ⟨K₀, hK₀, htorL, hqL⟩ hPtR hg hg0 hgR hspec hdom hπg hGood' hTorusMapsCoeffs hKq hRad hLS0
  · intro m' hm' l
    obtain ⟨m, hm, h⟩ := forall₂_mem_right hM' hm'
    have hR' : localizationAt (m'.A l) ⊥ ∈ spec (m'.A l) := ⟨⊥, Ideal.isPrime_bot, rfl⟩
    obtain ⟨p, ⟨a, rfl, -⟩, hI⟩ := (h.1 _ ((m'.chart l).2.1 hR')).1 (m'.p l) ⟨l, rfl, _, hR', le_rfl, subset_rfl⟩
    exact ⟨by rw [radius_eq_of_extendsPresentationFixingVars i v hI]; exact hiK _ (hfamL m hm a).1, coeff_mem_closure_of_extendsPresentationFixingVars i v hI K₀ (hfamL m hm a).2⟩
  · intro m' hm'
    obtain ⟨m, hm, h⟩ := forall₂_mem_right hM' hm'
    exact h.2.2.2 K₀ _ hiK hvK (hcompL m hm)
  · intro m' hm' R' hR' q' hq'
    obtain ⟨m, hm, hl⟩ := hlift m' hm'
    obtain ⟨R, hR, g, -, -, -, hdom, -, hvR, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨q, hq, hI⟩ := hl R' hR' R hR hloc hdom2 q' hq'
    exact (hTC i ι v N A.F.G F'.G σ R R' A.c.tor q tor' q' hv hwt A.c.isTor htor' hdom.1 hvR
      (A.c.commT m hm R hR q hq) hI).2 K₀ _ hiK hvK (hcommTL m hm R hR q hq)
  · refine pairwise_of_forall₂ hM' (List.Pairwise.and A.c.comm hcommL) (fun m₁ m₂ m₁' m₂' h₁ h₂ hS => ?_)
    intro R' hR' p' hp' q' hq'
    obtain ⟨R, hR, g, -, -, -, hdom, -, -, hloc, hdom2, -⟩ := hpt R' hR'
    obtain ⟨p, hp, hIp⟩ := (h₁.1 R' hR').1 p' hp'
    obtain ⟨q, hq, hIq⟩ := (h₂.1 R' hR').1 q' hq'
    rw [hChF.at_dom m₁ A.F.var hR hloc hdom2] at hp
    rw [hChF.at_dom m₂ A.F.var hR hloc hdom2] at hq
    exact (hIC i ι v N R R' p q p' q' hv hdom.1 (hS.1 R hR p hp q hq) hIp hIq).2 K₀ _ hiK hvK (hS.2 R hR p hp q hq)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
