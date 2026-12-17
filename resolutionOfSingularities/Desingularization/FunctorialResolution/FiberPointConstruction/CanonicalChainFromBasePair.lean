import Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChains
import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.BaseChange
import Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.JacobianClauses
import Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.PolynomialReesDatum
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularLocusIdealCanonical
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SmoothPairIndependence.AgreementNearPoints
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChainFromBasePair
universe u

section

open AlgebraicGeometry CategoryTheory

noncomputable section

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

section

private theorem finiteType_globalSections {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) [IsAffine W.variety.X] :
    Algebra.FiniteType k Γ(W.variety.X, ⊤) := by
  have h : (W.variety.s.appTop.hom).FiniteType := HasRingHomProperty.appTop @LocallyOfFiniteType W.variety.s W.variety.lft
  have h2 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).FiniteType :=
    RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, by simp⟩)
  exact RingHom.finiteType_algebraMap.mp (h.comp h2)

end

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.canonicalChain_of_basePair_normalized_jacobian_baseChange (hB : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothBaseNeighborhoodExists.{u}) (hN : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeUnderSmoothPairs.{u}) (hJ : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeUnderSmoothPairs.{u}) (hBC : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ReesDataSmoothBaseChange.{u}) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainCanonicalOfBounds.{u} := by
  intro k _ _ _ p _ _ s j R W w G q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d C hII hPsi hPI hC hJV hNn hJN hJI
    Y hY y hgen b₁ b₂ hb₁ hb₂ φ₁ φ₂ hφ₁ hφ₂
  have := G.isAffine
  have := G.isDomain
  have : Algebra.FiniteType k Γ(W.variety.X, ⊤) := finiteType_globalSections W
  have hBr := hB k p s j R W w G.isAffine G.isGoodBase.1 G.isGoodBase.2.1 Y hY y hgen b₁ b₂ hb₁ hb₂
  have : Algebra.FiniteType k Γ(Y.variety.X, ⊤) := hBr.1
  have : IsReduced Γ(Y.variety.X, ⊤) := hBr.2.1
  have ha₁ := hBr.2.2.1
  refine ha₁.elim fun a₁ ha => ha.elim fun a₂ ha => ?_
  refine hBr.2.2.2.elim fun t ht => ht.elim fun l hl => ?_
  let Bs := Localization.Away t
  let ys := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal.map (algebraMap Γ(Y.variety.X, ⊤) Bs)
  have hys : ys.IsPrime := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.isPrime_map_away t Bs _ hl.1
  have hPB := G.isGoodBase.2.2.2.2.1
  have hcan := G.isGoodBase.2.2.2.2.2 Y hY b₁ b₂
  have hIS₁ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₁
  have hIS₂ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.singularLocusIdeal_map_eq _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s j R W Y G.isAffine hY b₂
  let c₁ : Γ(W.variety.X, ⊤) →ₐ[k] Bs :=
    { toRingHom := (algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₁.morphism.appTop.hom
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [← ha.1, AlgHom.coe_toRingHom, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  let c₂ : Γ(W.variety.X, ⊤) →ₐ[k] Bs :=
    { toRingHom := (algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₂.morphism.appTop.hom
      commutes' := fun r => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply]
        rw [← ha.2, AlgHom.coe_toRingHom, AlgHom.commutes, ← IsScalarTower.algebraMap_apply] }
  have h₁ := hl.2.2 b₁ (Set.mem_insert _ _)
  have h₂ := hl.2.2 b₂ (Set.mem_insert_of_mem _ rfl)
  have hmap : ∀ (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (I : Ideal Γ(W.variety.X, ⊤)),
      I.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b.morphism.appTop.hom) =
        (I.map b.morphism.appTop.hom).map (algebraMap Γ(Y.variety.X, ⊤) Bs) := fun b I => (Ideal.map_map _ _).symm
  have h𝔞 : G.baseIdeal.map c₁ = G.baseIdeal.map c₂ := by
    change G.baseIdeal.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₁.morphism.appTop.hom) =
      G.baseIdeal.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₂.morphism.appTop.hom)
    rw [hmap, hmap, hcan.1]
  have h𝔟 : G.chartIdeal.map c₁ = G.chartIdeal.map c₂ := by
    change G.chartIdeal.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₁.morphism.appTop.hom) =
      G.chartIdeal.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₂.morphism.appTop.hom)
    rw [hmap, hmap, hcan.2.1]
  have h𝔡 : ∀ D, (G.componentIdeal D).map c₁ = (G.componentIdeal D).map c₂ := fun D => by
    change (G.componentIdeal D).map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₁.morphism.appTop.hom) =
      (G.componentIdeal D).map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₂.morphism.appTop.hom)
    rw [hmap, hmap, hcan.2.2 D]
  have hIS : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map c₁ = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map c₂ := by
    change (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₁.morphism.appTop.hom) =
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b₂.morphism.appTop.hom)
    rw [hmap, hmap, hIS₁, hIS₂]
  have hφc : ∀ (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (φ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(Y.variety.X, ⊤) G.rank),
      φ.comp (algebraMap (MvPolynomial (Fin G.rank) Γ(W.variety.X, ⊤)) _) =
        (algebraMap (MvPolynomial (Fin G.rank) Γ(Y.variety.X, ⊤)) _).comp (MvPolynomial.map b.morphism.appTop.hom) →
      ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap t G.rank).comp φ).comp (algebraMap (MvPolynomial (Fin G.rank) Γ(W.variety.X, ⊤)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank)) =
        (algebraMap (MvPolynomial (Fin G.rank) Bs) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Bs G.rank)).comp
          (MvPolynomial.map ((algebraMap Γ(Y.variety.X, ⊤) Bs).comp b.morphism.appTop.hom)) := fun b φ hφ =>
    RingHom.ext fun x => by
      have e := RingHom.congr_fun hφ x
      simp only [RingHom.coe_comp, Function.comp_apply] at e ⊢
      rw [e, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap_algebraMap_mvPolynomial, MvPolynomial.map_map]
  have hpA : ∃ x ∈ G.baseIdeal, x ∈ nonZeroDivisors Γ(W.variety.X, ⊤) := hPB.2.2.2.2.2.2.2.1
  have hpB : ∃ x ∈ G.chartIdeal, x ∈ nonZeroDivisors Γ(W.variety.X, ⊤) := hPB.2.2.2.2.2.2.2.2.1
  have hpS : ∃ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W, x ∈ nonZeroDivisors Γ(W.variety.X, ⊤) := hPB.2.2.2.2.2.2.2.2.2.1
  have hQB := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.exists_reesData_baseChange k hBC G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree G.reesData G.isPolynomialReesData hpA hpB hpS c₁ c₂ h₁.1 h₂.1 h𝔞 h𝔟 hIS h𝔡
    ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap t G.rank).comp φ₁) ((_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap t G.rank).comp φ₂) (hφc b₁ φ₁ hφ₁) (hφc b₂ φ₂ hφ₂)
  refine hQB.elim fun QB hQB => ?_
  let P : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.SmoothPair k Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) Bs (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Bs G.rank) :=
    { firstMap := c₁
      secondMap := c₂
      smooth_first := h₁.1
      smooth_second := h₂.1
      relativeDimension := l
      free_kaehler_first := h₁.2
      free_kaehler_second := h₂.2
      map_ideal_eq := h𝔞
      map_center_eq := hIS
      firstFractionMap := (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap t G.rank).comp φ₁
      secondFractionMap := (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.monomialFieldMap t G.rank).comp φ₂
      baseData := QB
      isBaseChange_first := hQB.1
      isBaseChange_second := hQB.2.1 }
  have hRA : _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum G.reesData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.reesDatum_polynomial k G.baseIdeal G.chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) G.componentIdeal G.degree G.reesData G.isPolynomialReesData hpA hpB hpS
  have hnn : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.CenterGeneratorsAgreeNear C ys P.firstFractionMap P.secondFractionMap :=
    hN k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hRA
      (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _) (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.span_units_eq_of_field _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.isUnit_of_ne_zero_monomialFractionField _) C hC hNn Bs (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Bs G.rank) P _ hQB.2.2 ys
  have hl' : P.relativeDimension = 0 ∨ Infinite ys.ResidueField := _root_.Desingularization.FunctorialResolution.SmoothPairIndependence.rank_or_infinite_away t Bs _ hl.1 hl.2.1
  have hjj : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.JetGeneratorsAgreeNear C ys P.firstFractionMap P.secondFractionMap :=
    hJ k p Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) G.rank) G.reesData (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.goodSetupSubmodule G) G.baseIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) hRA q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d C
      hII hPsi hPI hC hJV hNn hJN hJI Bs (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Bs G.rank) P _ hQB.2.2 ys hl' hnn
  exact ⟨_root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.normalizedClause_of_away t G.rank C _ hl.1 φ₁ φ₂ hnn, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.PolynomialReesData.jacobianClause_of_away t G.rank C _ hl.1 φ₁ φ₂ hjj⟩

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.CanonicalChainFromBasePair
