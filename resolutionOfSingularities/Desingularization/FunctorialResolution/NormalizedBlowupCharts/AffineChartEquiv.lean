import Desingularization.FunctorialResolution.NormalizedBlowupCharts.IntegralClosureEquiv
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.FunctorialResolution.NormalizedBlowupCharts.ChartSubalgebra
open AlgebraicGeometry CategoryTheory Desingularization.Blowup Desingularization.FunctorialResolution.AffineCharts

universe u

noncomputable section

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

theorem appLE_comp_comp_fromSpec {N B X : Scheme.{u}} [IsAffine X] (μ : N ⟶ B) (t : B ⟶ Spec Γ(X, ⊤)) (V : B.Opens)
    (e₃ : V ≤ t ⁻¹ᵁ ⊤) (r : Γ(X, ⊤)) :
    ((μ ≫ t ≫ (isAffineOpen_top X).fromSpec).appLE ⊤ (μ ⁻¹ᵁ V)
      (le_top.trans_eq (Scheme.Hom.preimage_top _).symm)).hom r =
      (μ.app V).hom ((t.appLE ⊤ V e₃).hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv.hom r)) := by
  have e₁ : V ≤ (t ≫ (isAffineOpen_top X).fromSpec) ⁻¹ᵁ ⊤ := by simp
  have e₄ : (⊤ : (Spec Γ(X, ⊤)).Opens) ≤ (isAffineOpen_top X).fromSpec ⁻¹ᵁ ⊤ := by simp
  rw [← Scheme.Hom.appLE_comp_appLE μ _ ⊤ _ _ e₁ le_rfl,
    ← Scheme.Hom.appLE_comp_appLE _ _ ⊤ ⊤ _ e₄ e₃, IntegralClosurePowers.fromSpec_appLE_top,
    Scheme.Hom.appLE_eq_app]
  rfl

theorem exists_generators_with_first {A : Type u} [CommRing A] [IsNoetherianRing A] (𝔞 : Ideal A) (f : A) (hf : f ∈ 𝔞) :
    ∃ (m : ℕ) (c : Fin (m + 1) → A), Ideal.span (Set.range c) = 𝔞 ∧ c 0 = f := by
  obtain ⟨m, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian 𝔞)
  refine ⟨m, Fin.cons f s, le_antisymm ?_ ?_, rfl⟩
  · rw [Ideal.span_le, Fin.range_cons]
    rintro _ (rfl | ⟨l, rfl⟩)
    · exact hf
    · rw [← hs]; exact Submodule.subset_span ⟨l, rfl⟩
  · rw [← hs]
    apply Submodule.span_mono
    rw [Fin.range_cons]
    exact Set.subset_insert _ _

set_option maxHeartbeats 1000000 in
theorem exists_affine_chart_ringEquiv_of_generators {X N : Scheme.{u}} [IsAffine X] [IsReduced X] [IsLocallyNoetherian X] (π : N ⟶ X)
    (𝔞 : Ideal Γ(X, ⊤)) (h : IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop 𝔞)) (f : Γ(X, ⊤)) (m : ℕ)
    (c : Fin (m + 1) → Γ(X, ⊤)) (hc : Ideal.span (Set.range c) = 𝔞) (hci : c 0 = f) :
    ∃ (V' : N.Opens) (_ : IsAffineOpen V') (Φ : Γ(N, V') ≃+* Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f),
      ∀ r : Γ(X, ⊤), Φ ((π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom r) =
        algebraMap Γ(X, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) r := by
  haveI : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  obtain ⟨μ, hμ, hμπ⟩ := exists_normalization_to_affineBlowup π 𝔞 h (Ideal.span (Set.range c)) hc.symm
  obtain ⟨hμf, hμn, U, hUd, hUi, hUp⟩ := hμ
  subst hμπ
  have : IsFinite μ := hμf
  have : IsIso (μ ∣_ U) := hUi
  haveI : IsLocallyNoetherian (Desingularization.Blowup.affineBlowup (spanIdeal c)) := by
    have := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (spanIdeal c))
    exact LocallyOfFiniteType.isLocallyNoetherian (Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c))
  haveI : IsReduced (Desingularization.Blowup.affineBlowup (spanIdeal c)) :=
    (isReduced_of_isBlowup _ _ _ _ (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (spanIdeal c)) inferInstance).1
  have hV : IsAffineOpen (Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c 0) ''ᵁ ⊤) :=
    (isAffineOpen_top _).image_of_isOpenImmersion _
  obtain ⟨e1⟩ := NormalizationExistence.normalization_sections_of_isFinite μ hμn U hUd hUp ⟨_, hV⟩
  obtain ⟨Φ, hΦ⟩ := integralClosure_chart_ringEquiv (μ.app (Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c 0) ''ᵁ ⊤)).hom 𝔞 f e1 (blowupChartSectionsEquiv c 0 hci 𝔞 hc)
  refine ⟨μ ⁻¹ᵁ (Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c 0) ''ᵁ ⊤), hV.preimage μ, Φ, fun r => ?_⟩
  have e₃ : Desingularization.Blowup.affineBlowupChart (spanIdeal c) (spanGen c 0) ''ᵁ ⊤ ≤ Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c) ⁻¹ᵁ ⊤ := by simp
  refine (congrArg Φ (appLE_comp_comp_fromSpec μ (Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c)) _ e₃ r)).trans ?_
  refine (hΦ (((Desingularization.Blowup.AffineBlowup.toSpec (spanIdeal c)).appLE ⊤ _ e₃).hom ((Scheme.ΓSpecIso Γ(X, ⊤)).inv.hom r))).trans ?_
  exact (congrArg (fun z => integralClosureChartEquiv 𝔞 f (algebraMap (_root_.Desingularization.FunctorialResolution.NormalizedBlowupCharts.chartSubalgebra 𝔞 f) _ z)) (blowupChartSectionsEquiv_algebraMap c 0 hci 𝔞 hc e₃ r)).trans
    (integralClosureChartEquiv_algebraMap 𝔞 f r)

theorem exists_affine_chart_ringEquiv {X N : Scheme.{u}} [IsAffine X] [IsReduced X] [IsLocallyNoetherian X] (π : N ⟶ X)
    (𝔞 : Ideal Γ(X, ⊤)) (h : IsNormalizedBlowup π (Scheme.IdealSheafData.ofIdealTop 𝔞)) (f : Γ(X, ⊤)) (hf : f ∈ 𝔞) :
    ∃ (V' : N.Opens) (_ : IsAffineOpen V') (Φ : Γ(N, V') ≃+* Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f),
      ∀ r : Γ(X, ⊤), Φ ((π.appLE ⊤ V' (le_top.trans_eq (Scheme.Hom.preimage_top π).symm)).hom r) =
        algebraMap Γ(X, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(X, ⊤)) 𝔞 f) r := by
  haveI : IsNoetherianRing Γ(X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top X⟩
  obtain ⟨m, c, hc, hci⟩ := exists_generators_with_first 𝔞 f hf
  exact exists_affine_chart_ringEquiv_of_generators π 𝔞 h f m c hc hci

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
