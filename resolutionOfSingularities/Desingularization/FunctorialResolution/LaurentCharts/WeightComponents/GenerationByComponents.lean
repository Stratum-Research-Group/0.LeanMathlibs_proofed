import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.EquivariantResolution.Defs
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneityConditions
import Desingularization.FunctorialResolution.LaurentCharts.TorusActionOfWeights
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.CharacterSums
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GradedSubalgebras.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.HomogeneousOfWeight
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.SubalgebraCoaction
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TorusTwistNorms
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPointCoordinates
import Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.TwistPoints
import Desingularization.FunctorialResolution.NormalizedChartConditions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GenerationByComponents
universe u

section

open AddMonoidAlgebra

noncomputable section

variable {A : Type u} [CommRing A] [IsDomain A] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_mem_span_of_norm_bound {k : Type u} [Field k] [Algebra k A] {Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} {q m : ℕ} [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)]
    (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) Q q m) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (hQ : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGradedModuleFamily Q) (hPsi : _root_.Desingularization.FunctorialResolution.NormInvariantUnderGroupoid S Ach J) (wt : Fin S.jetData.rank → Fin r →₀ ℕ) (hw : ∀ i, S.jetElements i ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (wt i))
    (hT : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank r (fun i D => (wt i D : ℤ)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.separablePart k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.groupoidIdeal))
    (X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) (T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r))
    (hV : ∀ f (hf : f ∈ X), (f ∈ Submodule.span X T ↔
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (P₀ : X →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∀ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v) →
          _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (P₀ ⟨f, hf⟩) ≤ _root_.Desingularization.FunctorialResolution.setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ _root_.Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d))
    (hN : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (P : Q.FibrePoint (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)) (t : _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
        (P₀ : X →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), S.IsGoodPoint P t → _root_.Desingularization.FunctorialResolution.PointLiesOver P P₀ →
        ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ), ∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.basePointCoordinates P t v)
    (f : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (hf : f ∈ X) (hfT : f ∈ Submodule.span X T) (n : Fin r → ℤ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n f ∈ Submodule.span X T := by
  classical
  by_cases hnw : n ∉ _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights f
  · rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component_eq_zero_of_not_mem hnw]; exact zero_mem _
  push Not at hnw
  have hg : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n f ∈ X := (hX f hf).2 n
  refine (hV _ hg).2 fun κ _ _ hκ P t P₀ hP hO i₀ y hy => ?_
  have := hκ
  have hfv := (hV f hf).1 hfT
  refine _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.norm_coeff_le_of_forall_character_sum_le (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weights f) (fun m => P₀ ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component m f, (hX f hf).2 m⟩) _ (fun l' => ?_) n hnw
  let L : Fin r → (_root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)ˣ := fun D => Units.map (HahnSeries.C : κ →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ).toMonoidHom (l' D)
  have hP' := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isGoodPoint_twistPoint Q hQ S P L hP
  have hO' := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.pointLiesOver_twistPoint Q hQ hX hO L
  refine (hN κ hκ _ t _ hP' hO').elim fun i₁ h => h.elim fun y' hy' => ?_
  have h1 := hfv κ hκ _ t _ hP' hO' i₁ y' hy'
  have h2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.norm_invariant_of_torus_twist S Ach J hPsi wt hT κ hκ P (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistPoint Q hQ P L) t (fun D => (L D)⁻¹) hP hP'
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sigmaCoordinate_twistPoint Q hQ S P L) (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.weightCoordinate_twistPoint Q hQ S P L wt hw) i₀ y i₁ y' hy hy'
  rw [_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.twistSubalgebraHom_apply] at h1
  rw [h2]
  refine le_of_eq_of_le ?_ h1
  exact congrArg _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (Finset.sum_congr rfl fun m _ => mul_comm _ _)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneouslyGenerated_of_components_mem {X : Subalgebra A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)} (hX : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.IsGraded X) {T : Set (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)}
    (hTX : T ⊆ X) (hc : ∀ f ∈ Submodule.span X T, ∀ n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n f ∈ Submodule.span X T) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneouslyGenerated X T := by
  refine le_antisymm (Submodule.span_le.2 fun f hfT => ?_) (Submodule.span_le.2 fun x hx => hx.1)
  have hf : f ∈ X := hTX hfT
  have hs := _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.sum_component (hX f hf).1
  rw [SetLike.mem_coe, ← hs]
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases h0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.component n f = 0
  · rw [h0]; exact zero_mem _
  · exact Submodule.subset_span ⟨hc f (Submodule.subset_span hfT) n, _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneous_of_isHomogeneousOfWeight (_root_.Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.isHomogeneousOfWeight_component n f) h0⟩

end

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightComponents.GenerationByComponents
