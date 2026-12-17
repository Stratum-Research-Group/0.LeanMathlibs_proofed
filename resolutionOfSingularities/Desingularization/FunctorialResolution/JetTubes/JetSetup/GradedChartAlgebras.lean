import Desingularization.FunctorialResolution.JetTubes.WeightComponents.WeightExtraction
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsHomogeneous.GradedFrames
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open MvPolynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (hρ : IsRepresentation S.ρ)

theorem embed_X_eq_coord (i : Fin S.L) : S.baseEmbedding (X i) = S.ambientCoordinate (Sum.inl i) := by
  unfold JetSetup.baseEmbedding JetSetup.ambientCoordinate
  simp

private theorem baseAlgebra_eq_adjoin : S.baseAlgebra = Algebra.adjoin k (Set.range S.ambientCoordinate ∪ (fun p => S.baseEmbedding p / S.tCoordinate ^ S.M) '' ↑S.baseIdealGenerators) := by
  unfold JetSetup.baseAlgebra
  rfl

private theorem mem_baseAlgebra_of_mem {x : S.AmbientFunctionField} (hx : x ∈ Set.range S.ambientCoordinate ∪ (fun p => S.baseEmbedding p / S.tCoordinate ^ S.M) '' ↑S.baseIdealGenerators) : x ∈ S.baseAlgebra := by
  rw [S.baseAlgebra_eq_adjoin]
  exact Algebra.subset_adjoin hx

theorem embed_mem_chartAlgebra (a : MvPolynomial (Fin S.L) k) : S.baseEmbedding a ∈ S.baseAlgebra := by
  induction a using MvPolynomial.induction_on with
  | C c =>
    have h := S.baseEmbedding.commutes c
    rw [MvPolynomial.algebraMap_eq] at h
    rw [h]
    exact Subalgebra.algebraMap_mem _ c
  | add p r hp hr =>
    rw [map_add]
    exact add_mem hp hr
  | mul_X p i hp =>
    rw [map_mul, S.embed_X_eq_coord i]
    exact mul_mem hp (S.mem_baseAlgebra_of_mem (Or.inl ⟨Sum.inl i, rfl⟩))

private theorem span_baseIdealGenerators : Ideal.span (↑S.baseIdealGenerators : Set (MvPolynomial (Fin S.L) k)) = S.quotientIdealI := by
  unfold JetSetup.baseIdealGenerators
  generalize_proofs hp
  exact Classical.choose_spec hp

theorem embed_div_pow_mem_chartAlgebra {f : MvPolynomial (Fin S.L) k} (hf : f ∈ S.quotientIdealI) : S.baseEmbedding f / S.tCoordinate ^ S.M ∈ S.baseAlgebra := by
  rw [← S.span_baseIdealGenerators] at hf
  induction hf using Submodule.span_induction with
  | mem g hg => exact S.mem_baseAlgebra_of_mem (Or.inr ⟨g, hg, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_div]
    exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, map_mul, mul_div_assoc]
    exact mul_mem (S.embed_mem_chartAlgebra c) hx

theorem isHomogeneous_coord (w : Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.ambientCoordinate w) := by
  unfold _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous
  rcases w with i | u | j
  · exact ⟨_, S.embed_X_eq_coord i ▸ S.embed_X_mem_gradedPiece hρ i⟩
  · cases u
    exact ⟨_, (S.mem_gradedPiece_iff hρ _ _).2 (isWeight_parameter S.ρ hρ S.M)⟩
  · exact ⟨_, (S.mem_gradedPiece_iff hρ _ _).2 (isWeight_transverse_coordinate S.ρ hρ S.M j)⟩

theorem isHomogeneous_T : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) S.tCoordinate := by
  unfold JetSetup.tCoordinate
  exact S.isHomogeneous_coord hρ _

def weightComponentsOfGenerators : Set (MvPolynomial (Fin S.L) k) := {f | ∃ g ∈ S.baseIdealGenerators, ∃ l, f = WeightComponents.weightComponent (S.coordinateWeight hρ) l g}

theorem aeval_weightedVars_mem_map_ideal (f : MvPolynomial (Fin S.L) k) (hf : f ∈ S.quotientIdealI) : aeval (WeightComponents.weightedVars (S.coordinateWeight hρ)) f ∈
    Ideal.map (map (algebraMap k (WeightComponents.CharacterAlgebra k S.jetData.rank))) S.quotientIdealI := by
  rw [← S.aeval_torus_eq hρ]
  exact (S.quotientStable _ _ _ _).1 f hf

theorem mem_ideal_of_mem_generators {g : MvPolynomial (Fin S.L) k} (hg : g ∈ S.baseIdealGenerators) : g ∈ S.quotientIdealI := by
  rw [← S.span_baseIdealGenerators]
  exact Ideal.subset_span hg

theorem chartAlgebra_eq_adjoin_weightComponents : S.baseAlgebra = Algebra.adjoin k (Set.range S.ambientCoordinate ∪ (fun f => S.baseEmbedding f / S.tCoordinate ^ S.M) '' S.weightComponentsOfGenerators hρ) := by
  rw [S.baseAlgebra_eq_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (⟨w, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩)
    · dsimp only
      rw [SetLike.mem_coe, ← WeightComponents.sum_weightComponent (S.coordinateWeight hρ) g, map_sum, Finset.sum_div]
      refine Subalgebra.sum_mem _ fun l _ => Algebra.subset_adjoin (Or.inr ⟨_, ⟨g, hg, l, rfl⟩, rfl⟩)
  · rw [Algebra.adjoin_le_iff]
    rintro x (⟨w, rfl⟩ | ⟨p, ⟨g, hg, l, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl ⟨w, rfl⟩)
    · rw [← S.baseAlgebra_eq_adjoin]
      exact S.embed_div_pow_mem_chartAlgebra (WeightComponents.weightComponent_mem _ _ g
        (S.aeval_weightedVars_mem_map_ideal hρ g (S.mem_ideal_of_mem_generators hg)) l)

private theorem algebraMap_mem_pc_zero {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j) (c : k) : algebraMap k S.AmbientFunctionField c ∈ G.pc 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ c G.one

private theorem mul_mem_iSup_pc_inf {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j) (B : Subalgebra k S.AmbientFunctionField) {x y : S.AmbientFunctionField}
    (hx : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B) (hy : y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B) :
    x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B := by
  refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B) hx ?_ ?_ ?_
  · intro l a ha
    refine Submodule.iSup_induction _ (motive := fun y => a * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule B) hy ?_ ?_ ?_
    · intro l' b hb
      obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.1 ha
      obtain ⟨hb1, hb2⟩ := Submodule.mem_inf.1 hb
      exact Submodule.mem_iSup_of_mem (l + l') (Submodule.mem_inf.2 ⟨G.mul l l' a b ha1 hb1, B.mul_mem ha2 hb2⟩)
    · simp
    · intro b c hb hc
      rw [mul_add]
      exact add_mem hb hc
  · simp
  · intro a c ha hc
    rw [add_mul]
    exact add_mem ha hc

theorem isGraded_bot {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j) : G.IsInvariant (⊥ : Subalgebra k S.AmbientFunctionField) := by
  unfold _root_.Desingularization.LogRegularModels.TorusGrading.IsInvariant
  intro x hx
  rw [Subalgebra.mem_toSubmodule, Algebra.mem_bot] at hx
  obtain ⟨c, rfl⟩ := hx
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨S.algebraMap_mem_pc_zero G c, Subalgebra.algebraMap_mem _ c⟩)

variable [Desingularization.PerfectBaseField k]

theorem isGraded_adjoin_of_homogeneous {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k S.AmbientFunctionField j) {T : Set S.AmbientFunctionField} (hT : ∀ f ∈ T, _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f) :
    G.IsInvariant (Algebra.adjoin k T) := by
  unfold _root_.Desingularization.LogRegularModels.TorusGrading.IsInvariant
  intro x hx
  rw [Subalgebra.mem_toSubmodule] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hxT =>
    obtain ⟨l, hl⟩ := hT x hxT
    exact Submodule.mem_iSup_of_mem l (Submodule.mem_inf.2 ⟨hl, Algebra.subset_adjoin hxT⟩)
  | algebraMap c =>
    exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨S.algebraMap_mem_pc_zero G c, Subalgebra.algebraMap_mem _ c⟩)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact S.mul_mem_iSup_pc_inf G _ hx hy

theorem isGraded_chartAlgebra : (S.coactionGrading hρ).IsInvariant S.baseAlgebra := by
  rw [S.chartAlgebra_eq_adjoin_weightComponents hρ]
  apply S.isGraded_adjoin_of_homogeneous
  rintro f (⟨w, rfl⟩ | ⟨p, ⟨g, hg, l, rfl⟩, rfl⟩)
  · exact S.isHomogeneous_coord hρ w
  · refine NormalizedBlowupChartDescription.isHomogeneous_div ?_ (GradingProperties.isHomogeneous_pow (S.isHomogeneous_T hρ) _)
    exact ⟨_, S.embed_weightComponent_mem_gradedPiece hρ l g⟩

theorem graded_chart_algebra : S.PatchAlgebrasGradingInvariant hρ := by
  unfold JetSetup.PatchAlgebrasGradingInvariant
  intro D hD _ a h1 h2
  have hN : (S.coactionGrading hρ).IsInvariant S.normalizedBaseAlgebra := by
    unfold JetSetup.normalizedBaseAlgebra
    exact ChartProperties.normalizationInvariant k (S.isGraded_chartAlgebra hρ) S.ambient_fg S.fraction_field_ambient
  have hP : (S.coactionGrading hρ).IsInvariant (D.patchRing a) := by
    unfold JetSetup.PatchAtlas.patchRing
    exact GradingProperties.inv_away_of_isHomogeneous _ (GradingProperties.inv_away_of_isHomogeneous _ hN h1) h2
  refine ⟨hP, fun hc => ?_⟩
  have hT : _root_.Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) (S.tCoordinate ^ S.innerBound) :=
    GradingProperties.isHomogeneous_pow (S.isHomogeneous_T hρ) _
  unfold JetSetup.PatchAtlas.blowupChart
  refine (NormalizedBlowupChartDescription.isAffineChart_normalizedBlowupChart_and_isInvariant (normalizationFinite k)
    (ChartProperties.normalizationInvariant k) (gradingProperties_of_subalgebraSpectrumProperties k (subalgebraSpectrumProperties k))
    (hD.isChart_baseChart a).1 ?_).2 _ hP ?_ hT
  · unfold JetSetup.PatchAtlas.centerSet
    exact (Set.finite_range _).insert _
  · unfold JetSetup.PatchAtlas.centerSet
    rintro f (rfl | ⟨i, rfl⟩)
    · exact hT
    · exact hc i

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
