import Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators.SpansInSubalgebras
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.PatchDenominators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

open MvPolynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension
  Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators

noncomputable section

namespace HomogeneousGenerators

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

theorem comb_of_spanIn (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {B B' : Subalgebra k K} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T T' U U' : Set K}
    (hB : ∀ x ∈ B, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) x ∈ R) (hB' : ∀ x ∈ B', α x ∈ R) (hT : T ⊆ _root_.Desingularization.LogRegularModels.spanIn B T')
    (hU : U' ⊆ _root_.Desingularization.LogRegularModels.spanIn B' U) (hst : ∀ s ∈ U, IsCombinationOf R T (α s)) : ∀ s ∈ U', IsCombinationOf R T' (α s) := by
  intro s hs
  rw [comb_iff_mem_span]
  have h1 : α s ∈ Submodule.span R (α '' U) := map_mem_span_of_mem_spanIn α hB' (hU hs)
  have h2 : Submodule.span R (α '' U) ≤ Submodule.span R (algebraMap K _ '' T) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact comb_iff_mem_span.1 (hst u hu)
  exact span_image_le_of_subset_spanIn (algebraMap K _) hB hT (h2 h1)

theorem covers_of_spanIn (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) {B B' : Subalgebra k K} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)} {T T' U U' : Set K}
    (hB : ∀ x ∈ B, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) x ∈ R) (hB' : ∀ x ∈ B', α x ∈ R) (hT : T' ⊆ _root_.Desingularization.LogRegularModels.spanIn B T)
    (hU : U ⊆ _root_.Desingularization.LogRegularModels.spanIn B' U') (hcov : ∀ t ∈ T, algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) t ∈ Submodule.span R (α '' U)) :
    ∀ t ∈ T', algebraMap K (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) t ∈ Submodule.span R (α '' U') := by
  intro t ht
  have h1 : algebraMap K _ t ∈ Submodule.span R (algebraMap K _ '' T) := map_mem_span_of_mem_spanIn (algebraMap K _) hB (hT ht)
  have h2 : Submodule.span R (algebraMap K _ '' T) ≤ Submodule.span R (α '' U) := by
    rw [Submodule.span_le]
    rintro _ ⟨u, hu, rfl⟩
    exact hcov u hu
  exact span_image_le_of_subset_spanIn α hB' hU (h2 h1)

end HomogeneousGenerators

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

def replaceGenerators (D : S.PatchAtlas) (na : Fin D.numPatches → ℕ) (ag : ∀ a, Fin (na a) → S.AmbientFunctionField) (nj : Fin D.numPatches → ℕ)
    (jg : ∀ a, Fin (nj a) → S.AmbientFunctionField) (nn : Fin D.numPatches → ℕ) (ng : ∀ a, Fin (nn a) → S.AmbientFunctionField) : S.PatchAtlas :=
  ⟨D.numPatches, D.firstDenominator, D.secondDenominator, na, ag, nj, jg, nn, ng⟩

structure IsAdmissibleGeneratorReplacement (D : S.PatchAtlas) (na : Fin D.numPatches → ℕ) (ag : ∀ a, Fin (na a) → S.AmbientFunctionField) (nj : Fin D.numPatches → ℕ)
    (jg : ∀ a, Fin (nj a) → S.AmbientFunctionField) (nn : Fin D.numPatches → ℕ) (ng : ∀ a, Fin (nn a) → S.AmbientFunctionField) : Prop where
  span_chart_generators_eq : ∀ a, _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) ((D.replaceGenerators na ag nj jg nn ng).centerSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (D.centerSet a)
  span_j_generators_eq : ∀ a, _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) ((D.replaceGenerators na ag nj jg nn ng).fittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a)
  span_n_generators_eq : ∀ a, _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) ((D.replaceGenerators na ag nj jg nn ng).weightedFittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a)
  chart_generator_mem : ∀ a i, ag a i ∈ D.patchRing a
  j_generators_count_pos : ∀ a, 0 < nj a
  j_generator_mem : ∀ a j, jg a j ∈ D.blowupChart a
  j_generator_ne_zero : ∀ a j, jg a j ≠ 0
  n_generator_mem : ∀ a e, ng a e ∈ D.blowupChart a
  n_generator_ne_zero : ∀ a e, ng a e ≠ 0
  trivial_on_isTPatch : ∀ a, D.IsTrivialPatch a → na a = 0 ∧ (D.replaceGenerators na ag nj jg nn ng).fittingSet a = {1} ∧ (D.replaceGenerators na ag nj jg nn ng).weightedFittingSet a = {1}

variable (D : S.PatchAtlas) {na : Fin D.numPatches → ℕ} {ag : ∀ a, Fin (na a) → S.AmbientFunctionField} {nj : Fin D.numPatches → ℕ}
    {jg : ∀ a, Fin (nj a) → S.AmbientFunctionField} {nn : Fin D.numPatches → ℕ} {ng : ∀ a, Fin (nn a) → S.AmbientFunctionField}

theorem patchCenter_replaceGenerators (a : Fin D.numPatches) : (D.replaceGenerators na ag nj jg nn ng).patchDenominator a = D.patchDenominator a := rfl

theorem patchRing_replaceGenerators (hA : ∀ a, _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) ((D.replaceGenerators na ag nj jg nn ng).centerSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.patchRing a) (D.centerSet a))
    (a : Fin D.numPatches) : (D.replaceGenerators na ag nj jg nn ng).blowupChart a = D.blowupChart a := by
  exact HomogeneousGenerators.blowupChart_congr _ (hA a)

variable {D}

theorem good_replaceGenerators (hD : D.IsAdmissible) (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) : (D.replaceGenerators na ag nj jg nn ng).IsAdmissible := by
  have hbc : ∀ a, (D.replaceGenerators na ag nj jg nn ng).blowupChart a = D.blowupChart a :=
    patchRing_replaceGenerators D hO.span_chart_generators_eq
  have hsp : ∀ {B R : Subalgebra k S.AmbientFunctionField} {G G' : Set S.AmbientFunctionField}, B ≤ R →
      _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B G' →
      _root_.Desingularization.LogRegularModels.spanIn R G = _root_.Desingularization.LogRegularModels.spanIn R G' :=
    fun h e => HomogeneousGenerators.spanIn_eq_of_le h e
  refine ⟨hD.numPatches_pos, hD.firstDenominator_mem, hD.firstDenominator_ne_zero, hD.secondDenominator_mem,
    hD.secondDenominator_ne_zero, hO.chart_generator_mem, hO.j_generators_count_pos, ?_, hO.j_generator_ne_zero, ?_,
    hO.n_generator_ne_zero, ?_, ?_, ?_⟩
  · intro a j
    rw [hbc a]
    exact hO.j_generator_mem a j
  · intro a e
    rw [hbc a]
    exact hO.n_generator_mem a e
  · intro a a' R hR hR'
    rw [hsp (HomogeneousGenerators.le_of_mem_spec hR) (hO.span_chart_generators_eq a),
      hsp (HomogeneousGenerators.le_of_mem_spec hR') (hO.span_chart_generators_eq a')]
    exact hD.centerSet_glue a a' R hR hR'
  · intro a a' R hR hR'
    rw [hbc a] at hR
    rw [hbc a'] at hR'
    rw [hsp (HomogeneousGenerators.le_of_mem_spec hR) (hO.span_j_generators_eq a),
      hsp (HomogeneousGenerators.le_of_mem_spec hR') (hO.span_j_generators_eq a')]
    exact hD.fittingSet_glue a a' R hR hR'
  · intro a a' R hR hR'
    rw [hbc a] at hR
    rw [hbc a'] at hR'
    rw [hsp (HomogeneousGenerators.le_of_mem_spec hR) (hO.span_n_generators_eq a),
      hsp (HomogeneousGenerators.le_of_mem_spec hR') (hO.span_n_generators_eq a')]
    exact hD.weightedFittingSet_glue a a' R hR hR'

private theorem spanIn_replace_of_eq (B B' : Subalgebra k S.AmbientFunctionField) (hB : B' = B) {G G' T : Set S.AmbientFunctionField}
    (e : _root_.Desingularization.LogRegularModels.spanIn B G' = _root_.Desingularization.LogRegularModels.spanIn B G)
    (h : _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B T) :
    _root_.Desingularization.LogRegularModels.spanIn B' G' = _root_.Desingularization.LogRegularModels.spanIn B' T := by
  subst hB
  exact e.trans h

theorem isPatch_replaceGenerators (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) : (D.replaceGenerators na ag nj jg nn ng).IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf := by
  have hbc : (D.replaceGenerators na ag nj jg nn ng).blowupChart a = D.blowupChart a :=
    patchRing_replaceGenerators D hO.span_chart_generators_eq a
  unfold IsStandardPatch at hP ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := hP
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_, spanIn_replace_of_eq _ _ rfl (hO.span_chart_generators_eq a) h11,
    spanIn_replace_of_eq _ _ hbc (hO.span_j_generators_eq a) h12, spanIn_replace_of_eq _ _ hbc (hO.span_n_generators_eq a) h13⟩
  rw [hbc]
  exact h10

theorem isTPatch_replaceGenerators (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) {a : Fin D.numPatches} (hP : D.IsTrivialPatch a) :
    (D.replaceGenerators na ag nj jg nn ng).IsTrivialPatch a := by
  unfold IsTrivialPatch at hP ⊢
  exact ⟨hP.1, hP.2.1, hO.trivial_on_isTPatch a hP⟩

theorem fits_replaceGenerators (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) (hF : D.AllPatchesStandardOrTrivial) : (D.replaceGenerators na ag nj jg nn ng).AllPatchesStandardOrTrivial := by
  intro a
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩
  · exact Or.inl (isTPatch_replaceGenerators hO hT)
  · exact Or.inr ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, isPatch_replaceGenerators hO hP⟩

theorem covers_replaceGenerators (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) (hC : D.IsCovering) : (D.replaceGenerators na ag nj jg nn ng).IsCovering := by
  obtain ⟨⟨a₀, ha₀⟩, Hs, 𝔞f, 𝔟f, hA, hH⟩ := hC
  refine ⟨⟨a₀, isTPatch_replaceGenerators hO ha₀⟩, Hs, 𝔞f, 𝔟f, hA, fun h hmem => ?_⟩
  obtain ⟨h1, h2, hh, hle⟩ := hH h hmem
  refine ⟨h1, h2, hh, hle.trans (Ideal.radical_mono (Ideal.span_mono ?_))⟩
  rintro b ⟨a, φ, hb, n, jj, nf, hP⟩
  exact ⟨a, φ, hb, n, jj, nf, isPatch_replaceGenerators hO hP⟩

theorem groupStable_replaceGenerators (hD : D.IsAdmissible) (hO : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng) {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) : (D.replaceGenerators na ag nj jg nn ng).IsActionStable α := by
  have hbc : ∀ a, (D.replaceGenerators na ag nj jg nn ng).blowupChart a = D.blowupChart a :=
    patchRing_replaceGenerators D hO.span_chart_generators_eq
  have hchart : ∀ a a', ∀ x ∈ D.blowupChart a',
      α x ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (α (D.patchDenominator a')) := by
    intro a a'
    have hpa : D.patchRing a ≤ D.blowupChart a := CoefficientExtension.le_blowupChart _ _ _
    have hmem : α (D.patchDenominator a') ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) :=
      CoefficientExtension.extRing_mono ((base_le_baseChart a).trans hpa) (action_base hG _ (patchDenominator_mem_base hD a'))
    exact action_blowupChart hD hT hG a a' _
      (fun z hz => CoefficientExtension.mem_localizedExtension_of_isIntegral _ (CoefficientExtension.normal_normalize _)
        (CoefficientExtension.fraction_subalgebra_mono hpa (isFrac_baseChart a)) hmem hz)
      (CoefficientExtension.extRing_le_extRingAway le_rfl _) (inv_mem_away _ _)
  have hpatch : ∀ a a', ∀ x ∈ D.patchRing a',
      α x ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.patchRing a) (α (D.patchDenominator a')) :=
    fun a a' => map_baseChart_le hD α _
      (fun x hx => CoefficientExtension.extRing_le_extRingAway (base_le_baseChart a) _ (action_base hG x hx)) a' (inv_mem_away _ _)
  have halg : ∀ (B : Subalgebra k S.AmbientFunctionField) (c : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField), ∀ x ∈ B,
      algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) x ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) B c :=
    fun B c x hx => CoefficientExtension.extRing_le_extRingAway le_rfl c (CoefficientExtension.algebraMap_mem_extRing B hx)
  have hsub : ∀ {B : Subalgebra k S.AmbientFunctionField} {G G' : Set S.AmbientFunctionField},
      _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B G' →
      G ⊆ _root_.Desingularization.LogRegularModels.spanIn B G' := by
    intro B G G' e x hx
    rw [← e]
    exact HomogeneousGenerators.mem_spanIn_of_mem hx
  have hrange : ∀ {n : ℕ} (v : Fin n → S.AmbientFunctionField),
      α '' Set.range v = Set.range (fun j => α (v j)) := fun v => (Set.range_comp α v).symm
  refine ⟨hG.ambient_stable, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hbc a]
    exact hG.partition_of_unity a
  · intro a a'
    exact HomogeneousGenerators.comb_of_spanIn α (halg _ _) (hpatch a a') (hsub (hO.span_chart_generators_eq a).symm)
      (hsub (hO.span_chart_generators_eq a')) (hG.center_stable a a')
  · intro a a'
    rw [hbc a]
    exact HomogeneousGenerators.comb_of_spanIn α (halg _ _) (hchart a a') (hsub (hO.span_j_generators_eq a).symm)
      (hsub (hO.span_j_generators_eq a')) (hG.left_factor_stable a a')
  · intro a a' j
    rw [hbc a]
    have hcov := HomogeneousGenerators.covers_of_spanIn α (halg _ _) (hchart a a') (hsub (hO.span_j_generators_eq a))
      (hsub (hO.span_j_generators_eq a').symm) (by
        rintro _ ⟨i, rfl⟩
        obtain ⟨d, hd, he⟩ := hG.left_generators_cover a a' i
        show _ ∈ Submodule.span _ (α '' Set.range (D.fittingGenerator a'))
        rw [hrange, he]
        exact (mem_span_range_iff _).2 ⟨d, hd, rfl⟩) (jg a j) ⟨j, rfl⟩
    change _ ∈ Submodule.span _ (α '' Set.range (jg a')) at hcov
    rw [hrange] at hcov
    exact (mem_span_range_iff _).1 hcov
  · intro a a'
    rw [hbc a]
    exact HomogeneousGenerators.comb_of_spanIn α (halg _ _) (hchart a a') (hsub (hO.span_n_generators_eq a).symm)
      (hsub (hO.span_n_generators_eq a')) (hG.right_factor_stable a a')
  · intro a a' e
    rw [hbc a]
    have hcov := HomogeneousGenerators.covers_of_spanIn α (halg _ _) (hchart a a') (hsub (hO.span_n_generators_eq a))
      (hsub (hO.span_n_generators_eq a').symm) (by
        rintro _ ⟨i, rfl⟩
        obtain ⟨d, hd, he⟩ := hG.right_generators_cover a a' i
        show _ ∈ Submodule.span _ (α '' Set.range (D.weightedFittingGenerator a'))
        rw [hrange, he]
        exact (mem_span_range_iff _).2 ⟨d, hd, rfl⟩) (ng a e) ⟨e, rfl⟩
    change _ ∈ Submodule.span _ (α '' Set.range (ng a')) at hcov
    rw [hrange] at hcov
    exact (mem_span_range_iff _).1 hcov

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
