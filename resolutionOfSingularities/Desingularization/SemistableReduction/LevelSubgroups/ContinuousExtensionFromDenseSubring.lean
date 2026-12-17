import Desingularization.SemistableReduction.LevelSubgroups.OrthonormalGenerators
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j}

lemma exists_sum_representation (r : denseSubring U) : ∃ x : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA),
    (r : U.OO) = ∑ i, U.jO (x.2.1 i) * U.jA (x.2.2 i) := by
  obtain ⟨s, c, m, h⟩ := r.2
  exact ⟨⟨s, (c, m)⟩, h⟩

noncomputable def chosenRepresentation (r : denseSubring U) : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA) :=
  Classical.choose (exists_sum_representation r)

lemma chosenRepresentation_spec (r : denseSubring U) : (r : U.OO) = ∑ i, U.jO ((chosenRepresentation r).2.1 i) * U.jA ((chosenRepresentation r).2.2 i) :=
  Classical.choose_spec (exists_sum_representation r)

variable {d d' : ℝ} {δ : U.AA ≃+* U.AA} (hδ : MovesByAtMost U d δ) (hδ' : MovesByAtMost U d' δ.symm)

noncomputable def imageSum {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO :=
  ∑ i, U.jO (seriesRingHom hδ (c i)) * U.jA (δ (m i))

include hδ' in
lemma imageSum_eq_of_sum_eq {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA)
    (h : ∑ i, U.jO (c i) * U.jA (m i) = ∑ i, U.jO (c' i) * U.jA (m' i)) :
    imageSum hδ c m = imageSum hδ c' m' := by
  have hn := norm_sum_seriesRingHom_mul_eq hδ hδ' (Fin.append c (fun i => -c' i)) (Fin.append m m')
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, map_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, h, sub_self, norm_zero, norm_eq_zero] at hn
  exact sub_eq_zero.1 hn

lemma imageSum_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    imageSum hδ (Fin.append c c') (Fin.append m m') = imageSum hδ c m + imageSum hδ c' m' := by
  simp [imageSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma imageSum_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    imageSum hδ (fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2)
      (fun i => m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) =
      imageSum hδ c m * imageSum hδ c' m' := by
  simp only [imageSum]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

lemma sum_mul_sum_eq_sum_finProd {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    (∑ i, U.jO (c i) * U.jA (m i)) * ∑ i, U.jO (c' i) * U.jA (m' i) =
      ∑ i : Fin (s * t), U.jO (c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2) *
        U.jA (m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

noncomputable def denseSubringHom : denseSubring U →+* U.OO where
  toFun r := imageSum hδ (chosenRepresentation r).2.1 (chosenRepresentation r).2.2
  map_one' := by
    rw [imageSum_eq_of_sum_eq hδ hδ' _ _ (fun _ : Fin 1 => (1 : U.O)) (fun _ => 1)
      (by rw [← chosenRepresentation_spec]; simp)]
    simp [imageSum]
  map_mul' r r' := by
    show imageSum hδ _ _ = imageSum hδ _ _ * imageSum hδ _ _
    rw [← imageSum_mul]; apply imageSum_eq_of_sum_eq hδ hδ'
    rw [← sum_mul_sum_eq_sum_finProd, ← chosenRepresentation_spec, ← chosenRepresentation_spec, ← chosenRepresentation_spec]; rfl
  map_zero' := by
    rw [imageSum_eq_of_sum_eq hδ hδ' _ _ (Fin.elim0 : Fin 0 → U.O) Fin.elim0 (by rw [← chosenRepresentation_spec]; simp)]
    simp [imageSum]
  map_add' r r' := by
    show imageSum hδ _ _ = imageSum hδ _ _ + imageSum hδ _ _
    rw [← imageSum_append]; apply imageSum_eq_of_sum_eq hδ hδ'
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
    rw [← chosenRepresentation_spec, ← chosenRepresentation_spec, ← chosenRepresentation_spec]; rfl

lemma denseSubringHom_eq_imageSum (r : denseSubring U) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (h : (r : U.OO) = ∑ i, U.jO (c i) * U.jA (m i)) : denseSubringHom hδ hδ' r = imageSum hδ c m :=
  imageSum_eq_of_sum_eq hδ hδ' _ _ _ _ (by rw [← chosenRepresentation_spec, h])

lemma norm_denseSubringHom (r : denseSubring U) : ‖denseSubringHom hδ hδ' r‖ = ‖r‖ := by
  show ‖imageSum hδ (chosenRepresentation r).2.1 (chosenRepresentation r).2.2‖ = ‖(r : U.OO)‖
  rw [chosenRepresentation_spec r]
  exact norm_sum_seriesRingHom_mul_eq hδ hδ' _ _

omit hδ' in
lemma denseRange_denseSubring_subtype : DenseRange (denseSubring U).subtype := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨s, c, g, h⟩ := U.dense x r hr
  exact ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, by rw [dist_eq_norm]; exact h⟩

lemma isUniformInducing_denseSubring_subtype : IsUniformInducing (denseSubring U).subtype := isUniformEmbedding_subtype_val.isUniformInducing

lemma uniformContinuous_denseSubringHom : UniformContinuous (denseSubringHom hδ hδ') :=
  (AddMonoidHomClass.isometry_of_norm (denseSubringHom hδ hδ') fun r => norm_denseSubringHom hδ hδ' r).uniformContinuous

noncomputable def extendRingHom : U.OO →+* U.OO :=
  IsDenseInducing.extendRingHom isUniformInducing_denseSubring_subtype denseRange_denseSubring_subtype (uniformContinuous_denseSubringHom hδ hδ')

lemma extendRingHom_apply_denseSubring (r : denseSubring U) : extendRingHom hδ hδ' r = denseSubringHom hδ hδ' r :=
  IsDenseInducing.extend_eq (isUniformInducing_denseSubring_subtype.isDenseInducing denseRange_denseSubring_subtype) (uniformContinuous_denseSubringHom hδ hδ').continuous r

lemma continuous_extendRingHom : Continuous (extendRingHom hδ hδ') :=
  (uniformContinuous_uniformly_extend isUniformInducing_denseSubring_subtype denseRange_denseSubring_subtype (uniformContinuous_denseSubringHom hδ hδ')).continuous

lemma norm_extendRingHom (x : U.OO) : ‖extendRingHom hδ hδ' x‖ = ‖x‖ := by
  refine DenseRange.induction_on denseRange_denseSubring_subtype x
    (isClosed_eq (continuous_norm.comp (continuous_extendRingHom hδ hδ')) continuous_norm) fun r => ?_
  show ‖extendRingHom hδ hδ' (r : U.OO)‖ = ‖(r : U.OO)‖
  rw [extendRingHom_apply_denseSubring, norm_denseSubringHom]
  rfl

lemma extendRingHom_sum_mul {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    extendRingHom hδ hδ' (∑ i, U.jO (c i) * U.jA (m i)) = imageSum hδ c m := by
  have := extendRingHom_apply_denseSubring hδ hδ' ⟨_, s, c, m, rfl⟩
  rw [denseSubringHom_eq_imageSum hδ hδ' _ c m rfl] at this
  exact this

lemma extendRingHom_affinoidEmbedding (y : U.AA) : extendRingHom hδ hδ' (U.jA y) = U.jA (δ y) := by
  have := extendRingHom_sum_mul hδ hδ' (fun _ : Fin 1 => (1 : U.O)) (fun _ => y)
  simpa [imageSum] using this

lemma extendRingHom_seriesEmbedding (f : U.O) : extendRingHom hδ hδ' (U.jO f) = U.jO (seriesRingHom hδ f) := by
  have := extendRingHom_sum_mul hδ hδ' (fun _ : Fin 1 => f) (fun _ => (1 : U.AA))
  simpa [imageSum] using this

lemma extendRingHom_symm_extendRingHom (hδ'' : MovesByAtMost U d δ.symm.symm) (x : U.OO) :
    extendRingHom hδ' hδ'' (extendRingHom hδ hδ' x) = x := by
  refine DenseRange.induction_on denseRange_denseSubring_subtype x
    (isClosed_eq ((continuous_extendRingHom hδ' hδ'').comp (continuous_extendRingHom hδ hδ')) continuous_id) fun r => ?_
  obtain ⟨s, c, m, hr⟩ := r.2
  show extendRingHom hδ' hδ'' (extendRingHom hδ hδ' (r : U.OO)) = (r : U.OO)
  rw [hr, extendRingHom_sum_mul, imageSum, extendRingHom_sum_mul, imageSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [seriesRingHom_symm_seriesRingHom hδ hδ' (c i), RingEquiv.symm_apply_apply]

include hδ' in
theorem exists_continuous_extension_of_movesByAtMost (hδ'' : MovesByAtMost U d δ.symm.symm) : ∃ Δ : U.OO ≃+* U.OO, U.IsContractingExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (seriesRingHom hδ f)) ∧ Continuous Δ := by
  have hδ3 : MovesByAtMost U d' δ.symm.symm.symm := hδ'
  refine ⟨RingEquiv.ofRingHom (extendRingHom hδ hδ') (extendRingHom hδ' hδ'')
    (RingHom.ext fun x => extendRingHom_symm_extendRingHom hδ' hδ'' hδ3 x)
    (RingHom.ext fun x => extendRingHom_symm_extendRingHom hδ hδ' hδ'' x),
    ⟨fun f => norm_extendRingHom hδ hδ' f, fun y => extendRingHom_affinoidEmbedding hδ hδ' y,
    d, hδ.d1, fun f => ⟨seriesRingHom hδ f, extendRingHom_seriesEmbedding hδ hδ' f, supNorm_seriesRingHom_sub_le hδ f⟩⟩,
    fun f => extendRingHom_seriesEmbedding hδ hδ' f, continuous_extendRingHom hδ hδ'⟩

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
