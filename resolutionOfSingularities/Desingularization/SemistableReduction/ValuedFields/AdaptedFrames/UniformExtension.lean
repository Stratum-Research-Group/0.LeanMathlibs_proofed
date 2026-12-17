import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Orthogonalization
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j}

lemma exists_repr (r : subring U) : ∃ x : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA),
    (r : U.OO) = ∑ i, U.jO (x.2.1 i) * U.jA (x.2.2 i) := by
  obtain ⟨s, c, m, h⟩ := r.2
  exact ⟨⟨s, (c, m)⟩, h⟩

noncomputable def representative (r : subring U) : Σ s : ℕ, (Fin s → U.O) × (Fin s → U.AA) :=
  Classical.choose (exists_repr r)

lemma repr_spec (r : subring U) : (r : U.OO) = ∑ i, U.jO ((representative r).2.1 i) * U.jA ((representative r).2.2 i) :=
  Classical.choose_spec (exists_repr r)

variable {d d' : ℝ} {δ : U.AA ≃+* U.AA} (hδ : NormalizationDatum U d δ) (hδ' : NormalizationDatum U d' δ.symm)

noncomputable def image {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO :=
  ∑ i, U.jO (normMap hδ (c i)) * U.jA (δ (m i))

include hδ' in
lemma image_eq {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA)
    (h : ∑ i, U.jO (c i) * U.jA (m i) = ∑ i, U.jO (c' i) * U.jA (m' i)) :
    image hδ c m = image hδ c' m' := by
  have hn := norm_repr hδ hδ' (Fin.append c (fun i => -c' i)) (Fin.append m m')
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, map_neg, neg_mul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, h, sub_self, norm_zero, norm_eq_zero] at hn
  exact sub_eq_zero.1 hn

lemma image_add {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    image hδ (Fin.append c c') (Fin.append m m') = image hδ c m + image hδ c' m' := by
  simp [image, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma image_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    image hδ (fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2)
      (fun i => m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) =
      image hδ c m * image hδ c' m' := by
  simp only [image]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

lemma sum_mul_repr {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    (∑ i, U.jO (c i) * U.jA (m i)) * ∑ i, U.jO (c' i) * U.jA (m' i) =
      ∑ i : Fin (s * t), U.jO (c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2) *
        U.jA (m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
    ← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Equiv.symm_apply_apply, map_mul]
  ring

noncomputable def trivialExtension : subring U →+* U.OO where
  toFun r := image hδ (representative r).2.1 (representative r).2.2
  map_one' := by
    rw [image_eq hδ hδ' _ _ (fun _ : Fin 1 => (1 : U.O)) (fun _ => 1)
      (by rw [← repr_spec]; simp)]
    simp [image]
  map_mul' r r' := by
    show image hδ _ _ = image hδ _ _ * image hδ _ _
    rw [← image_mul]; apply image_eq hδ hδ'
    rw [← sum_mul_repr, ← repr_spec, ← repr_spec, ← repr_spec]; rfl
  map_zero' := by
    rw [image_eq hδ hδ' _ _ (Fin.elim0 : Fin 0 → U.O) Fin.elim0 (by rw [← repr_spec]; simp)]
    simp [image]
  map_add' r r' := by
    show image hδ _ _ = image hδ _ _ + image hδ _ _
    rw [← image_add]; apply image_eq hδ hδ'
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
    rw [← repr_spec, ← repr_spec, ← repr_spec]; rfl

lemma uniformExtension_eq (r : subring U) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (h : (r : U.OO) = ∑ i, U.jO (c i) * U.jA (m i)) : trivialExtension hδ hδ' r = image hδ c m :=
  image_eq hδ hδ' _ _ _ _ (by rw [← repr_spec, h])

lemma norm_uniformExtension (r : subring U) : ‖trivialExtension hδ hδ' r‖ = ‖r‖ := by
  show ‖image hδ (representative r).2.1 (representative r).2.2‖ = ‖(r : U.OO)‖
  rw [repr_spec r]
  exact norm_repr hδ hδ' _ _

omit hδ' in
lemma dense_subring : DenseRange (subring U).subtype := by
  rw [Metric.denseRange_iff]
  intro x r hr
  obtain ⟨s, c, g, h⟩ := U.dense x r hr
  exact ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, by rw [dist_eq_norm]; exact h⟩

lemma isUniformEmbedding_subring : IsUniformInducing (subring U).subtype := isUniformEmbedding_subtype_val.isUniformInducing

lemma uniformContinuous_uniformExtension : UniformContinuous (trivialExtension hδ hδ') :=
  (AddMonoidHomClass.isometry_of_norm (trivialExtension hδ hδ') fun r => norm_uniformExtension hδ hδ' r).uniformContinuous

noncomputable def extensionHom : U.OO →+* U.OO :=
  IsDenseInducing.extendRingHom isUniformEmbedding_subring dense_subring (uniformContinuous_uniformExtension hδ hδ')

lemma extensionHom_apply (r : subring U) : extensionHom hδ hδ' r = trivialExtension hδ hδ' r :=
  IsDenseInducing.extend_eq (isUniformEmbedding_subring.isDenseInducing dense_subring) (uniformContinuous_uniformExtension hδ hδ').continuous r

lemma continuous_extensionHom : Continuous (extensionHom hδ hδ') :=
  (uniformContinuous_uniformly_extend isUniformEmbedding_subring dense_subring (uniformContinuous_uniformExtension hδ hδ')).continuous

lemma isometry_extensionHom (x : U.OO) : ‖extensionHom hδ hδ' x‖ = ‖x‖ := by
  refine DenseRange.induction_on dense_subring x
    (isClosed_eq (continuous_norm.comp (continuous_extensionHom hδ hδ')) continuous_norm) fun r => ?_
  show ‖extensionHom hδ hδ' (r : U.OO)‖ = ‖(r : U.OO)‖
  rw [extensionHom_apply, norm_uniformExtension]
  rfl

lemma extensionHom_repr {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    extensionHom hδ hδ' (∑ i, U.jO (c i) * U.jA (m i)) = image hδ c m := by
  have := extensionHom_apply hδ hδ' ⟨_, s, c, m, rfl⟩
  rw [uniformExtension_eq hδ hδ' _ c m rfl] at this
  exact this

lemma extensionHom_embedding_algebra (y : U.AA) : extensionHom hδ hδ' (U.jA y) = U.jA (δ y) := by
  have := extensionHom_repr hδ hδ' (fun _ : Fin 1 => (1 : U.O)) (fun _ => y)
  simpa [image] using this

lemma extensionHom_embedding_integers (f : U.O) : extensionHom hδ hδ' (U.jO f) = U.jO (normMap hδ f) := by
  have := extensionHom_repr hδ hδ' (fun _ : Fin 1 => f) (fun _ => (1 : U.AA))
  simpa [image] using this

lemma extensionHom_inv (hδ'' : NormalizationDatum U d δ.symm.symm) (x : U.OO) :
    extensionHom hδ' hδ'' (extensionHom hδ hδ' x) = x := by
  refine DenseRange.induction_on dense_subring x
    (isClosed_eq ((continuous_extensionHom hδ' hδ'').comp (continuous_extensionHom hδ hδ')) continuous_id) fun r => ?_
  obtain ⟨s, c, m, hr⟩ := r.2
  show extensionHom hδ' hδ'' (extensionHom hδ hδ' (r : U.OO)) = (r : U.OO)
  rw [hr, extensionHom_repr, image, extensionHom_repr, image]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [psi_inv hδ hδ' (c i), RingEquiv.symm_apply_apply]

include hδ' in
theorem isExtension_of (hδ'' : NormalizationDatum U d δ.symm.symm) : ∃ Δ : U.OO ≃+* U.OO, U.IsExtension δ Δ ∧
    (∀ f : U.O, Δ (U.jO f) = U.jO (normMap hδ f)) ∧ Continuous Δ := by
  have hδ3 : NormalizationDatum U d' δ.symm.symm.symm := hδ'
  refine ⟨RingEquiv.ofRingHom (extensionHom hδ hδ') (extensionHom hδ' hδ'')
    (RingHom.ext fun x => extensionHom_inv hδ' hδ'' hδ3 x)
    (RingHom.ext fun x => extensionHom_inv hδ hδ' hδ'' x),
    ⟨fun f => isometry_extensionHom hδ hδ' f, fun y => extensionHom_embedding_algebra hδ hδ' y,
    d, hδ.d1, fun f => ⟨normMap hδ f, extensionHom_embedding_integers hδ hδ' f, supNorm_psi_sub hδ f⟩⟩,
    fun f => extensionHom_embedding_integers hδ hδ' f, continuous_extensionHom hδ hδ'⟩

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization
