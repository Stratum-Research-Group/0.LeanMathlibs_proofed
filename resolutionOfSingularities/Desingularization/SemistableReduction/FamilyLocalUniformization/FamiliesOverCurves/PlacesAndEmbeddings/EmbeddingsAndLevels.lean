import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.PlacesAndEmbeddings.PlacesAtRamifiedLevelsDefs
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata Polynomial

theorem finite_embeddings_over : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.FiniteEmbeddingsOver.{u} := by
  intro k _ F _ _ O _ _ _ _ _ _ _ g ι hG E _ _ _
  classical
  let φ : F →+* g.Eb := IsFractionRing.lift (K := F) (g := (ι : O →+* g.Eb)) hG.1
  let _ : Algebra F g.Eb := φ.toAlgebra
  have hφ : ∀ a : O, φ (algebraMap O F a) = ι a := fun a => IsFractionRing.lift_algebraMap hG.1 a
  have key : ∀ τ : {τ : E →+* g.Eb // Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsEmbeddingOver (F := F) g ι τ}, ∀ r : F, τ.1 (algebraMap F E r) = algebraMap F g.Eb r := by
    intro τ r
    have : (τ.1.comp (algebraMap F E)) = φ := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors O) ?_
      ext a
      simp only [RingHom.comp_apply]
      rw [τ.2 a, hφ a]
    exact congrArg (fun f : F →+* g.Eb => f r) this
  refine Finite.of_injective (β := E →ₐ[F] g.Eb) (fun τ => { τ.1 with commutes' := key τ }) ?_
  intro τ τ' h
  apply Subtype.ext
  ext x
  exact congrArg (fun f : E →ₐ[F] g.Eb => f x) h

theorem exists_level_adjoining_root : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelAdjoiningRoot.{u} := by
  intro kk _ g L₂ c ϖ hc hϖ
  classical
  have hne : ϖ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hϖ
    exact L₂.ne hϖ.symm
  have hlt : g.vE ϖ < 1 := by
    by_contra hcon
    have h1 : 1 ≤ g.vE ϖ := not_lt.1 hcon
    have h2 : 1 ≤ g.vE ϖ ^ c := one_le_pow₀ h1
    rw [← map_pow, hϖ] at h2
    exact absurd L₂.lt (not_lt.2 h2)
  have hmem : ϖ ∈ L₂.E ⊔ IntermediateField.adjoin kk {ϖ} :=
    (le_sup_right : IntermediateField.adjoin kk {ϖ} ≤ _) (IntermediateField.mem_adjoin_simple_self kk ϖ)
  refine ⟨{ E := L₂.E ⊔ IntermediateField.adjoin kk {ϖ}
            le := L₂.le.trans le_sup_left
            fin := ?_
            ϖ := ϖ
            mem := hmem
            ne := hne
            lt := hlt
            unif := ?_ }, rfl, rfl⟩
  · obtain ⟨s₂, hs₂⟩ := L₂.fin
    refine ⟨insert ϖ s₂, ?_⟩
    conv_lhs => rw [hs₂]
    rw [← IntermediateField.adjoin_union]
    congr 1
    ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff]
    tauto
  · intro x hx hx1
    refine ⟨x / ϖ, IntermediateField.div_mem _ hx hmem, ?_, by field_simp⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · obtain ⟨a, ha, hxa⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_eq_sum_pow_of_mem_sup_adjoin L₂.E ϖ c (by omega) (by rw [hϖ]; exact L₂.mem) x hx
      obtain ⟨k, hk⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_valuation_sum_eq_zpow_of_pow_eq g.vE (L₂.E : Set g.Eb) L₂.ϖ ϖ c hne hlt hϖ
        (fun y hy hy0 => Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.UniformizerValuation.exists_valuation_eq_zpow L₂ y hy hy0) a ha (by rw [← hxa]; exact hx0)
      rw [← hxa] at hk
      have hq0 : g.vE ϖ ≠ 0 := (g.vE.ne_zero_iff).2 hne
      rw [map_div₀, hk, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add₀ hq0]
      rw [hk] at hx1
      exact Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.zpow_sub_one_le_one_of_zpow_lt_one hq0 hlt hx1

theorem exists_extension_adjoining_root : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionAdjoiningRoot.{u} := by
  intro F _ E₂ _ _ _ ϖ c hc
  classical
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E₂ (AlgebraicClosure E₂) ϖ) (by omega : 0 < c)
  let E' := IntermediateField.adjoin E₂ {z}
  have hint : IsIntegral E₂ z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional E₂ E' := IntermediateField.adjoin.finiteDimensional hint
  refine ⟨E', inferInstance, inferInstance, FiniteDimensional.trans F E₂ E', algebraMap E₂ E',
    ⟨z, IntermediateField.mem_adjoin_simple_self E₂ z⟩, fun a => (IsScalarTower.algebraMap_apply F E₂ E' a).symm, Subtype.ext hz, ?_⟩
  intro x
  obtain ⟨a, ha⟩ := Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata.exists_eq_sum_pow_of_mem_adjoin (F := E₂) z c (by omega) ϖ hz x.1 x.2
  refine ⟨a, Subtype.ext ?_⟩
  rw [ha]
  simp

theorem exists_level_of_embedding_of_uniformizer : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsLevelOfEmbeddingOfUniformizer.{u} := by
  intro k _ F _ _ O _ _ _ _ _ _ _ g ι hG E _ _ _ τ ϖ hτ hϖ
  classical
  obtain ⟨hinj, hE₀, hval, hint, -⟩ := hG
  let R : IntermediateField k g.Eb := Subfield.toIntermediateField τ.fieldRange
    (fun c => ⟨algebraMap F E (algebraMap O F (algebraMap k O c)), by rw [hτ]; exact ι.commutes c⟩)
  have hR : ∀ x, x ∈ R ↔ ∃ y, τ y = x := fun x => Iff.rfl
  have hle : g.E₀ ≤ R := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (hE₀ x).1 hx
    exact ⟨algebraMap F E (algebraMap O F a) / algebraMap F E (algebraMap O F b), by rw [map_div₀, hτ, hτ]⟩
  have hF : ∀ r : F, τ (algebraMap F E r) ∈ g.E₀ := by
    intro r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O) r
    rw [map_div₀, map_div₀, hτ, hτ]
    exact (hE₀ _).2 ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩
  let B := Module.finBasis F E
  let s : Finset g.Eb := Finset.univ.image (fun i => τ (B i))
  refine ⟨{ E := R, le := hle, fin := ⟨s, ?_⟩, ϖ := τ ϖ, mem := ⟨ϖ, rfl⟩, ne := (map_ne_zero τ).2 hϖ.1, lt := hϖ.2.1, unif := ?_ }, hR, rfl⟩
  · apply le_antisymm
    · rintro x ⟨y, rfl⟩
      rw [← B.sum_repr y, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      refine mul_mem (IntermediateField.subset_adjoin _ _ (Or.inl (hF _))) (IntermediateField.subset_adjoin _ _ (Or.inr ?_))
      simp [s]
    · refine IntermediateField.adjoin_le_iff.2 ?_
      rintro x (hx | hx)
      · exact hle hx
      · simp only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
        obtain ⟨i, rfl⟩ := hx
        exact ⟨B i, rfl⟩
  · rintro x ⟨y, rfl⟩ hlt
    refine ⟨τ (y / ϖ), ⟨_, rfl⟩, ?_, ?_⟩
    · rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ (hϖ.2.2 y hlt) zero_le
    · rw [map_div₀, mul_div_cancel₀ _ ((map_ne_zero τ).2 hϖ.1)]

theorem exists_finite_extension_containing_levels : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsFiniteExtensionContainingLevels.{u} := by
  intro k _ F _ _ m O _ _ _ _ _ _ _ g ι hG La
  classical
  let φ : ∀ i, F →+* (g i).Eb := fun i =>
    IsFractionRing.lift (K := F) (g := ((ι i : O i →ₐ[k] (g i).Eb) : O i →+* (g i).Eb)) (hG i).1
  have hφ : ∀ i (a : O i), φ i (algebraMap (O i) F a) = ι i a := fun i a => IsFractionRing.lift_algebraMap (hG i).1 a
  have hφE : ∀ i (x : (g i).Eb), x ∈ (g i).E₀ → ∃ r : F, φ i r = x := by
    intro i x hx
    obtain ⟨a, b, hb, rfl⟩ := ((hG i).2.1 x).1 hx
    exact ⟨algebraMap _ F a / algebraMap _ F b, by rw [map_div₀, hφ, hφ]⟩
  have hφm : ∀ i (r : F), φ i r ∈ (g i).E₀ := by
    intro i r
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := O i) r
    rw [map_div₀, hφ, hφ]
    exact ((hG i).2.1 _).2 ⟨a, b, nonZeroDivisors.ne_zero hb, rfl⟩
  have halg : ∀ i (x : (g i).Eb), ∃ P : F[X], P ≠ 0 ∧ (P.map (φ i)).IsRoot x := by
    intro i x
    obtain ⟨p, hp0, hp⟩ := (g i).algc x
    let f : F →+* (g i).E₀ := (φ i).codRestrict (g i).E₀ (hφm i)
    have hf : Function.Surjective f := fun y => by
      obtain ⟨r, hr⟩ := hφE i y.1 y.2
      exact ⟨r, Subtype.ext hr⟩
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective f hf p
    refine ⟨q, fun h => hp0 (by rw [h, Polynomial.map_zero]), ?_⟩
    rw [aeval_def, eval₂_map] at hp
    rw [IsRoot.def, eval_map]
    exact hp
  choose Pc hPc0 hPc using halg
  choose s hs using fun i => (La i).fin
  let P : F[X] := ∏ i, ∏ x ∈ s i, Pc i x
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun x _ => hPc0 i x
  refine ⟨P.SplittingField, inferInstance, inferInstance, IsSplittingField.finiteDimensional P.SplittingField P, ?_⟩
  intro i τ hτ
  have hcomp : τ.comp (algebraMap F P.SplittingField) = φ i := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (O i)) ?_
    ext a
    simp only [RingHom.comp_apply]
    rw [hτ a, hφ i a]
  let R : IntermediateField k (g i).Eb := Subfield.toIntermediateField τ.fieldRange
    (fun c => ⟨algebraMap F _ (algebraMap (O i) F (algebraMap k (O i) c)), by rw [hτ]; exact (ι i).commutes c⟩)
  have hle : (La i).E ≤ R := by
    rw [hs i]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro x (hx | hx)
    · obtain ⟨r, rfl⟩ := hφE i x hx
      exact ⟨algebraMap F _ r, congrArg (fun f : F →+* (g i).Eb => f r) hcomp⟩
    · have hroot : ((P.map (algebraMap F P.SplittingField)).map τ).IsRoot x := by
        rw [Polynomial.map_map, hcomp, IsRoot.def, eval_map]
        have h1 : Pc i x ∣ P := (Finset.dvd_prod_of_mem _ hx).trans (Finset.dvd_prod_of_mem (fun i => ∏ x ∈ s i, Pc i x) (Finset.mem_univ i))
        obtain ⟨Q, hQ⟩ := h1
        have h2 := hPc i x
        rw [IsRoot.def, eval_map] at h2
        rw [hQ, eval₂_mul, h2, zero_mul]
      exact (SplittingField.splits P).mem_range_of_isRoot (Polynomial.map_ne_zero hP0) hroot
  exact fun x hx => hle hx

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
