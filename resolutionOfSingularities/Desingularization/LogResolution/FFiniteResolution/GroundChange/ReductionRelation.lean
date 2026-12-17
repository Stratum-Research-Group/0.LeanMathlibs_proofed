import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
open scoped NNReal

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

private theorem norm_mul_sub_mul_le_of_norm_sub_le {a b a' b' : E} {r : ℝ} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1)
    (h1 : ‖a - a'‖ ≤ r) (h2 : ‖b - b'‖ ≤ r) : ‖a * b - a' * b'‖ ≤ r := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans h2
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hb').trans h1

private theorem norm_prod_sub_prod_le_of_norm_sub_le {ι : Type*} (s : Finset ι) (f g : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (hfg : ∀ i ∈ s, ‖f i - g i‖ ≤ r) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hgs : ‖∏ i ∈ s, g i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    exact norm_mul_sub_mul_le_of_norm_sub_le (hf j (Finset.mem_insert_self j s)) hgs (hfg j (Finset.mem_insert_self j s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private theorem norm_pow_sub_pow_le_of_norm_sub_le {x y : E} {r : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hxy : ‖x - y‖ ≤ r) (k : ℕ) : ‖x ^ k - y ^ k‖ ≤ r := by
  have := norm_prod_sub_prod_le_of_norm_sub_le (Finset.range k) (fun _ => x) (fun _ => y) hr (fun _ _ => hx)
    (fun _ _ => hy) (fun _ _ => hxy)
  simpa using this

private theorem norm_eval_sub_eval_le_of_norm_sub_le {n : ℕ} (G : MvPolynomial (Fin n) E) (hG : ∀ I, ‖G.coeff I‖ ≤ 1)
    (a b : Fin n → E) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hab : ∀ i, ‖a i - b i‖ ≤ r) : ‖MvPolynomial.eval a G - MvPolynomial.eval b G‖ ≤ r := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr (fun I _ => ?_)
  rw [← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hG I)).trans ?_
  refine norm_prod_sub_prod_le_of_norm_sub_le _ _ _ hr (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => norm_pow_sub_pow_le_of_norm_sub_le hr (ha i) (hb i) (hab i) _)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i)

end

section
variable {E : Type u} [Field E]

private theorem isAlgebraic_adjoin_of_isAlgebraic_closure_union (K' : Subfield E) (Y : Set E) {z : E}
    (hz : IsAlgebraic (Subfield.closure ((K' : Set E) ∪ Y)) z) :
    IsAlgebraic (Algebra.adjoin K' Y) z := by
  rw [← IntermediateField.isAlgebraic_adjoin_iff]
  have hle : Subfield.closure ((K' : Set E) ∪ Y) ≤ (IntermediateField.adjoin K' Y).toSubfield := by
    rw [Subfield.closure_le]
    rintro w (hw | hw)
    · exact (IntermediateField.adjoin K' Y).algebraMap_mem ⟨w, hw⟩
    · exact IntermediateField.subset_adjoin K' Y hw
  obtain ⟨q, hq0, hq⟩ := hz
  let φ : Subfield.closure ((K' : Set E) ∪ Y) →+* IntermediateField.adjoin K' Y :=
    Subfield.inclusion hle
  have hφ : Function.Injective φ := φ.injective
  refine ⟨q.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hq0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  exact hq

private theorem not_algebraicIndependent_of_mem_adjoin_of_isAlgebraic (K' : Subfield E) {m : ℕ} (y : Fin m → E) (T : Set E)
    (hT : ∀ t ∈ T, IsAlgebraic (Algebra.adjoin K' (Set.range y)) t) (b : Fin (m + 1) → E)
    (hb : ∀ i, b i ∈ IntermediateField.adjoin K' (Set.range y ∪ T)) :
    ¬ AlgebraicIndependent K' b := by
  intro hind
  have : FaithfulSMul K' E :=
    (faithfulSMul_iff_algebraMap_injective K' E).mpr Subtype.val_injective
  let M := AlgebraicIndependent.matroid K' E
  have hcl : ∀ S : Set E, ∀ z : E, IsAlgebraic (Algebra.adjoin K' S) z → z ∈ M.closure S := by
    intro S z hz
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact hz
  have hU : Set.range y ∪ T ⊆ M.closure (Set.range y) := by
    rintro w (hw | hw)
    · exact M.subset_closure (Set.range y) (Set.subset_univ _) hw
    · exact hcl _ _ (hT w hw)
  have hbcl : Set.range b ⊆ M.closure (Set.range y) := by
    rintro _ ⟨i, rfl⟩
    refine M.closure_subset_closure_of_subset_closure hU (hcl _ _ ?_)
    rw [← IntermediateField.isAlgebraic_adjoin_iff]
    exact isAlgebraic_algebraMap
      (⟨b i, hb i⟩ : IntermediateField.adjoin K' (Set.range y ∪ T))
  have hI : M.Indep (Set.range b) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hind.to_subtype_range
  have h2 := hI.encard_le_eRk_of_subset hbcl
  rw [Matroid.eRk_closure_eq] at h2
  have h3 := (h2.trans (M.eRk_le_encard _))
  replace h3 := hind.injective.encard_range.symm.le.trans h3
  have h4 : (Set.range y).encard ≤ m := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)
  have h5 := h3.trans h4
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h5
  exact absurd (ENat.natCast_le_natCast.mp h5) (by omega)

private theorem isPBasis_comp_equiv_symm (p : ℕ) {R : Type u} [CommRing R] {ι κ : Type} [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {t : ι → R} (ht : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (t ∘ e.symm) := by
  let E : (ι → Fin p) ≃ (κ → Fin p) := e.arrowCongr (Equiv.refl _)
  have hE : ∀ I, (∏ i, (t ∘ e.symm) i ^ ((E I) i : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [E, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
  have hS : ∀ b : (κ → Fin p) → R, ∑ J, (∏ i, (t ∘ e.symm) i ^ (J i : ℕ)) * b J ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * b (E I) ^ p := by
    intro b
    rw [← E.sum_comp]; simp_rw [hE]
  intro f
  obtain ⟨a, ha, hu⟩ := ht f
  refine ⟨fun J => a (E.symm J), ?_, fun b hb => ?_⟩
  · beta_reduce; rw [hS]; simpa using ha
  · beta_reduce at hb; rw [hS] at hb
    have := hu _ hb
    funext J
    rw [← this]; simp

end

theorem existsReductionRelation_of_existsRingPBasisGenerators (p : ℕ) (hR : ExistsRingPBasisGenerators.{u} p) (hD : ExistsSeparableDenseModel.{u} p) : ExistsReductionRelation.{u} p := by
  intro E _ _ _ _ K' hK' L _ _ D a ha
  by_contra hno
  push Not at hno
  have hs := isPBasis_comp_equiv_symm p finSumFinEquiv D.pbst
  have hτ := isPBasis_comp_equiv_symm p finSumFinEquiv D.pb
  obtain ⟨M, h, -, hτh, hfrac, τA, hτA, hτApb⟩ := hR L D.kst _ hs D.fg _ hτ ∅
  have hgood : D.IsRingPBasisGenerators h := by
    refine ⟨fun i => ?_, fun i => ?_, hfrac, τA ∘ finSumFinEquiv, fun i => ?_, ?_⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inl i)); exact ⟨i', by simpa using hi'⟩
    · obtain ⟨i', hi'⟩ := hτh (finSumFinEquiv (Sum.inr i)); exact ⟨i', by simpa using hi'⟩
    · simp [hτA]
    · have := isPBasis_comp_equiv_symm p finSumFinEquiv.symm hτApb
      simpa using this
  obtain ⟨h', z', hh', hz', hxL⟩ := hD E K' hK' L D M h hgood 1 one_pos
  set LN := Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') with hLN
  have hF : D.completedCompositum ⊆ closure (LN : Set E) := by
    have h1 : Subfield.closure ((K' : Set E) ∪ Set.range D.x) ≤ LN.topologicalClosure := by
      rw [Subfield.closure_le]
      rintro w (hw | ⟨g, rfl⟩)
      · exact LN.le_topologicalClosure
          (Subfield.subset_closure (Or.inl (Or.inl (Subfield.subset_closure (Or.inl hw)))))
      · exact hxL g
    exact closure_minimal h1 LN.isClosed_topologicalClosure
  have happ : ∀ i, ∃ c ∈ LN, ‖a i - c‖ < 1 := fun i => by
    obtain ⟨c, hc, hd⟩ := Metric.mem_closure_iff.mp (hF (ha i).1) 1 one_pos
    exact ⟨c, hc, by rwa [dist_eq_norm] at hd⟩
  choose b hbLN hab using happ
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ i, ‖a i - b i‖ ≤ r :=
    ⟨Finset.univ.sup' Finset.univ_nonempty (fun i => ‖a i - b i‖),
      (norm_nonneg _).trans (Finset.le_sup' (fun i => ‖a i - b i‖) (Finset.mem_univ 0)),
      (Finset.sup'_lt_iff _).mpr (fun i _ => hab i),
      fun i => Finset.le_sup' (fun i => ‖a i - b i‖) (Finset.mem_univ i)⟩
  have hbn : ∀ i, ‖b i‖ ≤ 1 := fun i => by
    have e : b i = a i + (b i - a i) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (ha i).2 (by rw [norm_sub_rev]; exact (hr i).trans hr1.le))
  have hdep : ¬ AlgebraicIndependent K' b := by
    refine not_algebraicIndependent_of_mem_adjoin_of_isAlgebraic K' (D.x ∘ D.y) (Set.range h' ∪ Set.range z') ?_ b ?_
    · rintro t (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact isAlgebraic_adjoin_of_isAlgebraic_closure_union K' _ (hh' i).2.2.isIntegral.isAlgebraic
      · exact isAlgebraic_adjoin_of_isAlgebraic_closure_union K' _ (hz' i).2.2.isIntegral.isAlgebraic
    · intro i
      have hle : LN ≤ (IntermediateField.adjoin K'
          (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z'))).toSubfield := by
        rw [Subfield.closure_le]
        rintro w ((hw | hw) | hw)
        · revert hw w
          show D.adjoinImageCoords ≤ _
          unfold DenseModelData.adjoinImageCoords
          rw [Subfield.closure_le]
          rintro w (hw | hw)
          · exact IntermediateField.algebraMap_mem _ (⟨w, hw⟩ : K')
          · exact IntermediateField.subset_adjoin K' _ (Or.inl hw)
        · exact IntermediateField.subset_adjoin K' _ (Or.inr (Or.inl hw))
        · exact IntermediateField.subset_adjoin K' _ (Or.inr (Or.inr hw))
      exact hle (hbLN i)
  apply hdep
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  have hne : P.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨I0, hI0, hmax⟩ :=
    Finset.exists_max_image P.support (fun I => ‖((P.coeff I : K') : E)‖) hne
  set c : E := ((P.coeff I0 : K') : E) with hcdef
  have hc : c ≠ 0 := by
    have := MvPolynomial.mem_support_iff.mp hI0
    simpa [c] using this
  let G : MvPolynomial (Fin (D.m + 1)) E := MvPolynomial.C c⁻¹ * MvPolynomial.map K'.subtype P
  have hcoeff : ∀ I, G.coeff I = c⁻¹ * ((P.coeff I : K') : E) := fun I => by
    simp [G, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
  have hGle : ∀ I, ‖G.coeff I‖ ≤ 1 := fun I => by
    rw [hcoeff, norm_mul, norm_inv, inv_mul_eq_div, div_le_one (norm_pos_iff.mpr hc)]
    by_cases hI : I ∈ P.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.mp hI]; simp
  have hGa := hno G (fun I => ⟨by
      rw [hcoeff]; exact K'.mul_mem (K'.inv_mem (P.coeff I0).2) (P.coeff I).2,
    hGle I⟩) ⟨I0, by rw [hcoeff, inv_mul_cancel₀ hc, norm_one]⟩
  have hGb : MvPolynomial.eval b G = 0 := by
    simp only [G, map_mul, MvPolynomial.eval_map, MvPolynomial.eval_C]
    rw [MvPolynomial.aeval_def] at hP
    rw [show MvPolynomial.eval₂ K'.subtype b P = 0 from hP, mul_zero]
  have hd := norm_eval_sub_eval_le_of_norm_sub_le G hGle a b hr0 (fun i => (ha i).2) hbn hr
  rw [hGb, sub_zero] at hd
  linarith

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
