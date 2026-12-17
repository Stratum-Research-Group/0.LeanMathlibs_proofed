import Desingularization.LogResolution.FFiniteResolution.GroundChange.CompletedCompositum
open MvPolynomial

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence
open Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

private lemma norm_add_le_max (a b : E) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

private lemma norm_add_lt_of_norm_lt {a b : E} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) : ‖a + b‖ < r :=
  lt_of_le_of_lt (norm_add_le_max a b) (max_lt ha hb)

private lemma norm_sum_lt_of_norm_lt {ι : Type*} (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.cons_induction with
  | empty => simpa using hr
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact norm_add_lt_of_norm_lt (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

private lemma norm_sum_le_of_norm_le {ι : Type*} (s : Finset ι) (f : ι → E) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.cons_induction with
  | empty => simpa using hr
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (norm_add_le_max _ _).trans (max_le (h a (Finset.mem_cons_self a s))
      (ih fun i hi => h i (Finset.mem_cons_of_mem hi)))

private lemma norm_mul_sub_mul_lt_one {a a' b b' : E} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) (h1 : ‖a - a'‖ < 1)
    (h2 : ‖b - b'‖ < 1) : ‖a * b - a' * b'‖ < 1 := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine norm_add_lt_of_norm_lt ?_ ?_
  · rw [norm_mul]
    calc ‖a‖ * ‖b - b'‖ ≤ 1 * ‖b - b'‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact h2
  · rw [norm_mul]
    calc ‖a - a'‖ * ‖b'‖ ≤ ‖a - a'‖ * 1 := mul_le_mul_of_nonneg_left hb' (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact h1

private lemma norm_le_one_of_norm_sub_lt_one {a a' : E} (ha : ‖a‖ ≤ 1) (h : ‖a - a'‖ < 1) : ‖a'‖ ≤ 1 := by
  have e : a' = a + -(a - a') := by ring
  rw [e]
  refine (norm_add_le_max _ _).trans (max_le ha ?_)
  rw [norm_neg]; exact h.le

private lemma norm_pow_le_one {a : E} (ha : ‖a‖ ≤ 1) (k : ℕ) : ‖a ^ k‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha

private lemma norm_pow_sub_pow_lt_one {a a' : E} (ha : ‖a‖ ≤ 1) (ha' : ‖a'‖ ≤ 1) (h : ‖a - a'‖ < 1) (k : ℕ) :
    ‖a ^ k - a' ^ k‖ < 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_lt_one (norm_pow_le_one ha k) ha' ih h

private lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) h

private lemma norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (f g : ι → E) (hf : ∀ i ∈ s, ‖f i‖ ≤ 1)
    (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (h : ∀ i ∈ s, ‖f i - g i‖ < 1) :
    ‖∏ i ∈ s, f i - ∏ i ∈ s, g i‖ < 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    exact norm_mul_sub_mul_lt_one (hf a (Finset.mem_cons_self a s))
      (norm_prod_le_one s g fun i hi => hg i (Finset.mem_cons_of_mem hi))
      (h a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)) (fun i hi => hg i (Finset.mem_cons_of_mem hi))
        (fun i hi => h i (Finset.mem_cons_of_mem hi)))

variable (K' : Subfield E) {m : ℕ}

private lemma aeval_eq_sum_coeff_mul_prod_pow (u : Fin m → E) (G : MvPolynomial (Fin m) K') :
    aeval u G = ∑ d ∈ G.support, ((G.coeff d : K') : E) * ∏ i, u i ^ d i := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; rfl

private lemma eval_map_subtype_eq_aeval (u : Fin m → E) (G : MvPolynomial (Fin m) K') :
    MvPolynomial.eval u (MvPolynomial.map K'.subtype G) = aeval u G := by
  rw [MvPolynomial.eval_map]; rfl

private lemma norm_aeval_le_of_norm_coeff_le (u : Fin m → E) (hu : ∀ i, ‖u i‖ ≤ 1) (G : MvPolynomial (Fin m) K') {C : ℝ}
    (hC : 0 ≤ C) (hG : ∀ I, ‖((G.coeff I : K') : E)‖ ≤ C) : ‖aeval u G‖ ≤ C := by
  rw [aeval_eq_sum_coeff_mul_prod_pow]
  refine norm_sum_le_of_norm_le _ _ hC fun d _ => ?_
  rw [norm_mul]
  calc ‖((G.coeff d : K') : E)‖ * ‖∏ i, u i ^ d i‖ ≤ C * 1 :=
        mul_le_mul (hG d) (norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hu i) _) (norm_nonneg _) hC
    _ = C := mul_one C

private lemma exists_norm_coeff_le_norm_coeff (G : MvPolynomial (Fin m) K') :
    ∃ I, ∀ J, ‖((G.coeff J : K') : E)‖ ≤ ‖((G.coeff I : K') : E)‖ := by
  rcases G.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, fun J => ?_⟩
    have h0 : G.coeff J = 0 := by
      rw [← MvPolynomial.notMem_support_iff, h]; exact Finset.notMem_empty J
    rw [h0]; simp
  · obtain ⟨I, -, hI⟩ := Finset.exists_max_image G.support (fun J => ‖((G.coeff J : K') : E)‖) h
    refine ⟨I, fun J => ?_⟩
    by_cases hJ : J ∈ G.support
    · exact hI J hJ
    · rw [MvPolynomial.notMem_support_iff.mp hJ]; simp

private lemma exists_norm_aeval_le_norm_coeff (u : Fin m → E) (hu : ∀ i, ‖u i‖ ≤ 1) (G : MvPolynomial (Fin m) K') :
    ∃ I, ‖aeval u G‖ ≤ ‖((G.coeff I : K') : E)‖ := by
  obtain ⟨I, hI⟩ := exists_norm_coeff_le_norm_coeff K' G
  exact ⟨I, norm_aeval_le_of_norm_coeff_le K' u hu G (norm_nonneg _) hI⟩

private lemma norm_aeval_sub_aeval_lt_one (u u' : Fin m → E) (hu : ∀ i, ‖u i‖ ≤ 1) (hu' : ∀ i, ‖u' i‖ ≤ 1)
    (hn : ∀ i, ‖u i - u' i‖ < 1) (G : MvPolynomial (Fin m) K') (hG : ∀ I, ‖((G.coeff I : K') : E)‖ ≤ 1) :
    ‖aeval u G - aeval u' G‖ < 1 := by
  rw [aeval_eq_sum_coeff_mul_prod_pow, aeval_eq_sum_coeff_mul_prod_pow, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_norm_lt _ _ one_pos fun d _ => ?_
  rw [← mul_sub, norm_mul]
  calc ‖((G.coeff d : K') : E)‖ * ‖∏ i, u i ^ d i - ∏ i, u' i ^ d i‖
        ≤ 1 * ‖∏ i, u i ^ d i - ∏ i, u' i ^ d i‖ := mul_le_mul_of_nonneg_right (hG d) (norm_nonneg _)
    _ < 1 := by
      rw [one_mul]
      exact norm_prod_sub_prod_lt_one _ _ _ (fun i _ => norm_pow_le_one (hu i) _) (fun i _ => norm_pow_le_one (hu' i) _)
        (fun i _ => norm_pow_sub_pow_lt_one (hu i) (hu' i) (hn i) _)

private lemma algebraicIndependent_of_norm_sub_lt_one (w w' : Fin m → E) (hG : IsGaussVariables K' w) (hw' : ∀ i, ‖w' i‖ ≤ 1)
    (hn : ∀ i, ‖w i - w' i‖ < 1) : AlgebraicIndependent K' w' := by
  rw [algebraicIndependent_iff]
  intro G hG0
  by_contra hne
  obtain ⟨I, hI⟩ := exists_norm_coeff_le_norm_coeff K' G
  have hμ : G.coeff I ≠ 0 := by
    intro h0
    apply hne
    ext J
    have h1 := hI J
    rw [h0] at h1
    simp only [ZeroMemClass.coe_zero, norm_zero] at h1
    have h2 : ((G.coeff J : K') : E) = 0 := norm_le_zero_iff.mp h1
    simpa using h2
  have hμn : 0 < ‖((G.coeff I : K') : E)‖ := norm_pos_iff.mpr (by simpa using hμ)
  set G1 := MvPolynomial.C (G.coeff I)⁻¹ * G with hG1
  have hc : ∀ J, ‖((G1.coeff J : K') : E)‖ ≤ 1 := by
    intro J
    rw [hG1, MvPolynomial.coeff_C_mul]
    push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hμn, mul_one]
    exact hI J
  have h1 : aeval w' G1 = 0 := by rw [hG1, map_mul, hG0, mul_zero]
  have h2 := norm_aeval_sub_aeval_lt_one K' w w' hG.1 hw' hn G1 hc
  rw [h1, sub_zero] at h2
  have h3 := hG.2 (MvPolynomial.map K'.subtype G1) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (G1.coeff J).2) I
  rw [MvPolynomial.coeff_map, eval_map_subtype_eq_aeval] at h3
  have h4 : G1.coeff I = 1 := by rw [hG1, MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hμ]
  rw [h4] at h3
  simp only [Subfield.subtype_apply, OneMemClass.coe_one, norm_one] at h3
  linarith

end
end ResidualIndependence
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence
open Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable (p : ℕ)

private lemma isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (e : ι' ≃ ι) (t : ι → R) (h : IsPBasis p t) : IsPBasis p (t ∘ e) := by
  intro f
  obtain ⟨a, ha, huniq⟩ := h f
  let E2 : (ι' → Fin p) ≃ (ι → Fin p) := e.arrowCongr (Equiv.refl _)
  have key : ∀ b : (ι → Fin p) → R, ∑ J, (∏ i', (t ∘ e) i' ^ (J i' : ℕ)) * b (E2 J) ^ p =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * b I ^ p := by
    intro b
    refine Fintype.sum_equiv E2 _ _ (fun J => ?_)
    congr 1
    exact Fintype.prod_equiv e _ _ (fun i' => by simp [E2, Equiv.arrowCongr_apply])
  refine ⟨fun J => a (E2 J), ?_, fun a' ha' => ?_⟩
  · show f = _
    rw [key]; exact ha
  have h2 : (fun I => a' (E2.symm I)) = a := huniq _ (by
    show f = _
    rw [← key]; simp only [Equiv.symm_apply_apply]; exact ha')
  funext J
  rw [← h2]
  simp

private lemma exists_isRingPBasisGenerators (hR : ExistsRingPBasisGenerators.{u} p) {E : Type u} [NormedField E] {K' : Subfield E} {L : Type u}
    [Field L] [CharP L p] (D : DenseModelData p K' L) : ∃ (M : ℕ) (h : Fin M → L), D.IsRingPBasisGenerators h := by
  obtain ⟨M, h, -, hτ, hfr, τA, hτA, hpb⟩ := hR L D.kst (Sum.elim D.s0 D.ss ∘ finSumFinEquiv.symm)
    (isPBasis_comp_equiv p _ _ D.pbst) D.fg (Sum.elim D.tb D.y ∘ finSumFinEquiv.symm) (isPBasis_comp_equiv p _ _ D.pb) ∅
  refine ⟨M, h, fun i => ?_, fun i => ?_, hfr, τA ∘ finSumFinEquiv, fun i => ?_, isPBasis_comp_equiv p _ _ hpb⟩
  · obtain ⟨i', hi'⟩ := hτ (finSumFinEquiv (Sum.inl i))
    exact ⟨i', by simpa using hi'⟩
  · obtain ⟨i', hi'⟩ := hτ (finSumFinEquiv (Sum.inr i))
    exact ⟨i', by simpa using hi'⟩
  · simpa using hτA (finSumFinEquiv i)

end

section
variable {E : Type u} [Field E] (K' : Subfield E) {m : ℕ}

private lemma isIntegral_adjoin_of_isAlgebraic (w' y : Fin m → E) (hw : AlgebraicIndependent K' w') (T : Set E)
    (hT : ∀ t ∈ T, IsAlgebraic (Algebra.adjoin K' (Set.range y)) t)
    (hwT : ∀ i, IsAlgebraic (Algebra.adjoin K' (Set.range y)) (w' i)) :
    ∀ g ∈ Set.range y ∪ T, IsIntegral (IntermediateField.adjoin K' (Set.range w')) g := by
  have : FaithfulSMul K' E := (faithfulSMul_iff_algebraMap_injective K' E).mpr (algebraMap K' E).injective
  set M := AlgebraicIndependent.matroid K' E
  have mem : ∀ (s : Set E) (a : E), a ∈ M.closure s ↔ IsAlgebraic (Algebra.adjoin K' s) a := by
    intro s a
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe]
    exact Subalgebra.mem_algebraicClosure _ _
  have hI : M.Indep (Set.range w') := AlgebraicIndependent.matroid_indep_iff.mpr hw.to_subtype_range
  have hIX : Set.range w' ⊆ M.closure (Set.range y) := by
    rintro _ ⟨i, rfl⟩; exact (mem _ _).mpr (hwT i)
  obtain ⟨J, hJ, hSubsetBasis⟩ := hI.subset_isBasis_of_subset hIX (by simp [M])
  have hJe : J.encard ≤ (Set.range w').encard := by
    rw [hJ.encard_eq_eRk, M.eRk_closure_eq]
    refine (M.eRk_le_encard _).trans ((?_ : (Set.range y).encard ≤ ENat.card (Fin m)).trans
      hw.injective.encard_range.ge)
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by rw [Set.encard_univ])
  have hJfin : J.Finite := Set.finite_of_encard_le_coe (k := m) (hJe.trans (by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)))
  have hEq : Set.range w' = J := Set.Finite.eq_of_subset_of_encard_le' hJfin hSubsetBasis hJe
  have hsub : M.closure (Set.range y) ⊆ M.closure (Set.range w') := by
    rw [hEq]; exact hJ.subset_closure
  intro g hg
  have hg' : g ∈ M.closure (Set.range y) := by
    rcases hg with ⟨i, rfl⟩ | hgT
    · exact M.subset_closure _ (by simp [M]) ⟨i, rfl⟩
    · exact (mem _ _).mpr (hT g hgT)
  have h1 := (mem _ _).mp (hsub hg')
  exact (IntermediateField.isAlgebraic_adjoin_iff.mpr h1).isIntegral

end
end ResidualIndependence
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence
open Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

section
variable {E : Type u} [Field E] (K' : Subfield E) {m : ℕ}

private lemma isAlgebraic_adjoin_of_isSeparable (y : Fin m → E) (t : E)
    (ht : IsSeparable (Subfield.closure ((K' : Set E) ∪ Set.range y)) t) :
    IsAlgebraic (Algebra.adjoin K' (Set.range y)) t := by
  set Kxy := Subfield.closure ((K' : Set E) ∪ Set.range y)
  set K1 := IntermediateField.adjoin K' (Set.range y)
  have hle : ∀ c ∈ Kxy, c ∈ K1 := by
    intro c hc
    refine (Subfield.closure_le (t := K1.toSubfield)).mpr ?_ hc
    rintro z (hz | ⟨i, rfl⟩)
    · exact K1.algebraMap_mem ⟨z, hz⟩
    · exact IntermediateField.subset_adjoin K' _ ⟨i, rfl⟩
  let alg : Algebra Kxy K1 := RingHom.toAlgebra
    { toFun := fun c => ⟨c, hle c c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have : IsScalarTower Kxy K1 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral K1 t := ht.isIntegral.tower_top
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h1.isAlgebraic

private lemma isAlgebraic_adjoin_of_mem_closure (y : Fin m → E) (T1 T2 : Set E)
    (hT : ∀ t ∈ T1 ∪ T2, IsAlgebraic (Algebra.adjoin K' (Set.range y)) t) (a : E)
    (ha : a ∈ Subfield.closure ((Subfield.closure ((K' : Set E) ∪ Set.range y) : Set E) ∪ T1 ∪ T2)) :
    IsAlgebraic (Algebra.adjoin K' (Set.range y)) a := by
  set K1 := IntermediateField.adjoin K' (Set.range y)
  set Ac := algebraicClosure K1 E
  have hK1 : ∀ z ∈ Subfield.closure ((K' : Set E) ∪ Set.range y), z ∈ K1 := by
    intro z hz
    refine (Subfield.closure_le (t := K1.toSubfield)).mpr ?_ hz
    rintro z (hz | ⟨i, rfl⟩)
    · exact K1.algebraMap_mem ⟨z, hz⟩
    · exact IntermediateField.subset_adjoin K' _ ⟨i, rfl⟩
  have hsub : ∀ z ∈ Subfield.closure ((Subfield.closure ((K' : Set E) ∪ Set.range y) : Set E) ∪ T1 ∪ T2),
      z ∈ Ac := by
    intro z hz
    refine (Subfield.closure_le (t := Ac.toSubfield)).mpr ?_ hz
    rintro z ((hz | hz) | hz)
    · exact mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap (⟨z, hK1 z hz⟩ : K1))
    · exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr (hT z (Or.inl hz)))
    · exact mem_algebraicClosure_iff.mpr (IntermediateField.isAlgebraic_adjoin_iff.mpr (hT z (Or.inr hz)))
  exact IntermediateField.isAlgebraic_adjoin_iff.mp (mem_algebraicClosure_iff.mp (hsub a ha))

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] (K' : Subfield E) {m : ℕ}

private def IsResiduallyIndependent (w' : Fin m → E) (B : Set E) {n : ℕ} (b : Fin n → E) : Prop :=
  (∀ i, b i ∈ B ∧ ‖b i‖ ≤ 1) ∧ ∀ P : Fin n → MvPolynomial (Fin m) K',
    (∀ i I, ‖(((P i).coeff I : K') : E)‖ ≤ 1) → ‖∑ i, aeval w' (P i) * b i‖ < 1 →
      ∀ i I, ‖(((P i).coeff I : K') : E)‖ < 1

private lemma exists_mul_eq_of_mem_intermediateField_adjoin (w' : Fin m → E) (c : E) (hc : c ∈ IntermediateField.adjoin K' (Set.range w')) :
    ∃ r ∈ Algebra.adjoin K' (Set.range w'), ∃ s ∈ Algebra.adjoin K' (Set.range w'), s ≠ 0 ∧ c * s = r := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hc
  by_cases h0 : s = 0
  · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, div_mul_cancel₀ r h0⟩

private lemma exists_aeval_eq_of_mem_adjoin (w' : Fin m → E) {a : E} (ha : a ∈ Algebra.adjoin K' (Set.range w')) :
    ∃ G : MvPolynomial (Fin m) K', aeval w' G = a := by
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma length_le_finrank_of_independent (w' : Fin m → E)
    (B : IntermediateField (IntermediateField.adjoin K' (Set.range w')) E)
    [FiniteDimensional (IntermediateField.adjoin K' (Set.range w')) B] {n : ℕ} (b : Fin n → E)
    (hb : IsResiduallyIndependent K' w' (B : Set E) b) :
    n ≤ Module.finrank (IntermediateField.adjoin K' (Set.range w')) B := by
  have hli : LinearIndependent (IntermediateField.adjoin K' (Set.range w')) b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hne
    push Not at hne
    obtain ⟨i0, hi0⟩ := hne
    choose r hr s hs hs0 hrs using fun i => exists_mul_eq_of_mem_intermediateField_adjoin K' w' (g i : E) (g i).2
    set Sm := ∏ i, s i
    have hSm : Sm ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hs0 i
    have hmem : ∀ i, Sm * (g i : E) ∈ Algebra.adjoin K' (Set.range w') := by
      intro i
      have e : Sm * (g i : E) = r i * ∏ j ∈ Finset.univ.erase i, s j := by
        rw [← hrs i, show Sm = s i * ∏ j ∈ Finset.univ.erase i, s j from
          (Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i)).symm]; ring
      rw [e]
      exact Subalgebra.mul_mem _ (hr i) (Subalgebra.prod_mem _ fun j _ => hs j)
    choose G hG using fun i => exists_aeval_eq_of_mem_adjoin K' w' (hmem i)
    have hsum : ∑ i, aeval w' (G i) * b i = 0 := by
      simp_rw [hG]
      have e : ∑ i, Sm * (g i : E) * b i = Sm * ∑ i, g i • b i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc]; rfl
      rw [e, hg, mul_zero]
    have hGi0 : G i0 ≠ 0 := by
      intro h0
      have h1 := hG i0
      rw [h0, map_zero] at h1
      exact mul_ne_zero hSm (by simpa using hi0) h1.symm
    choose I hI using fun i => exists_norm_coeff_le_norm_coeff K' (G i)
    obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ
      (fun i => ‖(((G i).coeff (I i) : K') : E)‖) ⟨i0, Finset.mem_univ _⟩
    have hμ : (G i1).coeff (I i1) ≠ 0 := by
      intro h0
      apply hGi0
      ext J
      have h1 := (hI i0 J).trans (hi1 i0 (Finset.mem_univ _))
      rw [h0] at h1
      simp only [ZeroMemClass.coe_zero, norm_zero] at h1
      have h2 : (((G i0).coeff J : K') : E) = 0 := norm_le_zero_iff.mp h1
      simpa using h2
    have hμn : 0 < ‖(((G i1).coeff (I i1) : K') : E)‖ := norm_pos_iff.mpr (by simpa using hμ)
    have hP := hb.2 (fun i => MvPolynomial.C ((G i1).coeff (I i1))⁻¹ * G i) (fun i J => by
        rw [MvPolynomial.coeff_C_mul]
        push_cast
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ hμn, mul_one]
        exact (hI i J).trans (hi1 i (Finset.mem_univ _))) (by
        simp only [map_mul, MvPolynomial.aeval_C, mul_assoc]
        rw [← Finset.mul_sum, hsum, mul_zero, norm_zero]
        exact one_pos) i1 (I i1)
    rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hμ] at hP
    simp at hP
  have hli' : LinearIndependent (IntermediateField.adjoin K' (Set.range w')) (fun i => (⟨b i, (hb.1 i).1⟩ : B)) :=
    LinearIndependent.of_comp (B.val.toLinearMap) hli
  simpa using hli'.fintype_card_le_finrank

private lemma exists_maximal_length_independent_family (w' : Fin m → E)
    (B : IntermediateField (IntermediateField.adjoin K' (Set.range w')) E)
    [FiniteDimensional (IntermediateField.adjoin K' (Set.range w')) B] :
    ∃ (r : ℕ) (b : Fin r → E), IsResiduallyIndependent K' w' (B : Set E) b ∧ ∀ b' : Fin (r + 1) → E, ¬ IsResiduallyIndependent K' w' (B : Set E) b' := by
  classical
  have hP0 : ∃ b : Fin 0 → E, IsResiduallyIndependent K' w' (B : Set E) b := ⟨Fin.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0⟩
  obtain ⟨b, hb⟩ := Nat.findGreatest_spec (P := fun n => ∃ b : Fin n → E, IsResiduallyIndependent K' w' (B : Set E) b)
    (Nat.zero_le (Module.finrank (IntermediateField.adjoin K' (Set.range w')) B)) hP0
  exact ⟨_, b, hb, fun b' hb' =>
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (length_le_finrank_of_independent K' w' B b' hb') ⟨b', hb'⟩⟩

end
end ResidualIndependence
end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
namespace ResidualIndependence
open Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization

variable (p : ℕ)

private lemma exists_family_approximating_unit_ball {E : Type u} [NormedField E] [IsUltrametricDist E] {K' : Subfield E} {L : Type u}
    [Field L] (D : DenseModelData p K' L) (w : Fin D.m → E) (hw : ∀ i, w i ∈ D.completedCompositum ∧ ‖w i‖ ≤ 1) (hG : IsGaussVariables K' w)
    {M : ℕ} (h' : Fin M → E) (z' : Fin D.e'' → E)
    (hh' : ∀ i, h' i ∈ D.completedRingCompositum ∧ IsSeparable D.adjoinImageCoords (h' i)) (hz' : ∀ b, z' b ∈ D.completedRingCompositum ∧ IsSeparable D.adjoinImageCoords (z' b))
    (hxL : ∀ g : L, D.x g ∈ closure (Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') : Set E)) :
    ∃ (d : ℕ) (b : Fin d → E), (∀ i, b i ∈ D.completedCompositum ∧ ‖b i‖ ≤ 1) ∧ ∀ a ∈ D.completedCompositum, ‖a‖ ≤ 1 →
        ∃ (Q : MvPolynomial (Fin D.m) E) (P : Fin d → MvPolynomial (Fin D.m) E),
          (∀ I, Q.coeff I ∈ K' ∧ ‖Q.coeff I‖ ≤ 1) ∧ (∃ I, ‖Q.coeff I‖ = 1) ∧
          (∀ i I, (P i).coeff I ∈ K' ∧ ‖(P i).coeff I‖ ≤ 1) ∧
          ‖MvPolynomial.eval w Q * a - ∑ i, MvPolynomial.eval w (P i) * b i‖ < 1 := by
  classical
  have hF0F : ∀ c ∈ Subfield.closure ((K' : Set E) ∪ Set.range D.x), c ∈ D.completedCompositum :=
    fun c hc => (Subfield.closure ((K' : Set E) ∪ Set.range D.x)).le_topologicalClosure hc
  have hK'F : ∀ c ∈ K', c ∈ D.completedCompositum := fun c hc => hF0F c (Subfield.subset_closure (Or.inl hc))
  have hxF : ∀ g, D.x g ∈ D.completedCompositum := fun g => hF0F _ (Subfield.subset_closure (Or.inr ⟨g, rfl⟩))
  have hRCF : D.completedRingCompositum ⊆ D.completedCompositum := closure_mono (fun c hc =>
    (Subring.closure_le (t := (Subfield.closure ((K' : Set E) ∪ Set.range D.x)).toSubring)).mpr
      Subfield.subset_closure hc)
  have hKxyF : ∀ c ∈ D.adjoinImageCoords, c ∈ D.completedCompositum := by
    intro c hc
    refine (Subfield.closure_le
      (t := (Subfield.closure ((K' : Set E) ∪ Set.range D.x)).topologicalClosure)).mpr ?_ hc
    rintro z (hz | ⟨i, rfl⟩)
    · exact hK'F z hz
    · exact hxF _
  have hLNsF : ∀ c ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z'), c ∈ D.completedCompositum := by
    intro c hc
    refine (Subfield.closure_le
      (t := (Subfield.closure ((K' : Set E) ∪ Set.range D.x)).topologicalClosure)).mpr ?_ hc
    rintro z ((hz | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact hKxyF z hz
    · exact hRCF (hh' i).1
    · exact hRCF (hz' i).1
  have hK'LN : ∀ c ∈ K', c ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') :=
    fun c hc => Subfield.subset_closure (Or.inl (Or.inl (Subfield.subset_closure (Or.inl hc))))
  have hxyLN : ∀ i, D.x (D.y i) ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') :=
    fun i => Subfield.subset_closure (Or.inl (Or.inl (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))))
  have hFcl : D.completedCompositum ⊆ closure (Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') : Set E) := by
    refine closure_minimal ?_ isClosed_closure
    intro c hc
    refine (Subfield.closure_le (t := (Subfield.closure
      ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z')).topologicalClosure)).mpr ?_ hc
    rintro z (hz | ⟨g, rfl⟩)
    · exact Subfield.le_topologicalClosure _ (hK'LN z hz)
    · exact hxL g
  have happ : ∀ a ∈ D.completedCompositum, ∃ a' ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z'),
      ‖a - a'‖ < 1 := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.mp (hFcl ha) 1 one_pos
    exact ⟨b, hb, by rwa [dist_eq_norm] at hd⟩
  choose w' hw'L hw'n using fun i => happ (w i) (hw i).1
  have hw'1 : ∀ i, ‖w' i‖ ≤ 1 := fun i => norm_le_one_of_norm_sub_lt_one (hw i).2 (hw'n i)
  have hind := algebraicIndependent_of_norm_sub_lt_one K' w w' hG hw'1 hw'n
  have hT : ∀ t ∈ Set.range h' ∪ Set.range z', IsAlgebraic (Algebra.adjoin K' (Set.range (D.x ∘ D.y))) t := by
    rintro t (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact isAlgebraic_adjoin_of_isSeparable K' (D.x ∘ D.y) _ (hh' i).2
    · exact isAlgebraic_adjoin_of_isSeparable K' (D.x ∘ D.y) _ (hz' i).2
  have hwT : ∀ i, IsAlgebraic (Algebra.adjoin K' (Set.range (D.x ∘ D.y))) (w' i) :=
    fun i => isAlgebraic_adjoin_of_mem_closure K' (D.x ∘ D.y) _ _ hT _ (hw'L i)
  have hint := isIntegral_adjoin_of_isAlgebraic K' w' (D.x ∘ D.y) hind _ hT hwT
  have hSfin : (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')).Finite :=
    (Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))
  have : Finite ↥(Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')) := hSfin.to_subtype
  have : FiniteDimensional (IntermediateField.adjoin K' (Set.range w'))
      (IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
        (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z'))) :=
    IntermediateField.finiteDimensional_adjoin hint
  have hK'B : ∀ c ∈ K', c ∈ IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
      (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')) := fun c hc =>
    IntermediateField.algebraMap_mem _ (⟨c, (IntermediateField.adjoin K' (Set.range w')).algebraMap_mem ⟨c, hc⟩⟩ :
      IntermediateField.adjoin K' (Set.range w'))
  have hLNsB : ∀ c ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z'),
      c ∈ IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
        (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')) := by
    intro c hc
    refine (Subfield.closure_le (t := (IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
        (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z'))).toSubfield)).mpr ?_ hc
    rintro z ((hz | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine (Subfield.closure_le (t := (IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
        (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z'))).toSubfield)).mpr ?_ hz
      rintro z (hz | ⟨i, rfl⟩)
      · exact hK'B z hz
      · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact IntermediateField.subset_adjoin _ _ (Or.inr (Or.inr ⟨i, rfl⟩))
  have hK0LN : ∀ c ∈ IntermediateField.adjoin K' (Set.range w'),
      c ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') := by
    intro c hc
    refine (Subfield.closure_le (t := Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z'))).mpr
      ?_ hc
    rintro z (⟨k, rfl⟩ | ⟨i, rfl⟩)
    · exact hK'LN _ k.2
    · exact hw'L i
  have hBLN : ∀ c ∈ IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
      (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')),
      c ∈ Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z') := by
    intro c hc
    refine (Subfield.closure_le (t := Subfield.closure ((D.adjoinImageCoords : Set E) ∪ Set.range h' ∪ Set.range z'))).mpr
      ?_ hc
    rintro z (⟨k, rfl⟩ | (⟨i, rfl⟩ | (⟨i, rfl⟩ | ⟨i, rfl⟩)))
    · exact hK0LN _ k.2
    · exact hxyLN i
    · exact Subfield.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  obtain ⟨r, b, hb, hnot⟩ := exists_maximal_length_independent_family K' w' (IntermediateField.adjoin (IntermediateField.adjoin K' (Set.range w'))
      (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')))
  refine ⟨r, b, fun i => ⟨hLNsF _ (hBLN _ (hb.1 i).1), (hb.1 i).2⟩, fun a ha ha1 => ?_⟩
  obtain ⟨a', ha'L, ha'n⟩ := happ a ha
  have ha'1 := norm_le_one_of_norm_sub_lt_one ha1 ha'n
  have hb1 : ∀ i, (Fin.cons a' b : Fin (r + 1) → E) i ∈ (IntermediateField.adjoin
      (IntermediateField.adjoin K' (Set.range w'))
      (Set.range (D.x ∘ D.y) ∪ (Set.range h' ∪ Set.range z')) : Set E) ∧
      ‖(Fin.cons a' b : Fin (r + 1) → E) i‖ ≤ 1 := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · simp only [Fin.cons_zero]; exact ⟨hLNsB _ ha'L, ha'1⟩
    · simp only [Fin.cons_succ]; exact hb.1 j
  have hbad : ¬ ∀ P : Fin (r + 1) → MvPolynomial (Fin D.m) K',
      (∀ i I, ‖(((P i).coeff I : K') : E)‖ ≤ 1) →
      ‖∑ i, aeval w' (P i) * (Fin.cons a' b : Fin (r + 1) → E) i‖ < 1 →
      ∀ i I, ‖(((P i).coeff I : K') : E)‖ < 1 := fun hall => hnot _ ⟨hb1, hall⟩
  push Not at hbad
  obtain ⟨P, hPc, hPs, i, I, hiI⟩ := hbad
  have hsplit : ∑ i, aeval w' (P i) * (Fin.cons a' b : Fin (r + 1) → E) i =
      aeval w' (P 0) * a' + ∑ j, aeval w' (P j.succ) * b j := by
    rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
  have h0 : ∃ I0, 1 ≤ ‖(((P 0).coeff I0 : K') : E)‖ := by
    by_contra hno
    push Not at hno
    have hA : ‖aeval w' (P 0) * a'‖ < 1 := by
      obtain ⟨I1, hI1⟩ := exists_norm_aeval_le_norm_coeff K' w' hw'1 (P 0)
      rw [norm_mul]
      calc ‖aeval w' (P 0)‖ * ‖a'‖ ≤ ‖aeval w' (P 0)‖ * 1 := mul_le_mul_of_nonneg_left ha'1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact lt_of_le_of_lt hI1 (hno I1)
    have hrest : ‖∑ j, aeval w' (P j.succ) * b j‖ < 1 := by
      have e : ∑ j, aeval w' (P j.succ) * b j =
          (∑ i, aeval w' (P i) * (Fin.cons a' b : Fin (r + 1) → E) i) + -(aeval w' (P 0) * a') := by
        rw [hsplit]; ring
      rw [e]; exact norm_add_lt_of_norm_lt hPs (by rwa [norm_neg])
    have hall := hb.2 (fun j => P j.succ) (fun j I => hPc j.succ I) hrest
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact absurd (hno I) (not_lt.mpr hiI)
    · exact absurd (hall j I) (not_lt.mpr hiI)
  obtain ⟨I0, hI0⟩ := h0
  refine ⟨MvPolynomial.map K'.subtype (P 0), fun j => -MvPolynomial.map K'.subtype (P j.succ),
    fun J => ?_, ⟨I0, ?_⟩, fun j J => ?_, ?_⟩
  · rw [MvPolynomial.coeff_map]; exact ⟨((P 0).coeff J).2, hPc 0 J⟩
  · rw [MvPolynomial.coeff_map]; exact le_antisymm (hPc 0 I0) hI0
  · rw [MvPolynomial.coeff_neg, MvPolynomial.coeff_map]
    exact ⟨neg_mem ((P j.succ).coeff J).2, by rw [norm_neg]; exact hPc j.succ J⟩
  · simp only [map_neg, eval_map_subtype_eq_aeval, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    have e : aeval w (P 0) * a + ∑ j, aeval w (P j.succ) * b j =
        (aeval w (P 0) * a - aeval w' (P 0) * a') + ∑ j, (aeval w (P j.succ) - aeval w' (P j.succ)) * b j +
          ∑ i, aeval w' (P i) * (Fin.cons a' b : Fin (r + 1) → E) i := by
      rw [hsplit]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rw [e]
    refine norm_add_lt_of_norm_lt (norm_add_lt_of_norm_lt ?_ ?_) hPs
    · exact norm_mul_sub_mul_lt_one (norm_aeval_le_of_norm_coeff_le K' w hG.1 (P 0) zero_le_one (hPc 0)) ha'1
        (norm_aeval_sub_aeval_lt_one K' w w' hG.1 hw'1 hw'n (P 0) (hPc 0)) ha'n
    · refine norm_sum_lt_of_norm_lt _ _ one_pos fun j _ => ?_
      rw [norm_mul]
      calc ‖aeval w (P j.succ) - aeval w' (P j.succ)‖ * ‖b j‖
          ≤ ‖aeval w (P j.succ) - aeval w' (P j.succ)‖ * 1 :=
            mul_le_mul_of_nonneg_left (hb.1 j).2 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact norm_aeval_sub_aeval_lt_one K' w w' hG.1 hw'1 hw'n _ (hPc j.succ)

end ResidualIndependence

variable (p : ℕ)

theorem residueFieldFiniteOverGauss_of_exists : ExistsRingPBasisGenerators.{u} p → ExistsSeparableDenseModel.{u} p → ResidueFieldFiniteOverGauss.{u} p := by
  intro hR hDM E _ _ _ _ K' hK' L _ _ D w hw hG
  obtain ⟨M, h, hgood⟩ := ResidualIndependence.exists_isRingPBasisGenerators p hR D
  obtain ⟨h', z', hh', hz', hxL⟩ := hDM E K' hK' L D M h hgood 1 one_pos
  exact ResidualIndependence.exists_family_approximating_unit_ball p D w hw hG h' z' (fun i => ⟨(hh' i).1, (hh' i).2.2⟩)
    (fun b => ⟨(hz' b).1, (hz' b).2.2⟩) hxL

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
