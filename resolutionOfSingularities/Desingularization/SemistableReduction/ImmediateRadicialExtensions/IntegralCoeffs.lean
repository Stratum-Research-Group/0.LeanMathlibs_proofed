import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DenseOrthonormalFamilies
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DistanceToSubfield
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

noncomputable abbrev valuationSubring : ValuationSubring K' := (NormedField.valuation (K := K')).valuationSubring

noncomputable abbrev residueField : Type u := IsLocalRing.ResidueField (valuationSubring K')

lemma mem_valuationSubring_iff (x : K') : x ∈ valuationSubring K' ↔ ‖(x : M)‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; rfl

lemma isUnit_valuationSubring_iff (x : valuationSubring K') : IsUnit x ↔ ‖((x : K') : M)‖ = 1 := by
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : valuationSubring K') : K') * ((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' _).1 (w⁻¹ : (valuationSubring K')ˣ).1.2
    have h3 : ‖(((w : valuationSubring K') : K') : M)‖ * ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ = 1 := by
      rw [← norm_mul, ← Subfield.coe_mul, h1]; simp
    by_contra hne
    have hlt : ‖(((w : valuationSubring K') : K') : M)‖ < 1 := lt_of_le_of_ne hx hne
    have : ‖(((w : valuationSubring K') : K') : M)‖ * ‖((((w⁻¹ : (valuationSubring K')ˣ) : valuationSubring K') : K') : M)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
    linarith
  · intro h1
    have hx0 : (x : K') ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hinv : ((x : K')⁻¹) ∈ valuationSubring K' := by
      rw [mem_valuationSubring_iff]; rw [Subfield.coe_inv, norm_inv, h1]; simp
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : valuationSubring K')) ?_
    apply Subtype.ext; change (x : K') * (x : K')⁻¹ = 1; exact mul_inv_cancel₀ hx0

lemma residue_eq_zero_iff_norm_lt_one (x : valuationSubring K') : IsLocalRing.residue _ x = 0 ↔ ‖((x : K') : M)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_valuationSubring_iff]
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  constructor
  · intro h; exact lt_of_le_of_ne hx h
  · intro h; exact ne_of_lt h

noncomputable def residueOrZero (x : K') : residueField K' :=
  if h : ‖(x : M)‖ ≤ 1 then IsLocalRing.residue _ ⟨x, (mem_valuationSubring_iff K' x).2 h⟩ else 0

lemma residueOrZero_coe (x : valuationSubring K') : residueOrZero K' (x : K') = IsLocalRing.residue _ x := by
  have h : ‖((x : K') : M)‖ ≤ 1 := (mem_valuationSubring_iff K' x).1 x.2
  simp only [residueOrZero, h, dif_pos]

lemma residueOrZero_zero : residueOrZero K' 0 = 0 := by
  have := residueOrZero_coe K' 0; simpa using this

lemma residueOrZero_eq_zero_iff (x : K') (hx : ‖(x : M)‖ ≤ 1) : residueOrZero K' x = 0 ↔ ‖(x : M)‖ < 1 := by
  have := residueOrZero_coe K' ⟨x, (mem_valuationSubring_iff K' x).2 hx⟩
  simp only at this; rw [this, residue_eq_zero_iff_norm_lt_one]

lemma exists_residueOrZero_eq (z : residueField K') : ∃ x : K', ‖(x : M)‖ ≤ 1 ∧ residueOrZero K' x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, (mem_valuationSubring_iff K' x).1 x.2, residueOrZero_coe K' x⟩

section
variable {e : ℕ}

def HasIntegralCoeffs (a : MvPolynomial (Fin e) K') : Prop := ∀ I, ‖((a.coeff I : K') : M)‖ ≤ 1

noncomputable def reduceCoeffs (a : MvPolynomial (Fin e) K') : MvPolynomial (Fin e) (residueField K') :=
  ∑ I ∈ a.support, monomial I (residueOrZero K' (a.coeff I))

lemma coeff_reduceCoeffs (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) :
    (reduceCoeffs K' a).coeff I = residueOrZero K' (a.coeff I) := by
  classical
  rw [reduceCoeffs, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, residueOrZero_zero]

lemma totalDegree_le_of_coeff_eq_zero {R S : Type*} [CommSemiring R] [CommSemiring S]
    (a : MvPolynomial (Fin e) R) (b : MvPolynomial (Fin e) S)
    (h : ∀ I, a.coeff I = 0 → b.coeff I = 0) : b.totalDegree ≤ a.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro I hI
  rw [mem_support_iff] at hI ⊢
  exact fun h0 => hI (h I h0)

lemma totalDegree_reduceCoeffs_le (a : MvPolynomial (Fin e) K') : (reduceCoeffs K' a).totalDegree ≤ a.totalDegree :=
  totalDegree_le_of_coeff_eq_zero a _ (fun I h => by rw [coeff_reduceCoeffs, h, residueOrZero_zero])

lemma exists_map_valuationSubring_subtype_eq (a : MvPolynomial (Fin e) K') (ha : HasIntegralCoeffs K' a) :
    ∃ b : MvPolynomial (Fin e) (valuationSubring K'), map (valuationSubring K').subtype b = a := by
  classical
  refine ⟨∑ I ∈ a.support, monomial I ⟨a.coeff I, (mem_valuationSubring_iff K' _).2 (ha I)⟩, ?_⟩
  ext I
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]; simp

lemma reduceCoeffs_map_subtype (b : MvPolynomial (Fin e) (valuationSubring K')) :
    reduceCoeffs K' (map (valuationSubring K').subtype b) = map (IsLocalRing.residue _) b := by
  ext I; rw [coeff_reduceCoeffs, coeff_map, coeff_map]; exact residueOrZero_coe K' _

lemma hasIntegralCoeffs_map_subtype (b : MvPolynomial (Fin e) (valuationSubring K')) : HasIntegralCoeffs K' (map (valuationSubring K').subtype b) := by
  intro I; rw [coeff_map]; exact (mem_valuationSubring_iff K' _).1 (b.coeff I).2

lemma hasIntegralCoeffs_mul {a b : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (hb : HasIntegralCoeffs K' b) :
    HasIntegralCoeffs K' (a * b) := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha; obtain ⟨b', rfl⟩ := exists_map_valuationSubring_subtype_eq K' b hb
  rw [← map_mul]; exact hasIntegralCoeffs_map_subtype K' _

lemma hasIntegralCoeffs_add {a b : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (hb : HasIntegralCoeffs K' b) :
    HasIntegralCoeffs K' (a + b) := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha; obtain ⟨b', rfl⟩ := exists_map_valuationSubring_subtype_eq K' b hb
  rw [← map_add]; exact hasIntegralCoeffs_map_subtype K' _

lemma hasIntegralCoeffs_pow {a : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (n : ℕ) : HasIntegralCoeffs K' (a ^ n) := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha
  rw [← map_pow]; exact hasIntegralCoeffs_map_subtype K' _

lemma reduceCoeffs_mul {a b : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (hb : HasIntegralCoeffs K' b) :
    reduceCoeffs K' (a * b) = reduceCoeffs K' a * reduceCoeffs K' b := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha; obtain ⟨b', rfl⟩ := exists_map_valuationSubring_subtype_eq K' b hb
  rw [← map_mul, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, map_mul]

lemma reduceCoeffs_add {a b : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (hb : HasIntegralCoeffs K' b) :
    reduceCoeffs K' (a + b) = reduceCoeffs K' a + reduceCoeffs K' b := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha; obtain ⟨b', rfl⟩ := exists_map_valuationSubring_subtype_eq K' b hb
  rw [← map_add, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, map_add]

lemma reduceCoeffs_pow {a : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (n : ℕ) :
    reduceCoeffs K' (a ^ n) = reduceCoeffs K' a ^ n := by
  obtain ⟨a', rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha
  rw [← map_pow, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, map_pow]

lemma exists_hasIntegralCoeffs_reduceCoeffs_eq (q : MvPolynomial (Fin e) (residueField K')) :
    ∃ a : MvPolynomial (Fin e) K', HasIntegralCoeffs K' a ∧ reduceCoeffs K' a = q ∧ a.totalDegree ≤ q.totalDegree := by
  classical
  choose L hL1 hL2 using exists_residueOrZero_eq K'
  set a : MvPolynomial (Fin e) K' := ∑ I ∈ q.support, monomial I (L (q.coeff I)) with ha
  have hc : ∀ I, a.coeff I = if I ∈ q.support then L (q.coeff I) else 0 := by
    intro I; rw [ha, coeff_sum]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  refine ⟨a, fun I => ?_, ?_, ?_⟩
  · rw [hc]; split_ifs
    · exact hL1 _
    · simp
  · ext I; rw [coeff_reduceCoeffs, hc]; split_ifs with h
    · exact hL2 _
    · rw [residueOrZero_zero, notMem_support_iff.1 h]
  · apply totalDegree_le_of_coeff_eq_zero
    intro I h; rw [hc]; split_ifs with h'
    · exact absurd h (mem_support_iff.1 h')
    · rfl

end

section
variable {e : ℕ} (s : Fin e → M)

lemma norm_coeff_le_norm_aeval
    (hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) : ‖((a.coeff I : K') : M)‖ ≤ ‖aeval s a‖ := by
  have h := hs (map K'.subtype a) (fun I => by rw [coeff_map]; exact (a.coeff I).2) I
  rw [coeff_map, eval_map] at h
  exact h

lemma norm_aeval_le_of_norm_coeff_le (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K') {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ ≤ C) : ‖aeval s a‖ ≤ C := by
  rw [aeval_def, eval₂_eq]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
  intro I _
  rw [norm_mul]
  have hp : ‖∏ i ∈ I.support, s i ^ I i‖ ≤ 1 := by
    rw [norm_prod]; apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro i _; rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hs1 i)
  calc ‖algebraMap K' M (a.coeff I)‖ * ‖∏ i ∈ I.support, s i ^ I i‖ ≤ C * 1 :=
        mul_le_mul (h I) hp (norm_nonneg _) hC
    _ = C := mul_one C

lemma norm_aeval_lt_one_of_norm_coeff_lt_one (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K')
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ < 1) : ‖aeval s a‖ < 1 := by
  classical
  by_cases ha : a.support.Nonempty
  · set C := a.support.sup' ha (fun I => ‖((a.coeff I : K') : M)‖) with hCd
    have hC1 : C < 1 := (Finset.sup'_lt_iff ha).2 (fun I _ => h I)
    have hC0 : 0 ≤ C :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) ha.choose_spec)
    refine lt_of_le_of_lt (norm_aeval_le_of_norm_coeff_le K' s hs1 a hC0 (fun I => ?_)) hC1
    by_cases hI : I ∈ a.support
    · exact Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) hI
    · rw [notMem_support_iff.1 hI]; simpa using hC0
  · rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at ha
    rw [ha, map_zero, norm_zero]; exact one_pos

end

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
