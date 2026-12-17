import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WindowBases
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfDistAttainment
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

noncomputable abbrev valuationRing : ValuationSubring K' := (NormedField.valuation (K := K')).valuationSubring

noncomputable abbrev localField : Type u := IsLocalRing.ResidueField (valuationRing K')

lemma mem_integers (x : K') : x ∈ valuationRing K' ↔ ‖(x : M)‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply]
  change (‖x‖₊ : ℝ≥0) ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe]; rfl

lemma isUnit_integers_iff (x : valuationRing K') : IsUnit x ↔ ‖((x : K') : M)‖ = 1 := by
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_integers K' x).1 x.2
  constructor
  · rintro ⟨w, rfl⟩
    have h1 : ((w : valuationRing K') : K') * ((w⁻¹ : (valuationRing K')ˣ) : valuationRing K') = 1 := by
      rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel]; rfl
    have h2 : ‖((((w⁻¹ : (valuationRing K')ˣ) : valuationRing K') : K') : M)‖ ≤ 1 := (mem_integers K' _).1 (w⁻¹ : (valuationRing K')ˣ).1.2
    have h3 : ‖(((w : valuationRing K') : K') : M)‖ * ‖((((w⁻¹ : (valuationRing K')ˣ) : valuationRing K') : K') : M)‖ = 1 := by
      rw [← norm_mul, ← Subfield.coe_mul, h1]; simp
    by_contra hne
    have hlt : ‖(((w : valuationRing K') : K') : M)‖ < 1 := lt_of_le_of_ne hx hne
    have : ‖(((w : valuationRing K') : K') : M)‖ * ‖((((w⁻¹ : (valuationRing K')ˣ) : valuationRing K') : K') : M)‖ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) h2) hlt
    linarith
  · intro h1
    have hx0 : (x : K') ≠ 0 := by
      intro h0; rw [h0] at h1; simp at h1
    have hinv : ((x : K')⁻¹) ∈ valuationRing K' := by
      rw [mem_integers]; rw [Subfield.coe_inv, norm_inv, h1]; simp
    refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : valuationRing K')) ?_
    apply Subtype.ext; change (x : K') * (x : K')⁻¹ = 1; exact mul_inv_cancel₀ hx0

lemma residue_eq_zero_iff (x : valuationRing K') : IsLocalRing.residue _ x = 0 ↔ ‖((x : K') : M)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_integers_iff]
  have hx : ‖((x : K') : M)‖ ≤ 1 := (mem_integers K' x).1 x.2
  constructor
  · intro h; exact lt_of_le_of_ne hx h
  · intro h; exact ne_of_lt h

noncomputable def initialRadius (x : K') : localField K' :=
  if h : ‖(x : M)‖ ≤ 1 then IsLocalRing.residue _ ⟨x, (mem_integers K' x).2 h⟩ else 0

lemma residueMap_coe (x : valuationRing K') : initialRadius K' (x : K') = IsLocalRing.residue _ x := by
  have h : ‖((x : K') : M)‖ ≤ 1 := (mem_integers K' x).1 x.2
  simp only [initialRadius, h, dif_pos]

lemma residueMap_zero : initialRadius K' 0 = 0 := by
  have := residueMap_coe K' 0; simpa using this

lemma reduction_eq_zero_iff (x : K') (hx : ‖(x : M)‖ ≤ 1) : initialRadius K' x = 0 ↔ ‖(x : M)‖ < 1 := by
  have := residueMap_coe K' ⟨x, (mem_integers K' x).2 hx⟩
  simp only at this; rw [this, residue_eq_zero_iff]

lemma residueMap_surjective (z : localField K') : ∃ x : K', ‖(x : M)‖ ≤ 1 ∧ initialRadius K' x = z := by
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨x, (mem_integers K' x).1 x.2, residueMap_coe K' x⟩

section
variable {e : ℕ}

def IntegralPart (a : MvPolynomial (Fin e) K') : Prop := ∀ I, ‖((a.coeff I : K') : M)‖ ≤ 1

noncomputable def reduction (a : MvPolynomial (Fin e) K') : MvPolynomial (Fin e) (localField K') :=
  ∑ I ∈ a.support, MvPolynomial.monomial I (initialRadius K' (a.coeff I))

lemma coeff_residueMap (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) :
    (reduction K' a).coeff I = initialRadius K' (a.coeff I) := by
  classical
  rw [reduction, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, residueMap_zero]

lemma totalDegree_le_of_coeff {R S : Type*} [CommSemiring R] [CommSemiring S]
    (a : MvPolynomial (Fin e) R) (b : MvPolynomial (Fin e) S)
    (h : ∀ I, a.coeff I = 0 → b.coeff I = 0) : b.totalDegree ≤ a.totalDegree := by
  unfold totalDegree
  apply Finset.sup_mono
  intro I hI
  rw [mem_support_iff] at hI ⊢
  exact fun h0 => hI (h I h0)

lemma totalDegree_reduction_le (a : MvPolynomial (Fin e) K') : (reduction K' a).totalDegree ≤ a.totalDegree :=
  totalDegree_le_of_coeff a _ (fun I h => by rw [coeff_residueMap, h, residueMap_zero])

lemma exists_lift_of_integral (a : MvPolynomial (Fin e) K') (ha : IntegralPart K' a) :
    ∃ b : MvPolynomial (Fin e) (valuationRing K'), map (valuationRing K').subtype b = a := by
  classical
  refine ⟨∑ I ∈ a.support, MvPolynomial.monomial I ⟨a.coeff I, (mem_integers K' _).2 (ha I)⟩, ?_⟩
  ext I
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h]; simp

lemma reduction_map (b : MvPolynomial (Fin e) (valuationRing K')) :
    reduction K' (map (valuationRing K').subtype b) = map (IsLocalRing.residue _) b := by
  ext I; rw [coeff_residueMap, coeff_map, coeff_map]; exact residueMap_coe K' _

lemma hasIntegralCoeffs_map (b : MvPolynomial (Fin e) (valuationRing K')) : IntegralPart K' (map (valuationRing K').subtype b) := by
  intro I; rw [coeff_map]; exact (mem_integers K' _).1 (b.coeff I).2

lemma hasIntegralCoeffs_mul {a b : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (hb : IntegralPart K' b) :
    IntegralPart K' (a * b) := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha; obtain ⟨b', rfl⟩ := exists_lift_of_integral K' b hb
  rw [← map_mul]; exact hasIntegralCoeffs_map K' _

lemma hasIntegralCoeffs_add {a b : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (hb : IntegralPart K' b) :
    IntegralPart K' (a + b) := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha; obtain ⟨b', rfl⟩ := exists_lift_of_integral K' b hb
  rw [← map_add]; exact hasIntegralCoeffs_map K' _

lemma hasIntegralCoeffs_pow {a : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (n : ℕ) : IntegralPart K' (a ^ n) := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha
  rw [← map_pow]; exact hasIntegralCoeffs_map K' _

lemma reduction_map_mul {a b : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (hb : IntegralPart K' b) :
    reduction K' (a * b) = reduction K' a * reduction K' b := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha; obtain ⟨b', rfl⟩ := exists_lift_of_integral K' b hb
  rw [← map_mul, reduction_map, reduction_map, reduction_map, map_mul]

lemma reduction_map_add {a b : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (hb : IntegralPart K' b) :
    reduction K' (a + b) = reduction K' a + reduction K' b := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha; obtain ⟨b', rfl⟩ := exists_lift_of_integral K' b hb
  rw [← map_add, reduction_map, reduction_map, reduction_map, map_add]

lemma reduction_pow {a : MvPolynomial (Fin e) K'} (ha : IntegralPart K' a) (n : ℕ) :
    reduction K' (a ^ n) = reduction K' a ^ n := by
  obtain ⟨a', rfl⟩ := exists_lift_of_integral K' a ha
  rw [← map_pow, reduction_map, reduction_map, map_pow]

lemma exists_lift (q : MvPolynomial (Fin e) (localField K')) :
    ∃ a : MvPolynomial (Fin e) K', IntegralPart K' a ∧ reduction K' a = q ∧ a.totalDegree ≤ q.totalDegree := by
  classical
  choose L hL1 hL2 using residueMap_surjective K'
  set a : MvPolynomial (Fin e) K' := ∑ I ∈ q.support, MvPolynomial.monomial I (L (q.coeff I)) with ha
  have hc : ∀ I, a.coeff I = if I ∈ q.support then L (q.coeff I) else 0 := by
    intro I; rw [ha, coeff_sum]; simp only [coeff_monomial]; rw [Finset.sum_ite_eq']
  refine ⟨a, fun I => ?_, ?_, ?_⟩
  · rw [hc]; split_ifs
    · exact hL1 _
    · simp
  · ext I; rw [coeff_residueMap, hc]; split_ifs with h
    · exact hL2 _
    · rw [residueMap_zero, notMem_support_iff.1 h]
  · apply totalDegree_le_of_coeff
    intro I h; rw [hc]; split_ifs with h'
    · exact absurd h (mem_support_iff.1 h')
    · rfl

end

section
variable {e : ℕ} (s : Fin e → M)

lemma coeff_le_eval
    (hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (a : MvPolynomial (Fin e) K') (I : Fin e →₀ ℕ) : ‖((a.coeff I : K') : M)‖ ≤ ‖aeval s a‖ := by
  have h := hs (map K'.subtype a) (fun I => by rw [coeff_map]; exact (a.coeff I).2) I
  rw [coeff_map, eval_map] at h
  exact h

lemma eval_le (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K') {C : ℝ} (hC : 0 ≤ C)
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

lemma eval_lt_one (hs1 : ∀ i, ‖s i‖ ≤ 1) (a : MvPolynomial (Fin e) K')
    (h : ∀ I, ‖((a.coeff I : K') : M)‖ < 1) : ‖aeval s a‖ < 1 := by
  classical
  by_cases ha : a.support.Nonempty
  · set C := a.support.sup' ha (fun I => ‖((a.coeff I : K') : M)‖) with hCd
    have hC1 : C < 1 := (Finset.sup'_lt_iff ha).2 (fun I _ => h I)
    have hC0 : 0 ≤ C :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) ha.choose_spec)
    refine lt_of_le_of_lt (eval_le K' s hs1 a hC0 (fun I => ?_)) hC1
    by_cases hI : I ∈ a.support
    · exact Finset.le_sup' (fun I => ‖((a.coeff I : K') : M)‖) hI
    · rw [notMem_support_iff.1 hI]; simpa using hC0
  · rw [Finset.not_nonempty_iff_eq_empty, support_eq_empty] at ha
    rw [ha, map_zero, norm_zero]; exact one_pos

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NearFibers
