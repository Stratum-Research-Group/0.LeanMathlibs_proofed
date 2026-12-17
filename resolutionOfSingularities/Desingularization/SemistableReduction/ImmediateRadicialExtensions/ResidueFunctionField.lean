import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.IntegralCoeffs
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M) {e : ℕ} (s : Fin e → M)

abbrev ResidueFunctionField (K' : Subfield M) (e : ℕ) : Type u := FractionRing (MvPolynomial (Fin e) (residueField K'))

structure IsGaussNormPoint : Prop where
  hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖
  hs1 : ∀ i, ‖s i‖ ≤ 1

variable {K' s}

lemma IsGaussNormPoint.hasIntegralCoeffs_of_norm_aeval_le_one (H : IsGaussNormPoint K' s) (a : MvPolynomial (Fin e) K') (h : ‖aeval s a‖ ≤ 1) : HasIntegralCoeffs K' a :=
  fun I => (norm_coeff_le_norm_aeval K' s H.hs a I).trans h

lemma IsGaussNormPoint.norm_aeval_le_one (H : IsGaussNormPoint K' s) {a : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) : ‖aeval s a‖ ≤ 1 :=
  norm_aeval_le_of_norm_coeff_le K' s H.hs1 a zero_le_one ha

lemma IsGaussNormPoint.reduceCoeffs_eq_zero_iff (H : IsGaussNormPoint K' s) {a : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) :
    reduceCoeffs K' a = 0 ↔ ‖aeval s a‖ < 1 := by
  constructor
  · intro h; apply norm_aeval_lt_one_of_norm_coeff_lt_one K' s H.hs1; intro I
    have := congrArg (fun q => q.coeff I) h; simp only [coeff_reduceCoeffs, MvPolynomial.coeff_zero_apply] at this
    exact (residueOrZero_eq_zero_iff K' _ (ha I)).1 this
  · intro h; ext I; rw [coeff_reduceCoeffs, MvPolynomial.coeff_zero_apply]
    exact (residueOrZero_eq_zero_iff K' _ (ha I)).2 (lt_of_le_of_lt (norm_coeff_le_norm_aeval K' s H.hs a I) h)

lemma IsGaussNormPoint.norm_aeval_eq_one_iff (H : IsGaussNormPoint K' s) (a : MvPolynomial (Fin e) K') :
    ‖aeval s a‖ = 1 ↔ HasIntegralCoeffs K' a ∧ reduceCoeffs K' a ≠ 0 := by
  constructor
  · intro h
    have ha := H.hasIntegralCoeffs_of_norm_aeval_le_one a h.le
    refine ⟨ha, fun h0 => ?_⟩
    have := (H.reduceCoeffs_eq_zero_iff ha).1 h0; linarith
  · rintro ⟨ha, h0⟩
    exact le_antisymm (H.norm_aeval_le_one ha) (not_lt.1 fun hlt => h0 ((H.reduceCoeffs_eq_zero_iff ha).2 hlt))

lemma IsGaussNormPoint.eq_zero_of_aeval_eq_zero (H : IsGaussNormPoint K' s) (a : MvPolynomial (Fin e) K') (h : aeval s a = 0) : a = 0 := by
  ext I
  have := norm_coeff_le_norm_aeval K' s H.hs a I
  rw [h, norm_zero] at this
  have h0 : ((a.coeff I : K') : M) = 0 := norm_le_zero_iff.1 this
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast h0

variable (K' e) in
noncomputable abbrev toResidueFunctionField : MvPolynomial (Fin e) (residueField K') →+* ResidueFunctionField K' e := algebraMap _ _

lemma toResidueFunctionField_ne_zero {q : MvPolynomial (Fin e) (residueField K')} (hq : q ≠ 0) : toResidueFunctionField K' e q ≠ 0 :=
  fun h => hq (IsFractionRing.injective _ (ResidueFunctionField K' e) (h.trans (map_zero (toResidueFunctionField K' e)).symm))

variable (K' s) in
def IsIntegralUnitDenominatorFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', HasIntegralCoeffs K' a ∧ ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

variable (K' s) in
def IsUnitDenominatorFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

lemma aeval_ne_zero_of_norm_eq_one {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) : aeval s h ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh

lemma IsGaussNormPoint.div_toResidueFunctionField_eq_of_div_aeval_eq (H : IsGaussNormPoint K' s) {a h a' h' : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) (ha' : HasIntegralCoeffs K' a')
    (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1)
    (heq : aeval s a / aeval s h = aeval s a' / aeval s h') :
    toResidueFunctionField K' e (reduceCoeffs K' a) / toResidueFunctionField K' e (reduceCoeffs K' h) = toResidueFunctionField K' e (reduceCoeffs K' a') / toResidueFunctionField K' e (reduceCoeffs K' h') := by
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  rw [div_eq_div_iff (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')] at heq
  have h0 : a * h' - a' * h = 0 := H.eq_zero_of_aeval_eq_zero _ (by rw [map_sub, map_mul, map_mul, heq, sub_self])
  have h1 : reduceCoeffs K' a * reduceCoeffs K' h' = reduceCoeffs K' a' * reduceCoeffs K' h := by
    rw [← reduceCoeffs_mul K' ha hi'.1, ← reduceCoeffs_mul K' ha' hi.1, sub_eq_zero.1 h0]
  rw [div_eq_div_iff (toResidueFunctionField_ne_zero hi.2) (toResidueFunctionField_ne_zero hi'.2), ← map_mul, ← map_mul, h1]

variable (K' s) in
noncomputable def reduceFraction (x : M) : ResidueFunctionField K' e := by
  classical
  exact if hx : IsIntegralUnitDenominatorFraction K' s x then
    toResidueFunctionField K' e (reduceCoeffs K' hx.choose) / toResidueFunctionField K' e (reduceCoeffs K' hx.choose_spec.choose) else 0

lemma IsGaussNormPoint.reduceFraction_eq_div (H : IsGaussNormPoint K' s) {x : M} {a h : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a)
    (hh : ‖aeval s h‖ = 1) (hx : x = aeval s a / aeval s h) :
    reduceFraction K' s x = toResidueFunctionField K' e (reduceCoeffs K' a) / toResidueFunctionField K' e (reduceCoeffs K' h) := by
  have hin : IsIntegralUnitDenominatorFraction K' s x := ⟨a, h, ha, hh, hx⟩
  rw [reduceFraction, dif_pos hin]
  obtain ⟨h1, h2, h3⟩ := hin.choose_spec.choose_spec
  exact H.div_toResidueFunctionField_eq_of_div_aeval_eq h1 ha h2 hh (h3.symm.trans hx)

lemma norm_aeval_mul_eq_one {h h' : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1) :
    ‖aeval s (h * h')‖ = 1 := by rw [map_mul, norm_mul, hh, hh', one_mul]

lemma IsGaussNormPoint.reduceFraction_add (H : IsGaussNormPoint K' s) {x x' : M} (hx : IsIntegralUnitDenominatorFraction K' s x) (hx' : IsIntegralUnitDenominatorFraction K' s x') :
    IsIntegralUnitDenominatorFraction K' s (x + x') ∧ reduceFraction K' s (x + x') = reduceFraction K' s x + reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have hA : HasIntegralCoeffs K' (a * h' + a' * h) := hasIntegralCoeffs_add K' (hasIntegralCoeffs_mul K' ha hi'.1) (hasIntegralCoeffs_mul K' ha' hi.1)
  have heq : aeval s a / aeval s h + aeval s a' / aeval s h' =
      aeval s (a * h' + a' * h) / aeval s (h * h') := by
    rw [div_add_div _ _ (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')]; simp only [map_add, map_mul]; ring
  refine ⟨⟨_, _, hA, norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div hA (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl, H.reduceFraction_eq_div ha' hh' rfl,
    reduceCoeffs_add K' (hasIntegralCoeffs_mul K' ha hi'.1) (hasIntegralCoeffs_mul K' ha' hi.1), reduceCoeffs_mul K' ha hi'.1,
    reduceCoeffs_mul K' ha' hi.1, reduceCoeffs_mul K' hi.1 hi'.1]
  have h1 := toResidueFunctionField_ne_zero (K' := K') hi.2; have h2 := toResidueFunctionField_ne_zero (K' := K') hi'.2
  simp only [map_add, map_mul]
  field_simp

lemma IsGaussNormPoint.reduceFraction_mul (H : IsGaussNormPoint K' s) {x x' : M} (hx : IsIntegralUnitDenominatorFraction K' s x) (hx' : IsIntegralUnitDenominatorFraction K' s x') :
    IsIntegralUnitDenominatorFraction K' s (x * x') ∧ reduceFraction K' s (x * x') = reduceFraction K' s x * reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have heq : aeval s a / aeval s h * (aeval s a' / aeval s h') =
      aeval s (a * a') / aeval s (h * h') := by
    rw [div_mul_div_comm]; simp [map_mul]
  refine ⟨⟨_, _, hasIntegralCoeffs_mul K' ha ha', norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div (hasIntegralCoeffs_mul K' ha ha') (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl,
    H.reduceFraction_eq_div ha' hh' rfl, reduceCoeffs_mul K' ha ha', reduceCoeffs_mul K' hi.1 hi'.1]
  simp only [map_mul]
  rw [div_mul_div_comm]

lemma IsGaussNormPoint.reduceFraction_aeval (H : IsGaussNormPoint K' s) {a : MvPolynomial (Fin e) K'} (ha : HasIntegralCoeffs K' a) :
    IsIntegralUnitDenominatorFraction K' s (aeval s a) ∧ reduceFraction K' s (aeval s a) = toResidueFunctionField K' e (reduceCoeffs K' a) := by
  have h1 : ‖aeval s (1 : MvPolynomial (Fin e) K')‖ = 1 := by simp
  have heq : aeval s a = aeval s a / aeval s (1 : MvPolynomial (Fin e) K') := by simp
  refine ⟨⟨a, 1, ha, h1, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha h1 heq]
  have : reduceCoeffs K' (1 : MvPolynomial (Fin e) K') = 1 := by
    rw [← map_one (map (valuationSubring K').subtype), reduceCoeffs_map_subtype, map_one]
  rw [this, map_one, div_one]

lemma hasIntegralCoeffs_zero : HasIntegralCoeffs K' (0 : MvPolynomial (Fin e) K') := fun I => by simp

lemma hasIntegralCoeffs_one : HasIntegralCoeffs K' (1 : MvPolynomial (Fin e) K') := by
  rw [← map_one (map (valuationSubring K').subtype)]; exact hasIntegralCoeffs_map_subtype K' _

lemma IsGaussNormPoint.reduceFraction_zero (H : IsGaussNormPoint K' s) : IsIntegralUnitDenominatorFraction K' s 0 ∧ reduceFraction K' s 0 = 0 := by
  have := H.reduceFraction_aeval (hasIntegralCoeffs_zero (K' := K') (e := e))
  rw [map_zero] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reduceCoeffs K' (0 : MvPolynomial (Fin e) K') = 0 by ext I; simp [coeff_reduceCoeffs, residueOrZero_zero], map_zero]

lemma IsGaussNormPoint.reduceFraction_one (H : IsGaussNormPoint K' s) : IsIntegralUnitDenominatorFraction K' s 1 ∧ reduceFraction K' s 1 = 1 := by
  have := H.reduceFraction_aeval (hasIntegralCoeffs_one (K' := K') (e := e))
  rw [map_one] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reduceCoeffs K' (1 : MvPolynomial (Fin e) K') = 1 by
    rw [← map_one (map (valuationSubring K').subtype), reduceCoeffs_map_subtype, map_one], map_one]

lemma IsGaussNormPoint.reduceFraction_neg (H : IsGaussNormPoint K' s) {x : M} (hx : IsIntegralUnitDenominatorFraction K' s x) :
    IsIntegralUnitDenominatorFraction K' s (-x) ∧ reduceFraction K' s (-x) = - reduceFraction K' s x := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have ha' : HasIntegralCoeffs K' (-a) := fun I => by simpa using ha I
  have heq : -(aeval s a / aeval s h) = aeval s (-a) / aeval s h := by simp [neg_div]
  refine ⟨⟨_, _, ha', hh, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha' hh heq, H.reduceFraction_eq_div ha hh rfl]
  have : reduceCoeffs K' (-a) = - reduceCoeffs K' a := by
    obtain ⟨b, rfl⟩ := exists_map_valuationSubring_subtype_eq K' a ha
    rw [← map_neg, reduceCoeffs_map_subtype, reduceCoeffs_map_subtype, map_neg]
  rw [this, map_neg, neg_div]

lemma IsGaussNormPoint.reduceFraction_sub (H : IsGaussNormPoint K' s) {x x' : M} (hx : IsIntegralUnitDenominatorFraction K' s x) (hx' : IsIntegralUnitDenominatorFraction K' s x') :
    IsIntegralUnitDenominatorFraction K' s (x - x') ∧ reduceFraction K' s (x - x') = reduceFraction K' s x - reduceFraction K' s x' := by
  have h1 := H.reduceFraction_neg hx'
  have h2 := H.reduceFraction_add hx h1.1
  rw [← sub_eq_add_neg, h1.2, ← sub_eq_add_neg] at h2; exact h2

lemma IsGaussNormPoint.reduceFraction_pow (H : IsGaussNormPoint K' s) {x : M} (hx : IsIntegralUnitDenominatorFraction K' s x) (n : ℕ) :
    IsIntegralUnitDenominatorFraction K' s (x ^ n) ∧ reduceFraction K' s (x ^ n) = reduceFraction K' s x ^ n := by
  induction n with
  | zero => simpa using H.reduceFraction_one
  | succ n ih =>
    have := H.reduceFraction_mul ih.1 hx
    rw [← pow_succ, ih.2, ← pow_succ] at this; exact this

lemma IsGaussNormPoint.norm_le_one_of_isIntegralUnitDenominatorFraction (H : IsGaussNormPoint K' s) {x : M} (hx : IsIntegralUnitDenominatorFraction K' s x) : ‖x‖ ≤ 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  rw [norm_div, hh, div_one]; exact H.norm_aeval_le_one ha

lemma IsGaussNormPoint.reduceFraction_eq_zero_iff (H : IsGaussNormPoint K' s) {x : M} (hx : IsIntegralUnitDenominatorFraction K' s x) : reduceFraction K' s x = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have hi := (H.norm_aeval_eq_one_iff h).1 hh
  rw [H.reduceFraction_eq_div ha hh rfl, div_eq_zero_iff, norm_div, hh, div_one, ← H.reduceCoeffs_eq_zero_iff ha]
  constructor
  · rintro (h0 | h0)
    · exact IsFractionRing.injective _ (ResidueFunctionField K' e) (h0.trans (map_zero (toResidueFunctionField K' e)).symm)
    · exact absurd h0 (toResidueFunctionField_ne_zero hi.2)
  · intro h0; left; rw [h0, map_zero]

lemma IsGaussNormPoint.exists_reduceFraction_eq (H : IsGaussNormPoint K' s) (y : ResidueFunctionField K' e) : ∃ x, IsIntegralUnitDenominatorFraction K' s x ∧ reduceFraction K' s x = y := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) (residueField K')) y
  obtain ⟨a, ha, hra, -⟩ := exists_hasIntegralCoeffs_reduceCoeffs_eq K' n
  obtain ⟨h, hh, hrh, -⟩ := exists_hasIntegralCoeffs_reduceCoeffs_eq K' d
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h1 : ‖aeval s h‖ = 1 := (H.norm_aeval_eq_one_iff h).2 ⟨hh, by rw [hrh]; exact hd0⟩
  exact ⟨_, ⟨a, h, ha, h1, rfl⟩, by rw [H.reduceFraction_eq_div ha h1 rfl, hra, hrh]⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
