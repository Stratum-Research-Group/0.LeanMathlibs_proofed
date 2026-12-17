import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.UniformizationStates.IntegralCoeffReduction
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions

variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M) {e : ℕ} (s : Fin e → M)

abbrev ReducedFractionField (K' : Subfield M) (e : ℕ) : Type u := FractionRing (MvPolynomial (Fin e) (residueField K'))

structure IsGaussGenerators : Prop where
  hs : ∀ G : MvPolynomial (Fin e) M, (∀ I, G.coeff I ∈ K') → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖
  hs1 : ∀ i, ‖s i‖ ≤ 1

variable {K' s}

lemma IsGaussGenerators.isIntegralCoeffs_of_norm_aeval_le_one (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') (h : ‖aeval s a‖ ≤ 1) : IsIntegralCoeffs K' a :=
  fun I => (norm_coeff_le_norm_aeval K' s H.hs a I).trans h

lemma IsGaussGenerators.norm_aeval_le_one (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) : ‖aeval s a‖ ≤ 1 :=
  norm_aeval_le_of_norm_coeff_le K' s H.hs1 a zero_le_one ha

lemma IsGaussGenerators.reducePolynomial_eq_zero_iff (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) :
    reducePolynomial K' a = 0 ↔ ‖aeval s a‖ < 1 := by
  constructor
  · intro h; apply norm_aeval_lt_one_of_norm_coeff_lt_one K' s H.hs1; intro I
    have := congrArg (fun q => q.coeff I) h; simp only [coeff_reducePolynomial, MvPolynomial.coeff_zero_apply] at this
    exact (reduce_eq_zero_iff K' _ (ha I)).1 this
  · intro h; ext I; rw [coeff_reducePolynomial, MvPolynomial.coeff_zero_apply]
    exact (reduce_eq_zero_iff K' _ (ha I)).2 (lt_of_le_of_lt (norm_coeff_le_norm_aeval K' s H.hs a I) h)

lemma IsGaussGenerators.norm_aeval_eq_one_iff (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') :
    ‖aeval s a‖ = 1 ↔ IsIntegralCoeffs K' a ∧ reducePolynomial K' a ≠ 0 := by
  constructor
  · intro h
    have ha := H.isIntegralCoeffs_of_norm_aeval_le_one a h.le
    refine ⟨ha, fun h0 => ?_⟩
    have := (H.reducePolynomial_eq_zero_iff ha).1 h0; linarith
  · rintro ⟨ha, h0⟩
    exact le_antisymm (H.norm_aeval_le_one ha) (not_lt.1 fun hlt => h0 ((H.reducePolynomial_eq_zero_iff ha).2 hlt))

lemma IsGaussGenerators.eq_zero_of_aeval_eq_zero (H : IsGaussGenerators K' s) (a : MvPolynomial (Fin e) K') (h : aeval s a = 0) : a = 0 := by
  ext I
  have := norm_coeff_le_norm_aeval K' s H.hs a I
  rw [h, norm_zero] at this
  have h0 : ((a.coeff I : K') : M) = 0 := norm_le_zero_iff.1 this
  rw [MvPolynomial.coeff_zero_apply]; exact_mod_cast h0

variable (K' e) in
noncomputable abbrev toReducedFractionField : MvPolynomial (Fin e) (residueField K') →+* ReducedFractionField K' e := algebraMap _ _

lemma toReducedFractionField_ne_zero {q : MvPolynomial (Fin e) (residueField K')} (hq : q ≠ 0) : toReducedFractionField K' e q ≠ 0 :=
  fun h => hq (IsFractionRing.injective _ (ReducedFractionField K' e) (h.trans (map_zero (toReducedFractionField K' e)).symm))

variable (K' s) in
def IsIntegralUnitFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', IsIntegralCoeffs K' a ∧ ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

variable (K' s) in
def IsUnitFraction (x : M) : Prop :=
  ∃ a h : MvPolynomial (Fin e) K', ‖aeval s h‖ = 1 ∧ x = aeval s a / aeval s h

lemma aeval_ne_zero_of_norm_eq_one {h : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) : aeval s h ≠ 0 := by
  intro h0; rw [h0, norm_zero] at hh; exact zero_ne_one hh

lemma IsGaussGenerators.toReducedFractionField_div_eq_of_aeval_div_eq (H : IsGaussGenerators K' s) {a h a' h' : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) (ha' : IsIntegralCoeffs K' a')
    (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1)
    (heq : aeval s a / aeval s h = aeval s a' / aeval s h') :
    toReducedFractionField K' e (reducePolynomial K' a) / toReducedFractionField K' e (reducePolynomial K' h) = toReducedFractionField K' e (reducePolynomial K' a') / toReducedFractionField K' e (reducePolynomial K' h') := by
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  rw [div_eq_div_iff (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')] at heq
  have h0 : a * h' - a' * h = 0 := H.eq_zero_of_aeval_eq_zero _ (by rw [map_sub, map_mul, map_mul, heq, sub_self])
  have h1 : reducePolynomial K' a * reducePolynomial K' h' = reducePolynomial K' a' * reducePolynomial K' h := by
    rw [← reducePolynomial_mul K' ha hi'.1, ← reducePolynomial_mul K' ha' hi.1, sub_eq_zero.1 h0]
  rw [div_eq_div_iff (toReducedFractionField_ne_zero hi.2) (toReducedFractionField_ne_zero hi'.2), ← map_mul, ← map_mul, h1]

variable (K' s) in
noncomputable def reduceFraction (x : M) : ReducedFractionField K' e := by
  classical
  exact if hx : IsIntegralUnitFraction K' s x then
    toReducedFractionField K' e (reducePolynomial K' hx.choose) / toReducedFractionField K' e (reducePolynomial K' hx.choose_spec.choose) else 0

lemma IsGaussGenerators.reduceFraction_eq_div (H : IsGaussGenerators K' s) {x : M} {a h : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a)
    (hh : ‖aeval s h‖ = 1) (hx : x = aeval s a / aeval s h) :
    reduceFraction K' s x = toReducedFractionField K' e (reducePolynomial K' a) / toReducedFractionField K' e (reducePolynomial K' h) := by
  have hin : IsIntegralUnitFraction K' s x := ⟨a, h, ha, hh, hx⟩
  rw [reduceFraction, dif_pos hin]
  obtain ⟨h1, h2, h3⟩ := hin.choose_spec.choose_spec
  exact H.toReducedFractionField_div_eq_of_aeval_div_eq h1 ha h2 hh (h3.symm.trans hx)

lemma norm_aeval_mul_eq_one {h h' : MvPolynomial (Fin e) K'} (hh : ‖aeval s h‖ = 1) (hh' : ‖aeval s h'‖ = 1) :
    ‖aeval s (h * h')‖ = 1 := by rw [map_mul, norm_mul, hh, hh', one_mul]

lemma IsGaussGenerators.isIntegralUnitFraction_add (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x + x') ∧ reduceFraction K' s (x + x') = reduceFraction K' s x + reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have hA : IsIntegralCoeffs K' (a * h' + a' * h) := isIntegralCoeffs_add K' (isIntegralCoeffs_mul K' ha hi'.1) (isIntegralCoeffs_mul K' ha' hi.1)
  have heq : aeval s a / aeval s h + aeval s a' / aeval s h' =
      aeval s (a * h' + a' * h) / aeval s (h * h') := by
    rw [div_add_div _ _ (aeval_ne_zero_of_norm_eq_one hh) (aeval_ne_zero_of_norm_eq_one hh')]; simp only [map_add, map_mul]; ring
  refine ⟨⟨_, _, hA, norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div hA (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl, H.reduceFraction_eq_div ha' hh' rfl,
    reducePolynomial_add K' (isIntegralCoeffs_mul K' ha hi'.1) (isIntegralCoeffs_mul K' ha' hi.1), reducePolynomial_mul K' ha hi'.1,
    reducePolynomial_mul K' ha' hi.1, reducePolynomial_mul K' hi.1 hi'.1]
  have h1 := toReducedFractionField_ne_zero (K' := K') hi.2; have h2 := toReducedFractionField_ne_zero (K' := K') hi'.2
  simp only [map_add, map_mul]
  field_simp

lemma IsGaussGenerators.isIntegralUnitFraction_mul (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x * x') ∧ reduceFraction K' s (x * x') = reduceFraction K' s x * reduceFraction K' s x' := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx; obtain ⟨a', h', ha', hh', rfl⟩ := hx'
  have hi := (H.norm_aeval_eq_one_iff h).1 hh; have hi' := (H.norm_aeval_eq_one_iff h').1 hh'
  have heq : aeval s a / aeval s h * (aeval s a' / aeval s h') =
      aeval s (a * a') / aeval s (h * h') := by
    rw [div_mul_div_comm]; simp [map_mul]
  refine ⟨⟨_, _, isIntegralCoeffs_mul K' ha ha', norm_aeval_mul_eq_one hh hh', heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div (isIntegralCoeffs_mul K' ha ha') (norm_aeval_mul_eq_one hh hh') heq, H.reduceFraction_eq_div ha hh rfl,
    H.reduceFraction_eq_div ha' hh' rfl, reducePolynomial_mul K' ha ha', reducePolynomial_mul K' hi.1 hi'.1]
  simp only [map_mul]
  rw [div_mul_div_comm]

lemma IsGaussGenerators.isIntegralUnitFraction_aeval (H : IsGaussGenerators K' s) {a : MvPolynomial (Fin e) K'} (ha : IsIntegralCoeffs K' a) :
    IsIntegralUnitFraction K' s (aeval s a) ∧ reduceFraction K' s (aeval s a) = toReducedFractionField K' e (reducePolynomial K' a) := by
  have h1 : ‖aeval s (1 : MvPolynomial (Fin e) K')‖ = 1 := by simp
  have heq : aeval s a = aeval s a / aeval s (1 : MvPolynomial (Fin e) K') := by simp
  refine ⟨⟨a, 1, ha, h1, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha h1 heq]
  have : reducePolynomial K' (1 : MvPolynomial (Fin e) K') = 1 := by
    rw [← map_one (map (valuationSubring K').subtype), reducePolynomial_map_subtype, map_one]
  rw [this, map_one, div_one]

lemma isIntegralCoeffs_zero : IsIntegralCoeffs K' (0 : MvPolynomial (Fin e) K') := fun I => by simp

lemma isIntegralCoeffs_one : IsIntegralCoeffs K' (1 : MvPolynomial (Fin e) K') := by
  rw [← map_one (map (valuationSubring K').subtype)]; exact isIntegralCoeffs_map_subtype K' _

lemma IsGaussGenerators.isIntegralUnitFraction_zero (H : IsGaussGenerators K' s) : IsIntegralUnitFraction K' s 0 ∧ reduceFraction K' s 0 = 0 := by
  have := H.isIntegralUnitFraction_aeval (isIntegralCoeffs_zero (K' := K') (e := e))
  rw [map_zero] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reducePolynomial K' (0 : MvPolynomial (Fin e) K') = 0 by ext I; simp [coeff_reducePolynomial, reduce_zero], map_zero]

lemma IsGaussGenerators.isIntegralUnitFraction_one (H : IsGaussGenerators K' s) : IsIntegralUnitFraction K' s 1 ∧ reduceFraction K' s 1 = 1 := by
  have := H.isIntegralUnitFraction_aeval (isIntegralCoeffs_one (K' := K') (e := e))
  rw [map_one] at this
  refine ⟨this.1, this.2.trans ?_⟩
  rw [show reducePolynomial K' (1 : MvPolynomial (Fin e) K') = 1 by
    rw [← map_one (map (valuationSubring K').subtype), reducePolynomial_map_subtype, map_one], map_one]

lemma IsGaussGenerators.isIntegralUnitFraction_neg (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) :
    IsIntegralUnitFraction K' s (-x) ∧ reduceFraction K' s (-x) = - reduceFraction K' s x := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have ha' : IsIntegralCoeffs K' (-a) := fun I => by simpa using ha I
  have heq : -(aeval s a / aeval s h) = aeval s (-a) / aeval s h := by simp [neg_div]
  refine ⟨⟨_, _, ha', hh, heq⟩, ?_⟩
  rw [H.reduceFraction_eq_div ha' hh heq, H.reduceFraction_eq_div ha hh rfl]
  have : reducePolynomial K' (-a) = - reducePolynomial K' a := by
    obtain ⟨b, rfl⟩ := exists_map_subtype_eq_of_isIntegralCoeffs K' a ha
    rw [← map_neg, reducePolynomial_map_subtype, reducePolynomial_map_subtype, map_neg]
  rw [this, map_neg, neg_div]

lemma IsGaussGenerators.isIntegralUnitFraction_sub (H : IsGaussGenerators K' s) {x x' : M} (hx : IsIntegralUnitFraction K' s x) (hx' : IsIntegralUnitFraction K' s x') :
    IsIntegralUnitFraction K' s (x - x') ∧ reduceFraction K' s (x - x') = reduceFraction K' s x - reduceFraction K' s x' := by
  have h1 := H.isIntegralUnitFraction_neg hx'
  have h2 := H.isIntegralUnitFraction_add hx h1.1
  rw [← sub_eq_add_neg, h1.2, ← sub_eq_add_neg] at h2; exact h2

lemma IsGaussGenerators.isIntegralUnitFraction_pow (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) (n : ℕ) :
    IsIntegralUnitFraction K' s (x ^ n) ∧ reduceFraction K' s (x ^ n) = reduceFraction K' s x ^ n := by
  induction n with
  | zero => simpa using H.isIntegralUnitFraction_one
  | succ n ih =>
    have := H.isIntegralUnitFraction_mul ih.1 hx
    rw [← pow_succ, ih.2, ← pow_succ] at this; exact this

lemma IsGaussGenerators.norm_le_one_of_isIntegralUnitFraction (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) : ‖x‖ ≤ 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  rw [norm_div, hh, div_one]; exact H.norm_aeval_le_one ha

lemma IsGaussGenerators.reduceFraction_eq_zero_iff (H : IsGaussGenerators K' s) {x : M} (hx : IsIntegralUnitFraction K' s x) : reduceFraction K' s x = 0 ↔ ‖x‖ < 1 := by
  obtain ⟨a, h, ha, hh, rfl⟩ := hx
  have hi := (H.norm_aeval_eq_one_iff h).1 hh
  rw [H.reduceFraction_eq_div ha hh rfl, div_eq_zero_iff, norm_div, hh, div_one, ← H.reducePolynomial_eq_zero_iff ha]
  constructor
  · rintro (h0 | h0)
    · exact IsFractionRing.injective _ (ReducedFractionField K' e) (h0.trans (map_zero (toReducedFractionField K' e)).symm)
    · exact absurd h0 (toReducedFractionField_ne_zero hi.2)
  · intro h0; left; rw [h0, map_zero]

lemma IsGaussGenerators.exists_reduceFraction_eq (H : IsGaussGenerators K' s) (y : ReducedFractionField K' e) : ∃ x, IsIntegralUnitFraction K' s x ∧ reduceFraction K' s x = y := by
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin e) (residueField K')) y
  obtain ⟨a, ha, hra, -⟩ := exists_isIntegralCoeffs_reducePolynomial_eq K' n
  obtain ⟨h, hh, hrh, -⟩ := exists_isIntegralCoeffs_reducePolynomial_eq K' d
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have h1 : ‖aeval s h‖ = 1 := (H.norm_aeval_eq_one_iff h).2 ⟨hh, by rw [hrh]; exact hd0⟩
  exact ⟨_, ⟨a, h, ha, h1, rfl⟩, by rw [H.reduceFraction_eq_div ha h1 rfl, hra, hrh]⟩

end Desingularization.LogResolution.AlgClosedValuedFields.UnitFractions
