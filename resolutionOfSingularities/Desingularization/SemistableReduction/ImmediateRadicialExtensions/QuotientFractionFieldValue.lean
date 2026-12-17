import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MultiplicativeSeminorms

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeSeminorm x)

noncomputable def fractionFieldValue (q : FractionRing (R ⧸ kerIdeal x hx)) : ℝ :=
  quotientFun x hx (Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)) /
    quotientFun x hx (Classical.choose (Classical.choose_spec
      (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)))

theorem fractionFieldValue_div (a b : R ⧸ kerIdeal x hx) (hb : b ≠ 0) :
    fractionFieldValue hx (algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
      algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b) =
      quotientFun x hx a / quotientFun x hx b := by
  unfold fractionFieldValue
  set q := algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
    algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b
  obtain ⟨hb', hq⟩ := Classical.choose_spec (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q))
  set a' := Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)
  set b' := Classical.choose (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q))
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hB' : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b' ≠ 0 :=
    fun h => hb'0 (inj (h.trans (map_zero _).symm))
  have e : a' * b = a * b' := by
    apply inj
    rw [map_mul, map_mul]
    have := hq
    rw [div_eq_div_iff hB' hB] at this
    exact this
  have h1 := congrArg (quotientFun x hx) e
  rw [quotientFun_mul, quotientFun_mul] at h1
  rw [div_eq_div_iff (quotientFun_pos hx hb'0).ne' (quotientFun_pos hx hb).ne']
  exact h1

theorem exists_eq_algebraMap_div_algebraMap (q : FractionRing (R ⧸ kerIdeal x hx)) :
    ∃ a b : R ⧸ kerIdeal x hx, b ≠ 0 ∧
      q = algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
        algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

theorem fractionFieldValue_mul (q r : FractionRing (R ⧸ kerIdeal x hx)) : fractionFieldValue hx (q * r) = fractionFieldValue hx q * fractionFieldValue hx r := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx r
  rw [div_mul_div_comm, ← map_mul, ← map_mul, fractionFieldValue_div hx _ _ (mul_ne_zero hb hd), fractionFieldValue_div hx _ _ hb,
    fractionFieldValue_div hx _ _ hd, quotientFun_mul, quotientFun_mul, div_mul_div_comm]

theorem fractionFieldValue_add_le (q r : FractionRing (R ⧸ kerIdeal x hx)) :
    fractionFieldValue hx (q + r) ≤ max (fractionFieldValue hx q) (fractionFieldValue hx r) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx r
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hD : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) d ≠ 0 :=
    fun h => hd (inj (h.trans (map_zero _).symm))
  rw [div_add_div _ _ hB hD, ← map_mul, ← map_mul, ← map_mul, ← map_add,
    fractionFieldValue_div hx _ _ (mul_ne_zero hb hd), fractionFieldValue_div hx _ _ hb, fractionFieldValue_div hx _ _ hd]
  have pb := quotientFun_pos hx hb
  have pd := quotientFun_pos hx hd
  rw [quotientFun_mul, div_le_iff₀ (mul_pos pb pd)]
  refine (quotientFun_add_le hx _ _).trans ?_
  rw [quotientFun_mul, quotientFun_mul, max_mul_of_nonneg _ _ (mul_pos pb pd).le]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
  · field_simp

theorem fractionFieldValue_nonneg (q : FractionRing (R ⧸ kerIdeal x hx)) : 0 ≤ fractionFieldValue hx q := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx q
  rw [fractionFieldValue_div hx _ _ hb]
  exact div_nonneg (quotientFun_nonneg hx a) (quotientFun_nonneg hx b)

theorem fractionFieldValue_eq_zero_iff (q : FractionRing (R ⧸ kerIdeal x hx)) : fractionFieldValue hx q = 0 ↔ q = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx q
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  rw [fractionFieldValue_div hx _ _ hb, div_eq_zero_iff, div_eq_zero_iff, quotientFun_eq_zero_iff, quotientFun_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [h, map_zero]; exact Or.inl rfl
    · exact absurd h hb
  · rintro (h | h)
    · exact Or.inl (inj (h.trans (map_zero _).symm))
    · exact absurd h hB

noncomputable def fractionFieldAbsoluteValue : AbsoluteValue (FractionRing (R ⧸ kerIdeal x hx)) ℝ where
  toFun := fractionFieldValue hx
  map_mul' := fractionFieldValue_mul hx
  nonneg' := fractionFieldValue_nonneg hx
  eq_zero' := fractionFieldValue_eq_zero_iff hx
  add_le' q r := (fractionFieldValue_add_le hx q r).trans (max_le_add_of_nonneg (fractionFieldValue_nonneg hx q) (fractionFieldValue_nonneg hx r))

noncomputable instance instNormedFieldFractionRing : NormedField (FractionRing (R ⧸ kerIdeal x hx)) :=
  (fractionFieldAbsoluteValue hx).toNormedField

theorem norm_eq_fractionFieldValue (q : FractionRing (R ⧸ kerIdeal x hx)) : ‖q‖ = fractionFieldValue hx q := rfl

instance instIsUltrametricDistFractionRing : IsUltrametricDist (FractionRing (R ⧸ kerIdeal x hx)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun q r => fractionFieldValue_add_le hx q r)

noncomputable def toFractionRingQuotient : R →+* FractionRing (R ⧸ kerIdeal x hx) :=
  (algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))).comp (Ideal.Quotient.mk _)

theorem norm_toFractionRingQuotient (r : R) : ‖toFractionRingQuotient hx r‖ = x r := by
  have : toFractionRingQuotient hx r = algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
      (Ideal.Quotient.mk _ r) / algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) 1 := by
    rw [map_one, div_one]; rfl
  rw [this, norm_eq_fractionFieldValue, fractionFieldValue_div hx _ _ one_ne_zero, quotientFun_mk, ← map_one (Ideal.Quotient.mk (kerIdeal x hx)),
    quotientFun_mk, hx.one, div_one]

theorem exists_eq_toFractionRingQuotient_div (q : FractionRing (R ⧸ kerIdeal x hx)) :
    ∃ a b : R, x b ≠ 0 ∧ q = toFractionRingQuotient hx a / toFractionRingQuotient hx b := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div_algebraMap hx q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, b, ?_, rfl⟩
  rw [← quotientFun_mk hx]
  exact (quotientFun_pos hx hb).ne'

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.ConnectedSpectrumTower
