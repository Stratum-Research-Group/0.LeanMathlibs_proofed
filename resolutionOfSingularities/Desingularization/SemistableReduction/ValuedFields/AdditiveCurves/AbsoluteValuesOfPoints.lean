import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.MultiplicativeSeminorm
open scoped NNReal TensorProduct

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeSeminorm x)

noncomputable def valuationFunction (q : FractionRing (R ⧸ kernelIdeal x hx)) : ℝ :=
  residueClass x hx (Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q)) /
    residueClass x hx (Classical.choose (Classical.choose_spec
      (IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q)))

theorem valuation_div (a b : R ⧸ kernelIdeal x hx) (hb : b ≠ 0) :
    valuationFunction hx (algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) a /
      algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b) =
      residueClass x hx a / residueClass x hx b := by
  unfold valuationFunction
  set q := algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) a /
    algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b
  obtain ⟨hb', hq⟩ := Classical.choose_spec (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q))
  set a' := Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q)
  set b' := Classical.choose (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q))
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have inj := IsFractionRing.injective (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx))
  have hB : algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hB' : algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b' ≠ 0 :=
    fun h => hb'0 (inj (h.trans (map_zero _).symm))
  have e : a' * b = a * b' := by
    apply inj
    rw [map_mul, map_mul]
    have := hq
    rw [div_eq_div_iff hB' hB] at this
    exact this
  have h1 := congrArg (residueClass x hx) e
  rw [reduction_mul, reduction_mul] at h1
  rw [div_eq_div_iff (reduction_pos hx hb'0).ne' (reduction_pos hx hb).ne']
  exact h1

theorem exists_div_eq (q : FractionRing (R ⧸ kernelIdeal x hx)) :
    ∃ a b : R ⧸ kernelIdeal x hx, b ≠ 0 ∧
      q = algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) a /
        algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := R ⧸ kernelIdeal x hx) q
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

theorem valuation_mul (q r : FractionRing (R ⧸ kernelIdeal x hx)) : valuationFunction hx (q * r) = valuationFunction hx q * valuationFunction hx r := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div_eq hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_div_eq hx r
  rw [div_mul_div_comm, ← map_mul, ← map_mul, valuation_div hx _ _ (mul_ne_zero hb hd), valuation_div hx _ _ hb,
    valuation_div hx _ _ hd, reduction_mul, reduction_mul, div_mul_div_comm]

theorem valuation_add (q r : FractionRing (R ⧸ kernelIdeal x hx)) :
    valuationFunction hx (q + r) ≤ max (valuationFunction hx q) (valuationFunction hx r) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div_eq hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_div_eq hx r
  have inj := IsFractionRing.injective (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx))
  have hB : algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hD : algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) d ≠ 0 :=
    fun h => hd (inj (h.trans (map_zero _).symm))
  rw [div_add_div _ _ hB hD, ← map_mul, ← map_mul, ← map_mul, ← map_add,
    valuation_div hx _ _ (mul_ne_zero hb hd), valuation_div hx _ _ hb, valuation_div hx _ _ hd]
  have pb := reduction_pos hx hb
  have pd := reduction_pos hx hd
  rw [reduction_mul, div_le_iff₀ (mul_pos pb pd)]
  refine (reduction_add hx _ _).trans ?_
  rw [reduction_mul, reduction_mul, max_mul_of_nonneg _ _ (mul_pos pb pd).le]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
  · field_simp

theorem valuation_nonneg (q : FractionRing (R ⧸ kernelIdeal x hx)) : 0 ≤ valuationFunction hx q := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div_eq hx q
  rw [valuation_div hx _ _ hb]
  exact div_nonneg (reduction_nonneg hx a) (reduction_nonneg hx b)

theorem valuation_eq_zero_iff (q : FractionRing (R ⧸ kernelIdeal x hx)) : valuationFunction hx q = 0 ↔ q = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div_eq hx q
  have inj := IsFractionRing.injective (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx))
  have hB : algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  rw [valuation_div hx _ _ hb, div_eq_zero_iff, div_eq_zero_iff, reduction_eq_zero_iff, reduction_eq_zero_iff]
  constructor
  · rintro (h | h)
    · rw [h, map_zero]; exact Or.inl rfl
    · exact absurd h hb
  · rintro (h | h)
    · exact Or.inl (inj (h.trans (map_zero _).symm))
    · exact absurd h hB

noncomputable def absoluteValue : AbsoluteValue (FractionRing (R ⧸ kernelIdeal x hx)) ℝ where
  toFun := valuationFunction hx
  map_mul' := valuation_mul hx
  nonneg' := valuation_nonneg hx
  eq_zero' := valuation_eq_zero_iff hx
  add_le' q r := (valuation_add hx q r).trans (max_le_add_of_nonneg (valuation_nonneg hx q) (valuation_nonneg hx r))

noncomputable instance instNormedFieldFractionRingQuotientKernelIdeal : NormedField (FractionRing (R ⧸ kernelIdeal x hx)) :=
  (absoluteValue hx).toNormedField

theorem norm_apply_hom (q : FractionRing (R ⧸ kernelIdeal x hx)) : ‖q‖ = valuationFunction hx q := rfl

instance instIsUltrametricDistFractionRingQuotient : IsUltrametricDist (FractionRing (R ⧸ kernelIdeal x hx)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun q r => valuation_add hx q r)

noncomputable def pointInclusion : R →+* FractionRing (R ⧸ kernelIdeal x hx) :=
  (algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx))).comp (Ideal.Quotient.mk _)

theorem norm_inclusion (r : R) : ‖pointInclusion hx r‖ = x r := by
  have : pointInclusion hx r = algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx))
      (Ideal.Quotient.mk _ r) / algebraMap (R ⧸ kernelIdeal x hx) (FractionRing (R ⧸ kernelIdeal x hx)) 1 := by
    rw [map_one, div_one]; rfl
  rw [this, norm_apply_hom, valuation_div hx _ _ one_ne_zero, reduction_mk, ← map_one (Ideal.Quotient.mk (kernelIdeal x hx)),
    reduction_mk, hx.one, div_one]

theorem inclusion_surjective (q : FractionRing (R ⧸ kernelIdeal x hx)) :
    ∃ a b : R, x b ≠ 0 ∧ q = pointInclusion hx a / pointInclusion hx b := by
  obtain ⟨a, b, hb, rfl⟩ := exists_div_eq hx q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, b, ?_, rfl⟩
  rw [← reduction_mk hx]
  exact (reduction_pos hx hb).ne'

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness
