import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.DigitExpansion
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IsOrthogonalBasis IsBounded supNorm)
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable (n : ℕ) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def boundedSubring : Subring (MvPowerSeries (Fin n) Ω) where
  carrier := {f | IsBounded f}
  mul_mem' := hasBoundedCoeffs_mul
  one_mem' := hasBoundedCoeffs_one
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  neg_mem' := hasBoundedCoeffs_neg

noncomputable def boundedValuation : Valuation (boundedSubring n Ω) ℝ≥0 where
  toFun f := (⟨supNorm (f : MvPowerSeries (Fin n) Ω), supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show supNorm ((0 : boundedSubring n Ω) : MvPowerSeries (Fin n) Ω) = 0; simp [supNorm_zero])
  map_one' := NNReal.eq (by
    show supNorm ((1 : boundedSubring n Ω) : MvPowerSeries (Fin n) Ω) = 1; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    show supNorm ((f * g : boundedSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      supNorm (f : MvPowerSeries (Fin n) Ω) * supNorm (g : MvPowerSeries (Fin n) Ω)
    simp only [Subring.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact supNorm_add_le f.2 g.2

lemma bound_coe (f : boundedSubring n Ω) : (boundedValuation n Ω f : ℝ) = supNorm (f : MvPowerSeries (Fin n) Ω) := rfl

lemma sum_spec : nonZeroDivisors (boundedSubring n Ω) ≤ (boundedValuation n Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (boundedValuation n Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : supNorm (s : MvPowerSeries (Fin n) Ω) = 0 := by
    rw [← bound_coe, h]; rfl
  exact Subtype.ext (eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev fractionField := FractionRing (boundedSubring n Ω)

noncomputable def fractionFieldValuation : Valuation (fractionField n Ω) ℝ≥0 := (boundedValuation n Ω).extendToLocalization (sum_spec n Ω) (fractionField n Ω)

noncomputable def fractionFieldAbs : AbsoluteValue (fractionField n Ω) ℝ where
  toFun x := (fractionFieldValuation n Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((fractionFieldValuation n Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev splittingField := WithAbs (fractionFieldAbs n Ω)

lemma norm_seriesSum (x : splittingField n Ω) : ‖x‖ = (fractionFieldValuation n Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistSplittingField : IsUltrametricDist (splittingField n Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_seriesSum, norm_seriesSum, norm_seriesSum, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionFieldValuation n Ω).map_add _ _

noncomputable def inverseMap : boundedSubring n Ω →+* splittingField n Ω :=
  (WithAbs.equiv (fractionFieldAbs n Ω)).symm.toRingHom.comp (algebraMap (boundedSubring n Ω) (fractionField n Ω))

lemma norm_inverseMap (f : boundedSubring n Ω) : ‖inverseMap n Ω f‖ = supNorm (f : MvPowerSeries (Fin n) Ω) := by
  rw [norm_seriesSum]
  show (fractionFieldValuation n Ω (algebraMap _ _ f) : ℝ) = _
  rw [fractionFieldValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def completedRing : Ω →+* boundedSubring n Ω :=
  (C : Ω →+* MvPowerSeries (Fin n) Ω).codRestrict (boundedSubring n Ω) (fun a => hasBoundedCoeffs_C a)

instance instCharPSplittingField : CharP (splittingField n Ω) p :=
  charP_of_injective_ringHom ((inverseMap n Ω).comp (completedRing (n := n))).injective p

noncomputable def ringGenerator (m : Fin n) : boundedSubring n Ω := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def ringMaximalIdeal (R : Fin n → Fin p) : boundedSubring n Ω := ⟨monomial (residueIndex R) 1, hasBoundedCoeffs_monomial _⟩

lemma prod_remainder (R : Fin n → Fin p) : ∏ m, ringGenerator (Ω := Ω) m ^ (R m : ℕ) = ringMaximalIdeal R := by
  apply Subtype.ext
  show _ = (monomial (residueIndex R) 1 : MvPowerSeries (Fin n) Ω)
  rw [← monomial_eq_X_pow R]
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, ringGenerator]

lemma monotone_psi (R : Fin n → Fin p) :
    (∏ m, inverseMap n Ω (ringGenerator m) ^ (R m : ℕ)) = inverseMap n Ω (ringMaximalIdeal R) := by
  rw [← prod_remainder, map_prod]; simp [map_pow]

lemma inverseMap_ne_zero {b : boundedSubring n Ω} (hb : b ≠ 0) : inverseMap n Ω b ≠ 0 := by
  intro h
  have := norm_inverseMap n Ω b
  rw [h, norm_zero] at this
  exact hb (Subtype.ext (eq_zero_of_supNorm_eq_zero b.2 this.symm))

lemma coe_sum_remainder (c : (Fin n → Fin p) → boundedSubring n Ω) :
    ((∑ R, ringMaximalIdeal R * c R ^ p : boundedSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      ∑ R, monomial (residueIndex R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p := by
  simp [ringMaximalIdeal]

theorem order_seriesSum [IsAlgClosed Ω] : IsOrthogonalBasis p (fun m => inverseMap n Ω (ringGenerator m)) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := boundedSubring n Ω) (WithAbs.ofAbs x)
    have hb0 : inverseMap n Ω b ≠ 0 := inverseMap_ne_zero (nonZeroDivisors.ne_zero hb)
    have hx : x = inverseMap n Ω a / inverseMap n Ω b := by
      rw [← WithAbs.toAbs_ofAbs (fractionFieldAbs n Ω) x, ← hab]; rfl
    set c : boundedSubring n Ω := a * b ^ (p - 1) with hc
    set G : (Fin n → Fin p) → boundedSubring n Ω := fun R => ⟨partition (c : MvPowerSeries (Fin n) Ω) R,
      hasBoundedCoeffs_partialSum c.2 R⟩ with hG
    have hdec : c = ∑ R, ringMaximalIdeal R * G R ^ p := by
      apply Subtype.ext
      rw [coe_sum_remainder]
      exact eq_quotient_add_remainder (c : MvPowerSeries (Fin n) Ω)
    refine ⟨fun R => inverseMap n Ω (G R) / inverseMap n Ω b, ?_⟩
    have hp1 : p = (p - 1) + 1 := by have := hp.out.pos; omega
    have e1 : inverseMap n Ω a / inverseMap n Ω b = inverseMap n Ω c / inverseMap n Ω b ^ p := by
      rw [hc, map_mul, map_pow]
      have hbp : inverseMap n Ω b ^ p = inverseMap n Ω b ^ (p - 1) * inverseMap n Ω b := by rw [← pow_succ, ← hp1]
      rw [hbp]
      field_simp
    rw [hx, e1, hdec, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [monotone_psi, map_mul, map_pow, div_pow, mul_div_assoc]
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (boundedSubring n Ω)) (fun R => WithAbs.ofAbs (a R))
    choose c hc using hb
    have hb0 : inverseMap n Ω (b : boundedSubring n Ω) ≠ 0 := inverseMap_ne_zero (nonZeroDivisors.ne_zero b.2)
    have hca : ∀ R, inverseMap n Ω (c R) = inverseMap n Ω b * a R := fun R => by
      show WithAbs.toAbs _ (algebraMap _ _ (c R)) = _
      rw [hc R, Algebra.smul_def]; rfl
    have hnb : 0 < ‖inverseMap n Ω (b : boundedSubring n Ω)‖ := norm_pos_iff.mpr hb0
    have key : ‖inverseMap n Ω b‖ ^ p * ‖∑ R, (∏ m, inverseMap n Ω (ringGenerator m) ^ (R m : ℕ)) * a R ^ p‖ =
        supNorm (∑ R, monomial (residueIndex R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p) := by
      rw [← coe_sum_remainder, ← norm_inverseMap, ← norm_pow, ← norm_mul, Finset.mul_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [monotone_psi, map_mul, map_pow, hca, mul_pow]; ring
    have h2 := sum_primitiveRoot_pow_eq_zero (fun R => (c R : MvPowerSeries (Fin n) Ω)) (fun R => (c R).2) J
    rw [← key, ← norm_inverseMap, hca, norm_mul, mul_pow] at h2
    exact le_of_mul_le_mul_left h2 (pow_pos hnb p)
  · rw [norm_inverseMap]; simp [ringGenerator, supNorm_X]

end

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AgreementUpToOrder
