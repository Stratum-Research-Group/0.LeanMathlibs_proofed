import Desingularization.OrthogonalPBasis.ResidueClassPthRoot
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
open Desingularization.NonarchimedeanAnalysis (IsOrthonormalPBasis HasBoundedCoeffs supNorm)
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (n : ℕ) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]

def boundedSeriesSubring : Subring (MvPowerSeries (Fin n) Ω) where
  carrier := {f | HasBoundedCoeffs f}
  mul_mem' := hasBoundedCoeffs_mul
  one_mem' := hasBoundedCoeffs_one
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  neg_mem' := hasBoundedCoeffs_neg

noncomputable def supNormValuation : Valuation (boundedSeriesSubring n Ω) ℝ≥0 where
  toFun f := (⟨supNorm (f : MvPowerSeries (Fin n) Ω), supNorm_nonneg _⟩ : ℝ≥0)
  map_zero' := NNReal.eq (by
    show supNorm ((0 : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) = 0; simp [supNorm_zero])
  map_one' := NNReal.eq (by
    show supNorm ((1 : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) = 1; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    show supNorm ((f * g : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      supNorm (f : MvPowerSeries (Fin n) Ω) * supNorm (g : MvPowerSeries (Fin n) Ω)
    simp only [Subring.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    apply NNReal.coe_le_coe.mp
    simp only [NNReal.coe_max, NNReal.coe_mk, Subring.coe_add]
    exact supNorm_add_le f.2 g.2

lemma coe_supNormValuation (f : boundedSeriesSubring n Ω) : (supNormValuation n Ω f : ℝ) = supNorm (f : MvPowerSeries (Fin n) Ω) := rfl

lemma nonZeroDivisors_le_primeCompl_supp_supNormValuation : nonZeroDivisors (boundedSeriesSubring n Ω) ≤ (supNormValuation n Ω).supp.primeCompl := by
  intro s hs
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  show s ∉ (supNormValuation n Ω).supp
  rw [Valuation.mem_supp_iff]
  intro h
  apply hs0
  have h2 : supNorm (s : MvPowerSeries (Fin n) Ω) = 0 := by
    rw [← coe_supNormValuation, h]; rfl
  exact Subtype.ext (eq_zero_of_supNorm_eq_zero s.2 h2)

abbrev BoundedSeriesFractionRing := FractionRing (boundedSeriesSubring n Ω)

noncomputable def fractionSupNormValuation : Valuation (BoundedSeriesFractionRing n Ω) ℝ≥0 := (supNormValuation n Ω).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_supNormValuation n Ω) (BoundedSeriesFractionRing n Ω)

noncomputable def supNormAbsoluteValue : AbsoluteValue (BoundedSeriesFractionRing n Ω) ℝ where
  toFun x := (fractionSupNormValuation n Ω x : ℝ)
  map_mul' x y := by simp
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := (NNReal.coe_le_coe.mpr ((fractionSupNormValuation n Ω).map_add x y)).trans (by
    rw [NNReal.coe_max]; exact max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

abbrev BoundedSeriesNormedFractionField := WithAbs (supNormAbsoluteValue n Ω)

lemma norm_eq_fractionSupNormValuation (x : BoundedSeriesNormedFractionField n Ω) : ‖x‖ = (fractionSupNormValuation n Ω (WithAbs.ofAbs x) : ℝ) := rfl

instance instIsUltrametricDistBoundedSeriesNormedFractionField : IsUltrametricDist (BoundedSeriesNormedFractionField n Ω) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
    rw [norm_eq_fractionSupNormValuation, norm_eq_fractionSupNormValuation, norm_eq_fractionSupNormValuation, WithAbs.ofAbs_add, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionSupNormValuation n Ω).map_add _ _

noncomputable def boundedSeriesToNormedFractionField : boundedSeriesSubring n Ω →+* BoundedSeriesNormedFractionField n Ω :=
  (WithAbs.equiv (supNormAbsoluteValue n Ω)).symm.toRingHom.comp (algebraMap (boundedSeriesSubring n Ω) (BoundedSeriesFractionRing n Ω))

lemma norm_boundedSeriesToNormedFractionField (f : boundedSeriesSubring n Ω) : ‖boundedSeriesToNormedFractionField n Ω f‖ = supNorm (f : MvPowerSeries (Fin n) Ω) := by
  rw [norm_eq_fractionSupNormValuation]
  show (fractionSupNormValuation n Ω (algebraMap _ _ f) : ℝ) = _
  rw [fractionSupNormValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CharP Ω p]

noncomputable def boundedSeriesC : Ω →+* boundedSeriesSubring n Ω :=
  (C : Ω →+* MvPowerSeries (Fin n) Ω).codRestrict (boundedSeriesSubring n Ω) (fun a => hasBoundedCoeffs_C a)

instance instCharPBoundedSeriesNormedFractionField : CharP (BoundedSeriesNormedFractionField n Ω) p :=
  charP_of_injective_ringHom ((boundedSeriesToNormedFractionField n Ω).comp (boundedSeriesC (n := n))).injective p

noncomputable def boundedSeriesX (m : Fin n) : boundedSeriesSubring n Ω := ⟨X m, hasBoundedCoeffs_X m⟩

noncomputable def boundedSeriesMonomial (R : Fin n → Fin p) : boundedSeriesSubring n Ω := ⟨monomial (finsuppOfResidues R) 1, hasBoundedCoeffs_monomial _⟩

lemma prod_boundedSeriesX_pow (R : Fin n → Fin p) : ∏ m, boundedSeriesX (Ω := Ω) m ^ (R m : ℕ) = boundedSeriesMonomial R := by
  apply Subtype.ext
  show _ = (monomial (finsuppOfResidues R) 1 : MvPowerSeries (Fin n) Ω)
  rw [← prod_X_pow_eq_monomial R]
  simp only [SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, boundedSeriesX]

lemma prod_boundedSeriesToNormedFractionField_X_pow (R : Fin n → Fin p) :
    (∏ m, boundedSeriesToNormedFractionField n Ω (boundedSeriesX m) ^ (R m : ℕ)) = boundedSeriesToNormedFractionField n Ω (boundedSeriesMonomial R) := by
  rw [← prod_boundedSeriesX_pow, map_prod]; simp [map_pow]

lemma boundedSeriesToNormedFractionField_ne_zero {b : boundedSeriesSubring n Ω} (hb : b ≠ 0) : boundedSeriesToNormedFractionField n Ω b ≠ 0 := by
  intro h
  have := norm_boundedSeriesToNormedFractionField n Ω b
  rw [h, norm_zero] at this
  exact hb (Subtype.ext (eq_zero_of_supNorm_eq_zero b.2 this.symm))

lemma coe_sum_boundedSeriesMonomial_mul_pow (c : (Fin n → Fin p) → boundedSeriesSubring n Ω) :
    ((∑ R, boundedSeriesMonomial R * c R ^ p : boundedSeriesSubring n Ω) : MvPowerSeries (Fin n) Ω) =
      ∑ R, monomial (finsuppOfResidues R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p := by
  simp [boundedSeriesMonomial]

theorem isOrthonormalPBasis_boundedSeriesX [IsAlgClosed Ω] : IsOrthonormalPBasis p (fun m => boundedSeriesToNormedFractionField n Ω (boundedSeriesX m)) := by
  refine ⟨fun x => ?_, fun a J => ⟨?_, fun m => ?_⟩⟩
  · obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := boundedSeriesSubring n Ω) (WithAbs.ofAbs x)
    have hb0 : boundedSeriesToNormedFractionField n Ω b ≠ 0 := boundedSeriesToNormedFractionField_ne_zero (nonZeroDivisors.ne_zero hb)
    have hx : x = boundedSeriesToNormedFractionField n Ω a / boundedSeriesToNormedFractionField n Ω b := by
      rw [← WithAbs.toAbs_ofAbs (supNormAbsoluteValue n Ω) x, ← hab]; rfl
    set c : boundedSeriesSubring n Ω := a * b ^ (p - 1) with hc
    set G : (Fin n → Fin p) → boundedSeriesSubring n Ω := fun R => ⟨residueClassPthRoot (c : MvPowerSeries (Fin n) Ω) R,
      hasBoundedCoeffs_residueClassPthRoot c.2 R⟩ with hG
    have hdec : c = ∑ R, boundedSeriesMonomial R * G R ^ p := by
      apply Subtype.ext
      rw [coe_sum_boundedSeriesMonomial_mul_pow]
      exact eq_sum_monomial_mul_residueClassPthRoot_pow (c : MvPowerSeries (Fin n) Ω)
    refine ⟨fun R => boundedSeriesToNormedFractionField n Ω (G R) / boundedSeriesToNormedFractionField n Ω b, ?_⟩
    have hp1 : p = (p - 1) + 1 := by have := hp.out.pos; omega
    have e1 : boundedSeriesToNormedFractionField n Ω a / boundedSeriesToNormedFractionField n Ω b = boundedSeriesToNormedFractionField n Ω c / boundedSeriesToNormedFractionField n Ω b ^ p := by
      rw [hc, map_mul, map_pow]
      have hbp : boundedSeriesToNormedFractionField n Ω b ^ p = boundedSeriesToNormedFractionField n Ω b ^ (p - 1) * boundedSeriesToNormedFractionField n Ω b := by rw [← pow_succ, ← hp1]
      rw [hbp]
      field_simp
    rw [hx, e1, hdec, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [prod_boundedSeriesToNormedFractionField_X_pow, map_mul, map_pow, div_pow, mul_div_assoc]
  · obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (nonZeroDivisors (boundedSeriesSubring n Ω)) (fun R => WithAbs.ofAbs (a R))
    choose c hc using hb
    have hb0 : boundedSeriesToNormedFractionField n Ω (b : boundedSeriesSubring n Ω) ≠ 0 := boundedSeriesToNormedFractionField_ne_zero (nonZeroDivisors.ne_zero b.2)
    have hca : ∀ R, boundedSeriesToNormedFractionField n Ω (c R) = boundedSeriesToNormedFractionField n Ω b * a R := fun R => by
      show WithAbs.toAbs _ (algebraMap _ _ (c R)) = _
      rw [hc R, Algebra.smul_def]; rfl
    have hnb : 0 < ‖boundedSeriesToNormedFractionField n Ω (b : boundedSeriesSubring n Ω)‖ := norm_pos_iff.mpr hb0
    have key : ‖boundedSeriesToNormedFractionField n Ω b‖ ^ p * ‖∑ R, (∏ m, boundedSeriesToNormedFractionField n Ω (boundedSeriesX m) ^ (R m : ℕ)) * a R ^ p‖ =
        supNorm (∑ R, monomial (finsuppOfResidues R) 1 * (c R : MvPowerSeries (Fin n) Ω) ^ p) := by
      rw [← coe_sum_boundedSeriesMonomial_mul_pow, ← norm_boundedSeriesToNormedFractionField, ← norm_pow, ← norm_mul, Finset.mul_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [prod_boundedSeriesToNormedFractionField_X_pow, map_mul, map_pow, hca, mul_pow]; ring
    have h2 := supNorm_pow_le_supNorm_sum_monomial_mul_pow (fun R => (c R : MvPowerSeries (Fin n) Ω)) (fun R => (c R).2) J
    rw [← key, ← norm_boundedSeriesToNormedFractionField, hca, norm_mul, mul_pow] at h2
    exact le_of_mul_le_mul_left h2 (pow_pos hnb p)
  · rw [norm_boundedSeriesToNormedFractionField]; simp [boundedSeriesX, supNorm_X]

end

end Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap
