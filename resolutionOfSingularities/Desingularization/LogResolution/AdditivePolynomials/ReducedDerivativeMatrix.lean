import Desingularization.LogResolution.AdditivePolynomials.DerivativeMatrix
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedConstants

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma residue_eq_zero_iff_norm_lt_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') a = 0 ↔ ‖((a : K') : P)‖ < 1 := by
  have h1 : ‖((a : K') : P)‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne h1 fun he => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).2 he h
  · intro h
    by_contra hne
    exact (ne_of_lt h) ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one a).1 hne)

lemma residue_eq_residue_iff_norm_sub_lt_one (a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') :
    IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') a = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') b ↔ ‖((a : K') : P) - ((b : K') : P)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_norm_lt_one]; rfl

noncomputable def integersToField (K' : Subfield P) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' →+* P := K'.subtype.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K').subtype

@[simp] lemma integersToField_apply (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : integersToField K' a = ((a : K') : P) := rfl

lemma norm_integersToField_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : ‖integersToField K' a‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

def toIntegers (g : K') (h : ‖(g : P)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' := ⟨g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} (B : FormalFlowData U)

noncomputable def derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' := toIntegers (derivativeMatrixSubfield B n a m) (norm_derivativeMatrix_le_one B n a m)

@[simp] lemma coe_derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : ((derivativeMatrixIntegers B n a m : U.K') : P) = derivativeMatrix B n a m := rfl

@[simp] lemma integersToField_derivativeMatrixIntegers (n : ℕ) (a m : Fin U.M) : integersToField U.K' (derivativeMatrixIntegers B n a m) = derivativeMatrix B n a m := rfl

noncomputable def derivativeMatrixSeries : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :=
  Matrix.of fun a m => PowerSeries.mk fun n => derivativeMatrixIntegers B n a m

noncomputable def reducedDerivativeMatrix : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
  (derivativeMatrixSeries B).map (PowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')))

lemma coeff_reducedDerivativeMatrix (n : ℕ) (a m : Fin U.M) :
    PowerSeries.coeff n (reducedDerivativeMatrix B a m) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K') (derivativeMatrixIntegers B n a m) := by
  simp [reducedDerivativeMatrix, derivativeMatrixSeries]

lemma derivativeMatrixIntegers_zero (a m : Fin U.M) : derivativeMatrixIntegers B 0 a m = if a = m then 1 else 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B 0 a m = _
  rw [derivativeMatrix_zero]; split_ifs <;> rfl

lemma derivativeMatrixIntegers_diag_eq_zero_of_pos (n : ℕ) (hn : 0 < n) (a : Fin U.M) : derivativeMatrixIntegers B n a a = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B n a a = 0
  exact derivativeMatrix_self_eq_zero B n hn a

lemma derivativeMatrixIntegers_eq_zero_of_lt (n : ℕ) (a m : Fin U.M) (h : a < m) : derivativeMatrixIntegers B n a m = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivativeMatrix B n a m = 0
  exact derivativeMatrix_eq_zero_of_lt B n a m h

lemma reducedDerivativeMatrix_isLowerUnitriangular : WoundFrames.IsLowerUnitriangular (reducedDerivativeMatrix B) := by
  refine ⟨fun a => ?_, fun a l h => ?_⟩
  · ext n
    rw [coeff_reducedDerivativeMatrix, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [derivativeMatrixIntegers_zero, if_pos rfl, map_one, if_pos rfl]
    · rw [derivativeMatrixIntegers_diag_eq_zero_of_pos B n hn, map_zero, if_neg hn.ne']
  · ext n
    rw [coeff_reducedDerivativeMatrix, derivativeMatrixIntegers_eq_zero_of_lt B n a l h, map_zero, map_zero]

lemma reducedDerivativeMatrix_coeff_zero : (reducedDerivativeMatrix B).map (PowerSeries.coeff 0) = 1 := by
  ext a m
  rw [Matrix.map_apply, coeff_reducedDerivativeMatrix, derivativeMatrixIntegers_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma reducedDerivativeMatrix_coeff_mul_coeff (i j' : ℕ) : (reducedDerivativeMatrix B).map (PowerSeries.coeff i) * (reducedDerivativeMatrix B).map (PowerSeries.coeff j') =
    ((i + j').choose i : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') • (reducedDerivativeMatrix B).map (PowerSeries.coeff (i + j')) := by
  ext a r
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, coeff_reducedDerivativeMatrix, smul_eq_mul]
  have h := norm_sum_derivativeMatrix_mul_sub_choose_lt_one B j' i a r
  rw [add_comm j' i, ← Nat.choose_symm_add] at h
  simp_rw [← map_mul, ← map_sum, ← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')), ← map_mul]
  rw [residue_eq_residue_iff_norm_sub_lt_one]
  simpa [derivativeMatrixIntegers, toIntegers, derivativeMatrixSubfield] using h

end

end Desingularization.LogResolution.AnalyticFrames.ReducedConstants
