import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CorrectionMatrix
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.InfiniteResidueField
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition MvPolynomial

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {K' : Subfield P}

lemma reduction_eq_zero_iff (a : stalk K') : IsLocalRing.residue (stalk K') a = 0 ↔ ‖((a : K') : P)‖ < 1 := by
  have h1 : ‖((a : K') : P)‖ ≤ 1 := mem_integers.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne h1 fun he => (residue_ne_zero_iff a).2 he h
  · intro h
    by_contra hne
    exact (ne_of_lt h) ((residue_ne_zero_iff a).1 hne)

lemma reduction_eq_iff (a b : stalk K') :
    IsLocalRing.residue (stalk K') a = IsLocalRing.residue (stalk K') b ↔ ‖((a : K') : P) - ((b : K') : P)‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, reduction_eq_zero_iff]; rfl

noncomputable def stalkInclusion (K' : Subfield P) : stalk K' →+* P := K'.subtype.comp (stalk K').subtype

@[simp] lemma inclusion_apply (a : stalk K') : stalkInclusion K' a = ((a : K') : P) := rfl

lemma norm_inclusion_le (a : stalk K') : ‖stalkInclusion K' a‖ ≤ 1 := mem_integers.1 a.2

def toStalk (g : K') (h : ‖(g : P)‖ ≤ 1) : stalk K' := ⟨g, mem_integers.2 h⟩

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : UnitData k p η j} (B : EquivariantData U)

noncomputable def stalkModule (n : ℕ) (a m : Fin U.M) : stalk U.K' := toStalk (coefficientMatrixField B n a m) (correctionMatrix_norm B n a m)

@[simp] lemma baseMatrix_coe (n : ℕ) (a m : Fin U.M) : ((stalkModule B n a m : U.K') : P) = coefficientMatrix B n a m := rfl

@[simp] lemma inclusion_comp_operator (n : ℕ) (a m : Fin U.M) : stalkInclusion U.K' (stalkModule B n a m) = coefficientMatrix B n a m := rfl

noncomputable def matrixOfSeries : Matrix (Fin U.M) (Fin U.M) (PowerSeries (stalk U.K')) :=
  Matrix.of fun a m => PowerSeries.mk fun n => stalkModule B n a m

noncomputable def residueSubstitution : Matrix (Fin U.M) (Fin U.M) (PowerSeries (residue U.K')) :=
  (matrixOfSeries B).map (PowerSeries.map (IsLocalRing.residue (stalk U.K')))

lemma coeff_seriesMap (n : ℕ) (a m : Fin U.M) :
    PowerSeries.coeff n (residueSubstitution B a m) = IsLocalRing.residue (stalk U.K') (stalkModule B n a m) := by
  simp [residueSubstitution, matrixOfSeries]

lemma operator_zero (a m : Fin U.M) : stalkModule B 0 a m = if a = m then 1 else 0 := by
  apply Subtype.ext; apply Subtype.ext
  show coefficientMatrix B 0 a m = _
  rw [correctionMatrix_zero]; split_ifs <;> rfl

lemma baseMatrix_diag (n : ℕ) (hn : 0 < n) (a : Fin U.M) : stalkModule B n a a = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show coefficientMatrix B n a a = 0
  exact correctionMatrix_diag B n hn a

lemma baseMatrix_upperTriangular (n : ℕ) (a m : Fin U.M) (h : a < m) : stalkModule B n a m = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show coefficientMatrix B n a m = 0
  exact correctionMatrix_upperTriangular B n a m h

lemma seriesMap_isUpperTriangular : DimensionThree.IsUpperTriangular (residueSubstitution B) := by
  refine ⟨fun a => ?_, fun a l h => ?_⟩
  · ext n
    rw [coeff_seriesMap, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [operator_zero, if_pos rfl, map_one, if_pos rfl]
    · rw [baseMatrix_diag B n hn, map_zero, if_neg hn.ne']
  · ext n
    rw [coeff_seriesMap, baseMatrix_upperTriangular B n a l h, map_zero, map_zero]

lemma seriesMap_zero : (residueSubstitution B).map (PowerSeries.coeff 0) = 1 := by
  ext a m
  rw [Matrix.map_apply, coeff_seriesMap, operator_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma seriesMap_iterate (i j' : ℕ) : (residueSubstitution B).map (PowerSeries.coeff i) * (residueSubstitution B).map (PowerSeries.coeff j') =
    ((i + j').choose i : residue U.K') • (residueSubstitution B).map (PowerSeries.coeff (i + j')) := by
  ext a r
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, coeff_seriesMap, smul_eq_mul]
  have h := correctionMatrix_iterate B j' i a r
  rw [add_comm j' i, ← Nat.choose_symm_add] at h
  simp_rw [← map_mul, ← map_sum, ← map_natCast (IsLocalRing.residue (stalk U.K')), ← map_mul]
  rw [reduction_eq_iff]
  simpa [stalkModule, toStalk, coefficientMatrixField] using h

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix
