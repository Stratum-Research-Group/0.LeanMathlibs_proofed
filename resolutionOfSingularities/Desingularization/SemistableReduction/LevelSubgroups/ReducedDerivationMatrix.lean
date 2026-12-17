import Desingularization.SemistableReduction.LevelSubgroups.DerivationMatrix
import Desingularization.CompleteValuedFields.RingOfIntegersResidue
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition MvPolynomial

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

noncomputable def integersSubtype (K' : Subfield P) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' →+* P := K'.subtype.comp (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K').subtype

@[simp] lemma integersSubtype_apply (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : integersSubtype K' a = ((a : K') : P) := rfl

lemma norm_integersSubtype_le_one (a : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K') : ‖integersSubtype K' a‖ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 a.2

def toIntegers (g : K') (h : ‖(g : P)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers K' := ⟨g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j} (B : FormalGaFlow U)

noncomputable def derivationMatrixIntegers (n : ℕ) (a m : Fin U.M) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K' := toIntegers (derivationMatrixBaseField B n a m) (norm_derivationMatrix_le_one B n a m)

@[simp] lemma coe_derivationMatrixIntegers (n : ℕ) (a m : Fin U.M) : ((derivationMatrixIntegers B n a m : U.K') : P) = derivationMatrix B n a m := rfl

@[simp] lemma integersSubtype_derivationMatrixIntegers (n : ℕ) (a m : Fin U.M) : integersSubtype U.K' (derivationMatrixIntegers B n a m) = derivationMatrix B n a m := rfl

noncomputable def derivationMatrixPowerSeries : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')) :=
  Matrix.of fun a m => PowerSeries.mk fun n => derivationMatrixIntegers B n a m

noncomputable def reducedDerivationMatrix : Matrix (Fin U.M) (Fin U.M) (PowerSeries (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')) :=
  (derivationMatrixPowerSeries B).map (PowerSeries.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')))

lemma coeff_reducedDerivationMatrix (n : ℕ) (a m : Fin U.M) :
    PowerSeries.coeff n (reducedDerivationMatrix B a m) = IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K') (derivationMatrixIntegers B n a m) := by
  simp [reducedDerivationMatrix, derivationMatrixPowerSeries]

lemma derivationMatrixIntegers_zero (a m : Fin U.M) : derivationMatrixIntegers B 0 a m = if a = m then 1 else 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivationMatrix B 0 a m = _
  rw [derivationMatrix_zero]; split_ifs <;> rfl

lemma derivationMatrixIntegers_self_of_pos (n : ℕ) (hn : 0 < n) (a : Fin U.M) : derivationMatrixIntegers B n a a = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivationMatrix B n a a = 0
  exact derivationMatrix_diag_eq_zero B n hn a

lemma derivationMatrixIntegers_eq_zero_of_lt (n : ℕ) (a m : Fin U.M) (h : a < m) : derivationMatrixIntegers B n a m = 0 := by
  apply Subtype.ext; apply Subtype.ext
  show derivationMatrix B n a m = 0
  exact derivationMatrix_eq_zero_of_lt B n a m h

lemma isUnitriangular_reducedDerivationMatrix : UnipotentFrames.IsUnitriangular (reducedDerivationMatrix B) := by
  refine ⟨fun a => ?_, fun a l h => ?_⟩
  · ext n
    rw [coeff_reducedDerivationMatrix, PowerSeries.coeff_one]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [derivationMatrixIntegers_zero, if_pos rfl, map_one, if_pos rfl]
    · rw [derivationMatrixIntegers_self_of_pos B n hn, map_zero, if_neg hn.ne']
  · ext n
    rw [coeff_reducedDerivationMatrix, derivationMatrixIntegers_eq_zero_of_lt B n a l h, map_zero, map_zero]

lemma reducedDerivationMatrix_coeff_zero : (reducedDerivationMatrix B).map (PowerSeries.coeff 0) = 1 := by
  ext a m
  rw [Matrix.map_apply, coeff_reducedDerivationMatrix, derivationMatrixIntegers_zero, Matrix.one_apply]
  split_ifs <;> simp

lemma reducedDerivationMatrix_coeff_mul_coeff (i j' : ℕ) : (reducedDerivationMatrix B).map (PowerSeries.coeff i) * (reducedDerivationMatrix B).map (PowerSeries.coeff j') =
    ((i + j').choose i : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K') • (reducedDerivationMatrix B).map (PowerSeries.coeff (i + j')) := by
  ext a r
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, coeff_reducedDerivationMatrix, smul_eq_mul]
  have h := norm_derivationMatrix_mul_sub_choose_lt_one B j' i a r
  rw [add_comm j' i, ← Nat.choose_symm_add] at h
  simp_rw [← map_mul, ← map_sum, ← map_natCast (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers U.K')), ← map_mul]
  rw [residue_eq_residue_iff_norm_sub_lt_one]
  simpa [derivationMatrixIntegers, toIntegers, derivationMatrixBaseField] using h

end

end Desingularization.SemistableReduction.AnalyticFrames.DerivationMatrixKernel
