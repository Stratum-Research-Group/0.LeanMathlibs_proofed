import Desingularization.SemistableReduction.PthRootSeries.PowCharCoeffs
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {p : ℕ} [hp : Fact p.Prime] [CharP P p] [IsAlgClosed P]
  {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {d : ℕ} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

namespace IsOrthonormalBasisOverSubst
variable (hB : IsOrthonormalBasisOverSubst w d bas)
include hB

theorem exists_eq_subst_of_pow_char_eq_subst (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G)
    (h : F ^ p = subst w G) : ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ F = subst w G₁ := by
  have := Desingularization.SemistableReduction.UniversalPolydiscs.ArtinSchreierTower.charP_mvPowerSeries (j := j) (P := P) p
  have hv : Matrix.vecMul (fun a => subst w (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv a G)) (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a)) = 0 := by
    funext l
    have h1 : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l (F ^ p) = 0 := by
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
    rw [h, hB.subst_eq_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_comp hB.admissible_zero le_rfl zero_lt_one hG l] at h1
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply, hB.subst_eq_comp]
    exact h1
  have hdet : (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (w a)).det ≠ 0 := by
    intro h0
    apply hjac.1
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w = 0 := h0
    rw [this, map_zero]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hdet hv
  have hpd : ∀ a, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv a G = 0 := fun a =>
    hB.eq_of_subst_eq (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hG a) Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero (by rw [hB.subst_zero]; exact congrFun hz a)
  obtain ⟨G₁, hG₁, hpow⟩ := exists_pow_char_eq_of_pd_eq_zero (p := p) hG hpd
  refine ⟨G₁, hG₁, frobenius_inj (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p ?_⟩
  rw [frobenius_def, frobenius_def, h, ← hpow, hB.subst_pow hG₁]

theorem exists_eq_subst_of_pow_char_pow_eq_subst (hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)) (N : ℕ) {F G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G)
    (h : F ^ p ^ N = subst w G) : ∃ G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G₁ ∧ F = subst w G₁ := by
  induction N generalizing F G with
  | zero => exact ⟨G, hG, by simpa using h⟩
  | succ N ih =>
    rw [pow_succ, pow_mul] at h
    obtain ⟨G', hG', h'⟩ := hB.exists_eq_subst_of_pow_char_eq_subst hjac hG h
    exact ih hF hG' h'

end IsOrthonormalBasisOverSubst
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ConstantFiberIdeal
