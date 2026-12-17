import Desingularization.SemistableReduction.LevelSubgroups.ResidueFieldAutomorphism
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FrameSetting k p η j}

lemma residue_sum_constantCoeff_mul {s : ℕ} (c : Fin s → integralSubring U) (m : Fin s → P) (hm : ∀ i, ‖m i‖ ≤ 1) :
    residue (∑ i, MvPowerSeries.constantCoeff (((c i : integralSubring U) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i) =
      ∑ i, constantCoeffResidue U (c i) * residue (m i) := by
  rw [residue_sum _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_le_one U (c i)) (hm i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [residue_mul (norm_constantCoeff_le_one U (c i)) (hm i), constantCoeffResidue_apply]

def ConstantCoeffCompatible (U : FrameSetting k p η j) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO) : Prop :=
  ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
    ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
    ‖h y - ∑ i, MvPowerSeries.constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1

variable {E : Type u} [Field E] {red : U.O → E} {φ₂ : Desingularization.NonarchimedeanAnalysis.NormResidueField U.K' →+* E} (Dh : AutomorphismLiftData U E red φ₂)
  (h : P ≃ₐ[k] P) (hiso : ∀ z, ‖h z‖ = ‖z‖)

lemma constantCoeffResidue_coeffLift (hU1 : ConstantCoeffCompatible U h Dh.H) (a : valuationSubring U.K') :
    constantCoeffResidue U (Dh.cc a) = residueFieldAut h hiso (residue ((a : U.K') : P)) := by
  have h1 := hU1 (coeffInclusion U a) 1 (fun _ => Dh.cc a) (fun _ => 1)
    (fun _ => ⟨(Dh.cc a).2, by simp⟩) (by simp [affinoidEmbedding_coeffInclusion, Dh.hcc])
  simp only [Finset.univ_unique, Finset.sum_singleton, OneMemClass.coe_one, mul_one] at h1
  rw [residueFieldAut_residue h hiso (norm_valuationSubring_le_one U.K' a), constantCoeffResidue_apply]
  refine residue_eq_of_norm_sub_lt_one (norm_constantCoeff_le_one U _) (by rw [hiso]; exact norm_valuationSubring_le_one U.K' a) ?_
  rw [norm_sub_rev]; exact h1

lemma residueFieldAut_residue_eq_sum_of_norm_lt_one (hU1 : ConstantCoeffCompatible U h Dh.H) (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) {s : ℕ} (c : Fin s → integralSubring U)
    (m : Fin s → U.AA) (hm : ∀ i, ‖(m i : P)‖ ≤ 1)
    (hlt : ‖Dh.H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1) :
    residueFieldAut h hiso (residue (y : P)) = ∑ i, constantCoeffResidue U (c i) * residue (m i : P) := by
  have h1 := hU1 y s (fun i => c i) m (fun i => ⟨(c i).2, hm i⟩) hlt
  rw [residueFieldAut_residue h hiso hy, ← residue_sum_constantCoeff_mul c (fun i => (m i : P)) hm]
  exact residue_eq_of_norm_sub_lt_one (by rw [hiso]; exact hy)
    (norm_sum_le_one _ _ fun i _ => norm_mul_le_one (norm_constantCoeff_le_one U (c i)) (hm i)) h1

variable (hred : IsReductionHom U red)

lemma constantCoeffResidue_eq_residue_prod_of_diag (w : Fin U.M → P) (hw : ∀ a, ‖w a‖ = 1)
    (hΘd : ∀ a, ((Dh.Θ a a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = MvPowerSeries.C (w a)) (α : Fin U.M →₀ ℕ) (t : integralSubring U)
    (ht : reductionHom hred t = ∏ a, (Dh.residueMatrix a a) ^ α a) :
    constantCoeffResidue U t = residue (∏ a, w a ^ α a) ∧ residue (∏ a, w a ^ α a) ≠ 0 := by
  have h1 : reductionHom hred t = reductionHom hred (∏ a, Dh.Θ a a ^ α a) := by
    rw [ht, map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow]; rfl
  have hw1 : ∀ a, ‖w a ^ α a‖ ≤ 1 := fun a => by rw [norm_pow, hw, one_pow]
  refine ⟨?_, ?_⟩
  · rw [constantCoeffResidue_eq_of_reductionHom_eq hred h1, map_prod, residue_prod _ _ fun a _ => hw1 a]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [map_pow, residue_pow (hw a).le, constantCoeffResidue_apply, hΘd, MvPowerSeries.constantCoeff_C]
  · rw [Ne, residue_eq_zero_iff (norm_prod_le_one _ _ fun a _ => hw1 a), norm_prod]
    simp [hw]
end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
