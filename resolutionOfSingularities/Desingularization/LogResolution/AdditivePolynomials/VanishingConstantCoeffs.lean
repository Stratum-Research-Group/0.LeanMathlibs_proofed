import Desingularization.LogResolution.AdditivePolynomials.BoundedSeriesCoordinateChange
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BallSubgroup
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def ConstantCoeffsZero (a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) : Prop := ∀ m, constantCoeff (a.1 m) = 0

lemma constantCoeff_comp_of_constantCoeffsZero (b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) (hb : ConstantCoeffsZero b) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.comp b.1 f) = constantCoeff f := by
  obtain ⟨ρ, h0, h1, ha⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism b.2
  rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.constantCoeff_comp ha h0 h1 hf]
  have e : (fun m => constantCoeff (b.1 m)) = fun _ => (0 : P) := funext hb
  rw [e]
  exact Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.evalTsum_zero f

lemma constantCoeffsZero_mul {a b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) (hb : ConstantCoeffsZero b) : ConstantCoeffsZero (a * b) := fun m => by
  rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_mul_val, constantCoeff_comp_of_constantCoeffsZero b hb (a.2.1 m).1.hasBoundedCoeffs, ha]

lemma constantCoeffsZero_inv {a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) : ConstantCoeffsZero a⁻¹ := fun m => by
  have h := congrArg (fun b : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P => constantCoeff (b.1 m)) (inv_mul_cancel a)
  simp only [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_mul_val, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.unitPolydiscAut_one_val, constantCoeff_X] at h
  rwa [constantCoeff_comp_of_constantCoeffsZero a ha ((a⁻¹).2.1 m).1.hasBoundedCoeffs] at h

lemma constantCoeffsZero_mapAutOfIsometry (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P} (ha : ConstantCoeffsZero a) : ConstantCoeffsZero (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg a) :=
  fun m => by
    rw [Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_val, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      ha, map_zero]

lemma mapAutOfIsometry_symm_conj_mul_eq (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (hg' : ∀ x, ‖g.symm x‖ = ‖x‖)
    (W Sg T D1 : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.UnitPolydiscAut j P) (r2 : T * (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W) = 1) :
    Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (Sg * (W * D1 * W⁻¹) * Sg⁻¹) * W = W * Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g.symm hg' (T⁻¹ * D1 * T) := by
  have hx : Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W = T⁻¹ := eq_inv_of_mul_eq_one_right r2
  have hT : T = (Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry g hg W⁻¹ * Sg * W)⁻¹ := by rw [hx, inv_inv]
  rw [hT]
  simp only [mul_inv_rev, inv_inv, map_mul, map_inv, Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism.mapAutOfIsometry_symm_apply]
  group

end
end Desingularization.LogResolution.AnalyticFrames.BallSubgroup
