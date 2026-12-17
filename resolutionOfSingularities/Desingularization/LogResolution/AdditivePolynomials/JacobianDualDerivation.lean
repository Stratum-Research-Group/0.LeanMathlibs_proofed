import Desingularization.LogResolution.AdditivePolynomials.IntegralCoefficients
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

noncomputable def jacobian (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Matrix.of fun l k => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)

noncomputable def jacobianInv (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  (jacobian t).det⁻¹ • (jacobian t).adjugate

lemma jacobian_mul_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : constantCoeff (jacobian t).det ≠ 0) : jacobian t * jacobianInv t = 1 := by
  rw [jacobianInv, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, MvPowerSeries.inv_mul_cancel _ h, one_smul]

lemma hasIntegralCoeffs_det_jacobian_and_adjugate {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobian t).det ∧ ∀ k l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs ((jacobian t).adjugate k l) := by
  let B : Matrix (Fin j) (Fin j) (integralSubring j P) := Matrix.of fun l k => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_formalPartialDeriv (ht l) k⟩
  have hB : (integralSubring j P).subtype.mapMatrix B = jacobian t := by ext l k; rfl
  refine ⟨?_, fun k l => ?_⟩
  · rw [← hB, ← RingHom.map_det]; exact (B.det).2
  · rw [← hB, ← RingHom.map_adjugate]; exact (B.adjugate k l).2

lemma hasIntegralCoeffs_jacobianInv {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l)) (h1 : ‖constantCoeff (jacobian t).det‖ = 1)
    (k l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (jacobianInv t k l) := by
  rw [jacobianInv, Matrix.smul_apply, smul_eq_mul]
  exact hasIntegralCoeffs_mul_of_hasIntegralCoeffs (hasIntegralCoeffs_inv (hasIntegralCoeffs_det_jacobian_and_adjugate ht).1 h1) ((hasIntegralCoeffs_det_jacobian_and_adjugate ht).2 k l)

noncomputable def dualDerivation (t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (i : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+ Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P where
  toFun f := ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k f
  map_zero' := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv]
  map_add' f g := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_add, mul_add, Finset.sum_add_distrib]

lemma supNorm_formalPartialDeriv_le {x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x) (k : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm x :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun K => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_formalPartialDeriv_le k x K).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hx _)

theorem isDerivationSystem_dualDerivation {p : ℕ} [Fact p.Prime] [CharP P p] {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l))
    (h1 : ‖constantCoeff (jacobian t).det‖ = 1) : IsDerivationSystem (normLtOneAddSubgroup j P) t (dualDerivation t) p where
  leib i a b := by
    simp only [dualDerivation, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    simp_rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring
  dt i l := by
    have h0 : constantCoeff (jacobian t).det ≠ 0 := by
      intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have := congrFun (congrFun (jacobian_mul_jacobianInv h0) l) i
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [jacobian, Matrix.of_apply] at this
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) = _
    rw [show (∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l)) = ∑ k, Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k (t l) * jacobianInv t k i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _, this]
    by_cases hil : i = l
    · subst hil; simp
    · simp [hil, Ne.symm hil]
  da i x hx := by
    show ∑ k, jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x ∈ normLtOneAddSubgroup j P
    refine AddSubgroup.sum_mem (normLtOneAddSubgroup j P) fun k _ => ?_
    have hN := hasIntegralCoeffs_jacobianInv ht h1 k i
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k), ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i * Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (jacobianInv t k i) * Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv k x) :=
          Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs hN) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv hx.1 k)
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul (supNorm_le_one_of_hasIntegralCoeffs hN) (supNorm_formalPartialDeriv_le hx.1 k) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) zero_le_one
      _ < 1 := by rw [one_mul]; exact hx.2
  ta l x hx := by
    refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1, ?_⟩
    calc Desingularization.NonarchimedeanAnalysis.supNorm (t l * x) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (t l) * Desingularization.NonarchimedeanAnalysis.supNorm x := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_of_hasIntegralCoeffs (ht l)) hx.1
      _ ≤ 1 * Desingularization.NonarchimedeanAnalysis.supNorm x := mul_le_mul_of_nonneg_right (supNorm_le_one_of_hasIntegralCoeffs (ht l)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hx.2
  nn n h0 hlt x hx := by
    have hn1 : ‖(n : P)‖ = 1 := norm_natCast_eq_one h0 hlt
    have hn0 : (n : P) ≠ 0 := by intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
    have hc : (n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (n : P) := (map_natCast C n).symm
    have hbx : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs x := by
      have e : x = C (n : P)⁻¹ * ((n : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x) := by
        rw [hc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn0, map_one, one_mul]
      rw [e]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hx.1
    refine ⟨hbx, ?_⟩
    have := hx.2
    rwa [hc, ← smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ hbx, hn1, one_mul] at this

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
