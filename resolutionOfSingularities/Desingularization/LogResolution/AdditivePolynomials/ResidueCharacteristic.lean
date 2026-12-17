import Desingularization.LogResolution.AdditivePolynomials.JacobianDualDerivation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma polydiscSeries_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← map_natCast (C (σ := Fin j) (R := P)), CharP.cast_eq_zero, map_zero]

lemma field_natCast_char_eq_zero : ((p : ℕ) : G.E) = 0 := by
  have h0 : ((p : ℕ) : G.O) = 0 := Subtype.ext (by simp [polydiscSeries_natCast_char_eq_zero])
  rw [← map_natCast G.ψ, h0, map_zero]

instance instCharPCompletedField : CharP G.E p := (CharP.charP_iff_prime_eq_zero hp.out).2 (field_natCast_char_eq_zero G)

lemma normResidueField_natCast_char_eq_zero : ((p : ℕ) : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) = 0 := by
  have h : ((p : ℕ) : (NormedField.valuation (K := G.E)).valuationSubring) = 0 :=
    Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue _), h, map_zero]

instance instCharPResidueField : CharP (Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (normResidueField_natCast_char_eq_zero G)

lemma norm_embedding_le_one_of_hasIntegralCoeffs {f : G.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact supNorm_le_one_of_hasIntegralCoeffs hf

lemma norm_embedding_algebraMap (c : P) : ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

lemma exists_residue_eq_mul_inv (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (y : Desingularization.NonarchimedeanAnalysis.NormResidueField G.E) :
    ∃ a b : G.O, ‖G.ψ a‖ ≤ 1 ∧ ‖G.ψ b‖ = 1 ∧ y = residue (G.ψ a) * (residue (G.ψ b))⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := exists_residue_eq y
  obtain ⟨a, b, hab⟩ := G.dense z 1 one_pos
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    rw [hb, div_zero, sub_zero] at hab
    rw [(residue_eq_zero_iff hz).2 hab, map_zero, residue_zero, zero_mul]
  obtain ⟨c, hc⟩ := hbig ‖G.ψ b‖ (norm_nonneg _)
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, norm_zero] at hc
    exact hb (norm_eq_zero.1 hc.symm)
  set a' := algebraMap P G.O c⁻¹ * a
  set b' := algebraMap P G.O c⁻¹ * b
  have hq : G.ψ a' / G.ψ b' = G.ψ a / G.ψ b := by
    have hci : G.ψ (algebraMap P G.O c⁻¹) ≠ 0 := by
      intro h
      have h2 := norm_embedding_algebraMap G c⁻¹
      rw [h, norm_zero, norm_inv] at h2
      exact inv_ne_zero (norm_ne_zero_iff.2 hc0) h2.symm
    simp only [a', b', map_mul]
    exact mul_div_mul_left _ _ hci
  have hb' : ‖G.ψ b'‖ = 1 := by
    simp only [b', map_mul, norm_mul, norm_embedding_algebraMap, norm_inv, hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hb)
  have hq1 : ‖G.ψ a' / G.ψ b'‖ ≤ 1 := by
    have e : G.ψ a' / G.ψ b' = z - (z - G.ψ a / G.ψ b) := by rw [hq]; ring
    rw [e, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hz (by rw [norm_neg]; exact hab.le))
  have ha' : ‖G.ψ a'‖ ≤ 1 := by rwa [norm_div, hb', div_one] at hq1
  refine ⟨a', b', ha', hb', ?_⟩
  rw [residue_congr hz hq1 (by rw [hq]; exact hab), div_eq_mul_inv,
    residue_mul ha' (by rw [norm_inv, hb', inv_one]), residue_inv hb']

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
