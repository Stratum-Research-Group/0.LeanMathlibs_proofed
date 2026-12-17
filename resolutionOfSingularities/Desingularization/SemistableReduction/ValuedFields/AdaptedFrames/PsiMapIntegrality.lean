import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DerivationJacobian
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : GlobalFrame p j P)

lemma series_prime : ((p : ℕ) : series j P) = 0 := by
  rw [← map_natCast (C (σ := Fin j) (R := P)), CharP.cast_eq_zero, _root_.map_zero]

lemma eq_prime : ((p : ℕ) : G.E) = 0 := by
  have h : ((p : ℕ) : G.O) = 0 := Subtype.ext (by simp [series_prime])
  rw [← map_natCast G.ψ, h, _root_.map_zero]

instance instCharPExtension : CharP G.E p := (CharP.charP_iff_prime_eq_zero hp.out).2 (eq_prime G)

lemma residue_prime : ((p : ℕ) : residue G.E) = 0 := by
  have h : ((p : ℕ) : (NormedField.valuation (K := G.E)).valuationSubring) = 0 :=
    Subtype.ext (by simp)
  rw [← map_natCast (IsLocalRing.residue _), h, _root_.map_zero]

instance instCharPResidue : CharP (residue G.E) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (residue_prime G)

lemma isIntegral_norm_psi {f : G.O} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (f : series j P)) : ‖G.ψ f‖ ≤ 1 := by
  rw [G.iso]
  exact supNorm_le_of_isIntegral hf

lemma psi_algebraMap (c : P) : ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso, Subalgebra.coe_algebraMap, algebraMap_powerSeries, supNorm_C]

lemma norm_ratio_eq (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (y : residue G.E) :
    ∃ a b : G.O, ‖G.ψ a‖ ≤ 1 ∧ ‖G.ψ b‖ = 1 ∧ y = restrictScalars (G.ψ a) * (restrictScalars (G.ψ b))⁻¹ := by
  obtain ⟨z, hz, rfl⟩ := map_surjective y
  obtain ⟨a, b, hab⟩ := G.dense z 1 one_pos
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, by simp, ?_⟩
    rw [hb, div_zero, sub_zero] at hab
    rw [(residue_eq_zero_iff hz).2 hab, _root_.map_zero, map_zero, zero_mul]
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
      have h2 := psi_algebraMap G c⁻¹
      rw [h, norm_zero, norm_inv] at h2
      exact inv_ne_zero (norm_ne_zero_iff.2 hc0) h2.symm
    simp only [a', b', map_mul]
    exact mul_div_mul_left _ _ hci
  have hb' : ‖G.ψ b'‖ = 1 := by
    simp only [b', map_mul, norm_mul, psi_algebraMap, norm_inv, hc]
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

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
