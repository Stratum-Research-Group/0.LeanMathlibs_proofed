import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoordinateChangeIntegrality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
open MvPowerSeries
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra

noncomputable abbrev valuationRing {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) :=
  (NormedField.valuation (K := K')).valuationSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

lemma reduction_map (G0 : MvPolynomial (Fin M) (valuationRing K')) :
    reduction ((MvPolynomial.map (valuationRing K').subtype G0 : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K')
      (MvPolynomial.map (IsLocalRing.residue (valuationRing K')) G0) := fun I =>
  ⟨G0.coeff I, by rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; rfl,
    by rw [MvPolynomial.coeff_map]⟩

lemma reduction_lift {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (residue K')}
    (h : reduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ G0 : MvPolynomial (Fin M) (valuationRing K'), MvPolynomial.map (valuationRing K').subtype G0 = G ∧
      MvPolynomial.map (IsLocalRing.residue (valuationRing K')) G0 = Gb := by
  classical
  choose a ha1 ha2 using h
  have hsupp : ∀ I, a I ≠ 0 → I ∈ G.support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.coeff_coe (R := K'), ← ha1 I]
    intro h0
    apply hI
    exact Subtype.ext h0
  let G0 : MvPolynomial (Fin M) (valuationRing K') := ∑ I ∈ G.support, MvPolynomial.monomial I (a I)
  have hc : ∀ I, G0.coeff I = a I := fun I => by
    simp only [G0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupp I (Ne.symm hne))
  refine ⟨G0, ?_, ?_⟩
  · ext I
    rw [MvPolynomial.coeff_map, hc, ← MvPolynomial.coeff_coe (R := K'), ← ha1 I]
    rfl
  · ext I
    rw [MvPolynomial.coeff_map, hc, ha2]

lemma norm_evalAt_le (hx : ∀ a, ‖x a‖ ≤ 1) (G0 : MvPolynomial (Fin M) (valuationRing K')) :
    ‖evalAtField K' x (MvPolynomial.map (valuationRing K').subtype G0)‖ ≤ 1 := by
  classical
  unfold evalAtField
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i))
  have h := (G0.coeff d).2
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one] at h
  exact h

lemma evalAt_mul (G H : MvPolynomial (Fin M) K') : evalAtField K' x (G * H) = evalAtField K' x G * evalAtField K' x H := by
  unfold evalAtField
  rw [MvPolynomial.eval₂_mul]

lemma evalAt_add (G H : MvPolynomial (Fin M) K') : evalAtField K' x (G + H) = evalAtField K' x G + evalAtField K' x H := by
  unfold evalAtField
  rw [MvPolynomial.eval₂_add]

noncomputable def ideal (hx : ∀ a, ‖x a‖ ≤ 1) : Ideal (MvPolynomial (Fin M) (residue K')) where
  carrier := {Gb | ∃ G : MvPolynomial (Fin M) K', reduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalAtField K' x G‖ < 1}
  zero_mem' := ⟨0, by simpa using reduction_map K' (0 : MvPolynomial (Fin M) (valuationRing K')), by
    simp [evalAtField]⟩
  add_mem' := by
    rintro Gb Hb ⟨G, hG, hG1⟩ ⟨H, hH, hH1⟩
    obtain ⟨G0, rfl, rfl⟩ := reduction_lift K' hG
    obtain ⟨H0, rfl, rfl⟩ := reduction_lift K' hH
    refine ⟨MvPolynomial.map (valuationRing K').subtype (G0 + H0), by
      rw [← map_add]; exact reduction_map K' (G0 + H0), ?_⟩
    rw [map_add, evalAt_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hG1 hH1)
  smul_mem' := by
    rintro Hb Gb ⟨G, hG, hG1⟩
    obtain ⟨G0, rfl, rfl⟩ := reduction_lift K' hG
    obtain ⟨H0, rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := (valuationRing K'))) Hb
    refine ⟨MvPolynomial.map (valuationRing K').subtype (H0 * G0), by
      rw [smul_eq_mul, ← map_mul]; exact reduction_map K' (H0 * G0), ?_⟩
    rw [map_mul, evalAt_mul, norm_mul]
    calc _ ≤ 1 * ‖evalAtField K' x (MvPolynomial.map (valuationRing K').subtype G0)‖ :=
          mul_le_mul_of_nonneg_right (norm_evalAt_le K' x hx H0) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hG1

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BoundedSeriesAlgebra
