import Desingularization.BoundedPowerSeries.ImagesClosure
import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
open MvPowerSeries
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring

noncomputable abbrev valuationSubringOfSubfield {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) :=
  (NormedField.valuation (K := K')).valuationSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {M : ℕ} (x : Fin M → P)

lemma red_map_subtype_map_residue (G0 : MvPolynomial (Fin M) (valuationSubringOfSubfield K')) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((MvPolynomial.map (valuationSubringOfSubfield K').subtype G0 : MvPolynomial (Fin M) K') : MvPowerSeries (Fin M) K')
      (MvPolynomial.map (IsLocalRing.residue (valuationSubringOfSubfield K')) G0) := fun I =>
  ⟨G0.coeff I, by rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; rfl,
    by rw [MvPolynomial.coeff_map]⟩

lemma exists_valuationSubring_lift_of_red {G : MvPolynomial (Fin M) K'} {Gb : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb) :
    ∃ G0 : MvPolynomial (Fin M) (valuationSubringOfSubfield K'), MvPolynomial.map (valuationSubringOfSubfield K').subtype G0 = G ∧
      MvPolynomial.map (IsLocalRing.residue (valuationSubringOfSubfield K')) G0 = Gb := by
  classical
  choose a ha1 ha2 using h
  have hsupp : ∀ I, a I ≠ 0 → I ∈ G.support := fun I hI => by
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.coeff_coe (R := K'), ← ha1 I]
    intro h0
    apply hI
    exact Subtype.ext h0
  let G0 : MvPolynomial (Fin M) (valuationSubringOfSubfield K') := ∑ I ∈ G.support, MvPolynomial.monomial I (a I)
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

lemma norm_evalCoeffField_map_subtype_le_one (hx : ∀ a, ‖x a‖ ≤ 1) (G0 : MvPolynomial (Fin M) (valuationSubringOfSubfield K')) :
    ‖evalCoeffField K' x (MvPolynomial.map (valuationSubringOfSubfield K').subtype G0)‖ ≤ 1 := by
  classical
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx i))
  have := (G0.coeff d).2
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one] at this
  exact this

lemma evalCoeffField_mul (G H : MvPolynomial (Fin M) K') : evalCoeffField K' x (G * H) = evalCoeffField K' x G * evalCoeffField K' x H := by
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_mul]

lemma evalCoeffField_add (G H : MvPolynomial (Fin M) K') : evalCoeffField K' x (G + H) = evalCoeffField K' x G + evalCoeffField K' x H := by
  unfold evalCoeffField
  rw [MvPolynomial.eval₂_add]

noncomputable def smallReductionIdeal (hx : ∀ a, ‖x a‖ ≤ 1) : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) where
  carrier := {Gb | ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧ ‖evalCoeffField K' x G‖ < 1}
  zero_mem' := ⟨0, by simpa using red_map_subtype_map_residue K' (0 : MvPolynomial (Fin M) (valuationSubringOfSubfield K')), by
    simp [evalCoeffField]⟩
  add_mem' := by
    rintro Gb Hb ⟨G, hG, hG1⟩ ⟨H, hH, hH1⟩
    obtain ⟨G0, rfl, rfl⟩ := exists_valuationSubring_lift_of_red K' hG
    obtain ⟨H0, rfl, rfl⟩ := exists_valuationSubring_lift_of_red K' hH
    refine ⟨MvPolynomial.map (valuationSubringOfSubfield K').subtype (G0 + H0), by
      rw [← map_add]; exact red_map_subtype_map_residue K' (G0 + H0), ?_⟩
    rw [map_add, evalCoeffField_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hG1 hH1)
  smul_mem' := by
    rintro Hb Gb ⟨G, hG, hG1⟩
    obtain ⟨G0, rfl, rfl⟩ := exists_valuationSubring_lift_of_red K' hG
    obtain ⟨H0, rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective (R := (valuationSubringOfSubfield K'))) Hb
    refine ⟨MvPolynomial.map (valuationSubringOfSubfield K').subtype (H0 * G0), by
      rw [smul_eq_mul, ← map_mul]; exact red_map_subtype_map_residue K' (H0 * G0), ?_⟩
    rw [map_mul, evalCoeffField_mul, norm_mul]
    calc _ ≤ 1 * ‖evalCoeffField K' x (MvPolynomial.map (valuationSubringOfSubfield K').subtype G0)‖ :=
          mul_le_mul_of_nonneg_right (norm_evalCoeffField_map_subtype_le_one K' x hx H0) (norm_nonneg _)
      _ < 1 := by rw [one_mul]; exact hG1

end
end Desingularization.SemistableReduction.AnalyticFrames.SubstTaylorSubring
