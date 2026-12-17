import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.ResidueMap
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.TranscendenceDegreeFG

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {Ks : Type u} [Field Ks] [Algebra k Ks]
  (S : Subalgebra vk.integer Ks) [IsLocalRing S] [IsLocalHom (jO κ' S)]

theorem isResidueBasis_and_exists_separating_polynomial [CharZero (IsLocalRing.ResidueField O')] {d : ℕ} (wS : Fin d → S)
    (hind : letI := residueFieldAlgebra κ' S
      AlgebraicIndependent (IsLocalRing.ResidueField O') fun i => IsLocalRing.residue S (wS i))
    (halg : letI := residueFieldAlgebra κ' S
      ∀ z : IsLocalRing.ResidueField S, IsAlgebraic (IntermediateField.adjoin (IsLocalRing.ResidueField O')
        (Set.range fun i => IsLocalRing.residue S (wS i))) z) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsResidueTranscendenceBasis S (fun i => (wS i : Ks)) ∧
    ∀ f ∈ S, ∃ q : MvPolynomial (Option (Fin d)) k, (∀ n, vk (q.coeff n) ≤ 1) ∧
      MvPolynomial.aeval (fun o => Option.elim o f fun i => (wS i : Ks)) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (MvPolynomial.aeval (fun o => Option.elim o f fun i => (wS i : Ks))
        (MvPolynomial.pderiv none q)) := by
  letI := residueFieldAlgebra κ' S
  have hsep : ∀ f ∈ S, ∃ q : MvPolynomial (Option (Fin d)) k, Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk q ∧
      MvPolynomial.aeval (fun o => Option.elim o f fun i => (wS i : Ks)) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (MvPolynomial.aeval (fun o => Option.elim o f fun i => (wS i : Ks))
        (MvPolynomial.pderiv none q)) := by
    intro f hf
    set z := IsLocalRing.residue S ⟨f, hf⟩
    obtain ⟨Qb, hQ0, hQ1⟩ := exists_mvPolynomial_pderiv_ne_zero_of_isAlgebraic (fun i => IsLocalRing.residue S (wS i)) z (halg z)
    obtain ⟨Q', rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Qb
    set w : Option (Fin d) → S := fun o => Option.elim o ⟨f, hf⟩ wS
    have hw : (fun i => ((w i : S) : Ks)) = fun o => Option.elim o f fun i => (wS i : Ks) := by
      funext o; cases o <;> rfl
    have hwr : (fun i => IsLocalRing.residue S (w i)) =
        fun o => Option.elim o z fun i => IsLocalRing.residue S (wS i) := by
      funext o; cases o <;> rfl
    refine ⟨MvPolynomial.map (toK κ') Q', ⟨fun m => ?_, ?_⟩, ?_, ?_⟩
    · rw [MvPolynomial.coeff_map]; exact valuation_toField_le_one κ' _
    · have hne : MvPolynomial.map (IsLocalRing.residue O') Q' ≠ 0 := by
        rintro h
        rw [h, map_zero, map_zero] at hQ1
        exact hQ1 rfl
      obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hne
      rw [MvPolynomial.coeff_map] at hm
      exact ⟨m, by rw [MvPolynomial.coeff_map]; exact valuation_eq_one_of_residue_ne_zero κ' hm⟩
    · rw [← hw, ← coe_eval₂, mem_nonUnits_iff_residue_eq_zero, residue_eval₂, hwr]
      exact hQ0
    · rw [MvPolynomial.pderiv_map, ← hw, ← coe_eval₂, isUnitIn_iff_residue_ne_zero, residue_eval₂, hwr, ← MvPolynomial.pderiv_map]
      exact hQ1
  refine ⟨⟨fun P hP => ?_, fun f hf => ?_⟩, fun f hf => ?_⟩
  · obtain ⟨P', rfl⟩ := exists_lift_of_coeff κ' P hP.1
    rw [← coe_eval₂, isUnitIn_iff_residue_ne_zero, residue_eval₂]
    intro h0
    have := hind.eq_zero_of_aeval_eq_zero _ h0
    obtain ⟨m, hm⟩ := hP.2
    rw [MvPolynomial.coeff_map] at hm
    have h1 := residue_ne_zero_of_valuation_eq_one κ' hm
    rw [← MvPolynomial.coeff_map, this, MvPolynomial.coeff_zero_apply] at h1
    exact h1 rfl
  · obtain ⟨q, hq1, hq2, -⟩ := hsep f hf
    exact ⟨q, hq1, hq2⟩
  · obtain ⟨q, hq1, hq2, hq3⟩ := hsep f hf
    exact ⟨q, hq1.1, hq2, hq3⟩

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
