import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TranscendenceBasisSubsets
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersSeparable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open MvPolynomial
universe u

theorem trdeg_fractionRing_mvPolynomial (k : Type u) [Field k] (σ : Type) [Fintype σ] :
    Algebra.trdeg k (FractionRing (MvPolynomial σ k)) = Nat.card σ := by
  have e1 := trdeg_add_eq k (MvPolynomial σ k) (A := FractionRing (MvPolynomial σ k))
  have e2 : Algebra.trdeg (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) = 0 := by
    have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial σ k)) (nonZeroDivisors (MvPolynomial σ k))
    exact trdeg_eq_zero
  rw [← e1, e2, add_zero, MvPolynomial.trdeg_of_isDomain, ← Nat.cast_card, Cardinal.lift_natCast]

theorem existsJacobianParametersAtPrime_of_dimensionFormula (k : Type u) [Field k] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hD : (DimensionFormulaFiniteType (k := k))) : JacobianParameters.ExistsJacobianParametersAtPrime k := by
  intro σ _ _ q hq
  let L := FractionRing (MvPolynomial σ k ⧸ q)
  let φ : MvPolynomial σ k →ₐ[k] L :=
    (IsScalarTower.toAlgHom k (MvPolynomial σ k ⧸ q) L).comp (Ideal.Quotient.mkₐ k q)
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := by
    intro x
    change algebraMap (MvPolynomial σ k ⧸ q) L (Ideal.Quotient.mk q x) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial σ k ⧸ q) L),
      Ideal.Quotient.eq_zero_iff_mem]
  let a : σ → L := fun s => φ (X s)
  have hφa : ∀ r, φ r ∈ Algebra.adjoin k (Set.range a) := by
    intro r
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨r, (congrArg (fun F => F r) (MvPolynomial.aeval_unique φ)).symm⟩
  have ha : IntermediateField.adjoin k (Set.range a) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k ⧸ q) x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact IntermediateField.mem_adjoin_iff_div.2 ⟨φ r, hφa r, φ s, hφa s, rfl⟩
  obtain ⟨S, hS, hsep⟩ := CotangentSpaceRank.exists_separating_isTranscendenceBasis_subset a ha
  have : DecidablePred (fun x => x ∉ S) := Classical.decPred _
  let eC := Finite.equivFin {x // x ∉ S}
  let eD := Finite.equivFin {x // ¬ x ∉ S}
  let h : σ ≃ Fin (Nat.card {x // x ∉ S}) ⊕ Fin (Nat.card {x // ¬ x ∉ S}) :=
    (Equiv.sumCompl (fun x => x ∉ S)).symm.trans (Equiv.sumCongr eC eD)
  have hhD : ∀ j, h.symm (Sum.inr j) = (eD.symm j : σ) := fun j => by
    simp [h, Equiv.sumCompl]
  have hrange : Set.range (fun j => φ (X (h.symm (Sum.inr j)))) = a '' S := by
    ext x; constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, not_not.1 (eD.symm j).2, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨eD ⟨s, not_not.2 hs⟩, ?_⟩
      simp only [hhD, Equiv.symm_apply_apply]; rfl
  have hb : AlgebraicIndependent k (fun j => φ (X (h.symm (Sum.inr j)))) := by
    have e : Function.Injective (fun j => (⟨(eD.symm j : σ), not_not.1 (eD.symm j).2⟩ : S)) := by
      intro i j hij
      exact eD.symm.injective (Subtype.ext (by simpa using congrArg Subtype.val hij))
    have hbf : (fun j => φ (X (h.symm (Sum.inr j)))) =
        (fun j : S => a j) ∘ (fun j => (⟨(eD.symm j : σ), not_not.1 (eD.symm j).2⟩ : S)) := by
      funext j; simp only [Function.comp_apply, hhD]; rfl
    rw [hbf]; exact hS.1.comp _ e
  have hsep' : ∀ x : L, IsSeparable (IntermediateField.adjoin k
      (Set.range (fun j => φ (X (h.symm (Sum.inr j)))))) x := by
    rw [hrange]; exact fun x => Algebra.IsSeparable.isSeparable _ x
  obtain ⟨h', d', hh', hd', hsum⟩ := hD (MvPolynomial σ k) (Nat.card σ) (trdeg_fractionRing_mvPolynomial k σ) q hq
  have hdd : d' = Nat.card {x // ¬ x ∉ S} := by
    have e := hS.lift_cardinalMk_eq_trdeg
    rw [hd', Cardinal.lift_natCast] at e
    have e2 := congrArg Cardinal.toNat e
    rw [Cardinal.toNat_lift, Cardinal.toNat_natCast] at e2
    rw [← e2, Nat.card_congr (Equiv.subtypeEquivRight fun x => not_not (a := x ∈ S))]
    rfl
  have hcard : Nat.card σ = Nat.card {x // x ∉ S} + Nat.card {x // ¬ x ∉ S} := by
    rw [Nat.card_congr (Equiv.sumCompl (fun x => x ∉ S)).symm, Nat.card_sum]
  have hht : q.height = Nat.card {x // x ∉ S} := by
    rw [hh']; congr 1; omega
  obtain ⟨y'', W'', p1, p2, p3, p4, p5⟩ := CotangentSpaceRank.exists_jacobianParameters_of_isSeparable q h φ hφ hb hsep' hht
  exact ⟨_, _, y'', W'', h, p1, p2, p3, p4, p5⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
