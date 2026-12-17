import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.DerivationVanishingOnLogCoords
open MvPolynomial
namespace Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

theorem exists_separating_residue_basis (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) {K : Type u} [Field K] [Algebra k K]
    (z : Subalgebra k K) [IsLocalRing z] (hz : IsPoint z) :
    ∃ (d' : ℕ) (w : Fin d' → z), Desingularization.LogRegularModels.IsResidueTranscendenceBasis z (fun i => (w i : K)) ∧ IsResidueSeparating z (fun i => (w i : K)) ∧
      AlgebraicIndependent k (fun i => IsLocalRing.residue z (w i)) ∧
      Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (fun i => IsLocalRing.residue z (w i))))
        (IsLocalRing.ResidueField z) := by
  obtain ⟨hloc, -, -, -, -, -, hess⟩ := hB.pt hz
  have : IsLocalRing z := hB.loc_iff.mp hloc
  have : Algebra.FiniteType z (IsLocalRing.ResidueField z) :=
    Algebra.FiniteType.of_surjective (Algebra.ofId z _) IsLocalRing.residue_surjective
  have : Algebra.EssFiniteType z (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.of_finiteType _ _
  have : Algebra.EssFiniteType k (IsLocalRing.ResidueField z) := Algebra.EssFiniteType.comp k z _
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField k (IsLocalRing.ResidueField z)
  let w : Fin s.card → (IsLocalRing.ResidueField z) := fun i => (s.equivFin.symm i : (IsLocalRing.ResidueField z))
  have hrange : Set.range w = (s : Set (IsLocalRing.ResidueField z)) := by
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp [w]⟩
  have hw : IsTranscendenceBasis k w := by
    exact IsTranscendenceBasis.comp_equiv s.equivFin.symm hs
  let ρ : z →ₐ[k] (IsLocalRing.ResidueField z) := IsScalarTower.toAlgHom k z (IsLocalRing.ResidueField z)
  have hρ : ∀ x : z, ρ x = IsLocalRing.residue z x := fun x => rfl
  have hres : ∀ {ι : Type} (v : ι → z) (q : MvPolynomial ι k), ρ (aeval v q) = aeval (fun i => ρ (v i)) q :=
    fun v q => by
      have := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := k) v ρ)
      simpa using this
  have hU : ∀ x : z, Desingularization.LogRegularModels.IsUnitIn z (x : K) ↔ ρ x ≠ 0 := fun x => by
    rw [hB.isU_iff, hρ, IsLocalRing.residue_ne_zero_iff_isUnit]
  let L : (IsLocalRing.ResidueField z) → z := Function.surjInv IsLocalRing.residue_surjective
  have hL : ∀ x, ρ (L x) = x := fun x => Function.surjInv_eq IsLocalRing.residue_surjective x
  let W' : Fin s.card → K := fun i => (L (w i) : K)
  have hsep' : ∀ a : (IsLocalRing.ResidueField z), IsSeparable (IntermediateField.adjoin k (Set.range w)) a := by
    rw [hrange]; exact fun a => Algebra.IsSeparable.isSeparable _ a
  have hwL : (fun i => IsLocalRing.residue z (L (w i))) = w := funext fun i => hL (w i)
  refine ⟨s.card, fun i => L (w i), ⟨fun p hp => ?_, fun f hf => ?_⟩, fun f hf => ?_, ?_, ?_⟩
  · have e1 : aeval W' p = ((aeval (fun i => L (w i)) p : z) : K) := aeval_coe_subalgebra z _ p
    rw [e1, hU, hres]
    simp only [hL]
    intro h0
    exact hp ((algebraicIndependent_iff.mp hw.1) p h0)
  · set v : Option (Fin s.card) → z := fun o => Option.elim o ⟨f, hf⟩ (fun i => L (w i))
    have hnot : ¬ AlgebraicIndependent k (fun o : Option (Fin s.card) => o.elim (ρ ⟨f, hf⟩) w) := fun h =>
      (AlgebraicIndependent.option_iff.mp h).2 ((hw.isAlgebraic).isAlgebraic _)
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨q, hq0, hq⟩ := hnot
    refine ⟨q, hq, ?_⟩
    have e1 : aeval (fun o => Option.elim o f W') q = ((aeval v q : z) : K) := by
      rw [← aeval_coe_subalgebra z v q]; congr 2; funext o; cases o <;> rfl
    rw [e1]
    refine ⟨(aeval v q).2, fun h => (hU _).mp h ?_⟩
    rw [hres, ← hq0]; congr 2; funext o; cases o <;> simp [v, hL]
  · set v : Option (Fin s.card) → z := fun o => Option.elim o ⟨f, hf⟩ (fun i => L (w i))
    obtain ⟨q, hq0, hq1⟩ := exists_separable_relation_of_isSeparable w (ρ ⟨f, hf⟩) (hsep' _)
    have hv : (fun i => ρ (v i)) = fun o => Option.elim o (ρ ⟨f, hf⟩) w := by
      funext o; cases o <;> simp [v, hL]
    have e1 : ∀ q' : MvPolynomial (Option (Fin s.card)) k,
        aeval (fun o => Option.elim o f W') q' = ((aeval v q' : z) : K) := fun q' => by
      rw [← aeval_coe_subalgebra z v q']; congr 2; funext o; cases o <;> rfl
    refine ⟨q, ?_, ?_⟩
    · rw [e1]
      refine ⟨(aeval v q).2, fun h => (hU _).mp h ?_⟩
      rw [hres, hv]; exact hq0
    · rw [e1, hU, hres, hv]; exact hq1
  · rw [hwL]; exact hw.1
  · rw [hwL, hrange]; exact hsep

end Desingularization.SemistableReduction.BallFamilies.GoodDescendsFromGenericTranslate
