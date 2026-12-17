import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial
universe u

theorem mvPolynomial_isIntegrallyClosed (R : Type*) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (n : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin n) R) := by
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | succ n ih => exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R n).toRingEquiv.symm

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] [FaithfulSMul Λ K] [FaithfulSMul Λ K₁] {M : ℕ}

theorem isNormalAffineChart_adjoinCoords (hB : ChartAxioms Λ) {A : Subalgebra Λ K} (hAc : IsNormalAffineChart A) (w : Fin M → K₁)
    (hw : AlgebraicIndependent K w) (hwadj : IntermediateField.adjoin K (Set.range w) = ⊤) :
    IsNormalAffineChart (adjoinCoords A w) := by
  obtain ⟨_, _, hAic, _⟩ := hB.chart hAc
  have hfrac : ∀ x : K₁, ∃ a ∈ adjoinCoords A w, ∃ b ∈ adjoinCoords A w, b ≠ 0 ∧ x = a / b := by
    have hup : ∀ a ∈ A, algebraMap K K₁ a ∈ adjoinCoords A w := fun a ha =>
      Algebra.subset_adjoin (Or.inl (mem_mapToExtensionField.2 ⟨a, ha, rfl⟩))
    have h1 : (1 : K₁) ∈ adjoinCoords A w := Subalgebra.one_mem _
    let L : IntermediateField K K₁ :=
      { carrier := {x | ∃ a ∈ adjoinCoords A w, ∃ b ∈ adjoinCoords A w, b ≠ 0 ∧ x = a / b}
        mul_mem' := by
          rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
          exact ⟨a * c, mul_mem ha hc, b * d, mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
        one_mem' := ⟨1, h1, 1, h1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
          exact ⟨a * d + b * c, add_mem (mul_mem ha hd) (mul_mem hb hc), b * d, mul_mem hb hd,
            mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
        zero_mem' := ⟨0, zero_mem _, 1, h1, one_ne_zero, by simp⟩
        algebraMap_mem' := by
          intro r
          obtain ⟨a, ha, b, hb, hb0, hr⟩ := hAc.2.1 r
          exact ⟨_, hup a ha, _, hup b hb, (map_ne_zero _).2 hb0, by rw [hr, map_div₀]⟩
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
          by_cases ha0 : a = 0
          · exact ⟨0, zero_mem _, 1, h1, one_ne_zero, by simp [ha0]⟩
          · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩ }
    have hwL : Set.range w ⊆ L := by
      rintro _ ⟨i, rfl⟩
      exact ⟨w i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), 1, h1, one_ne_zero, by simp⟩
    intro x
    have hle : IntermediateField.adjoin K (Set.range w) ≤ L := IntermediateField.adjoin_le_iff.2 hwL
    rw [hwadj] at hle
    exact hle IntermediateField.mem_top
  refine ⟨?_, hfrac, ?_⟩
  · have h1 : adjoinCoords A w = mapToExtensionField (K' := K₁) A ⊔ Algebra.adjoin Λ (Set.range w) := by
      rw [adjoinCoords, Algebra.adjoin_union, Algebra.adjoin_eq]
    rw [h1]
    refine Subalgebra.FG.sup (hAc.1.map _) ?_
    classical
    have h2 : Set.range w = ((Finset.univ.image w : Finset K₁) : Set K₁) := by simp
    rw [h2]
    exact Subalgebra.fg_adjoin_finset _
  · haveI := mvPolynomial_isIntegrallyClosed A M
    have : IsIntegrallyClosed (adjoinCoords A w) := IsIntegrallyClosed.of_equiv (mvPolynomialEquivAdjoin A w hw)
    have : FaithfulSMul (adjoinCoords A w) K₁ :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    have : IsFractionRing (adjoinCoords A w) K₁ := IsFractionRing.of_field _ _ (fun x => by
      obtain ⟨a, ha, b, hb, _, rfl⟩ := hfrac x
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
    intro x hx
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hx
    exact y.2
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick
