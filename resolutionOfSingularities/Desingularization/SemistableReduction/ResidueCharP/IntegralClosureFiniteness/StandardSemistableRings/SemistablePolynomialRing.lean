import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.IntegralClosureFiniteness
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.StandardSemistableRings.IntegrallyClosedPolynomialRings
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem bijective_algebraMap_standardSemistableRing_zero (O : Type u) [CommRing O] (π : O) :
    Function.Bijective (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π)) := by
  constructor
  · let ev : MvPolynomial (Fin (0 + 1)) O →+* O := MvPolynomial.eval (fun _ => π)
    have hI : ∀ a ∈ Ideal.span {((∏ i : Fin (0 + 1),
        (MvPolynomial.X i : MvPolynomial (Fin (0 + 1)) O)) - MvPolynomial.C π)}, ev a = 0 := by
      intro a ha
      have hle : Ideal.span {((∏ i : Fin (0 + 1),
          (MvPolynomial.X i : MvPolynomial (Fin (0 + 1)) O)) - MvPolynomial.C π)} ≤ RingHom.ker ev := by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        simp [ev, RingHom.mem_ker]
      exact hle ha
    have hl : Function.LeftInverse (Ideal.Quotient.lift _ ev hI)
        (algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π)) := by
      intro a
      have h : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) a = Ideal.Quotient.mk _ (MvPolynomial.C a) := rfl
      rw [h, Ideal.Quotient.lift_mk]
      simp [ev]
    exact hl.injective
  · intro x
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction q using MvPolynomial.induction_on with
    | C a => exact ⟨a, rfl⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, map_add, ha, hb]⟩
    | mul_X p i hp =>
      obtain ⟨a, ha⟩ := hp
      refine ⟨a * π, ?_⟩
      rw [map_mul, map_mul, ha]
      congr 1
      have h : algebraMap O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) π = Ideal.Quotient.mk _ (MvPolynomial.C π) := rfl
      rw [h, eq_comm, Ideal.Quotient.eq]
      apply Ideal.subset_span
      have hi : i = 0 := Fin.ext (by omega)
      simp [hi]

theorem isDomain_standardSemistableRing_zero (O : Type u) [CommRing O] [IsDomain O] (π : O) :
    IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) :=
  (RingEquiv.ofBijective _ (bijective_algebraMap_standardSemistableRing_zero O π)).symm.toMulEquiv.isDomain O

theorem isIntegrallyClosed_standardSemistableRing_zero (O : Type u) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (π : O) :
    IsIntegrallyClosed (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O 0 π) :=
  IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective _ (bijective_algebraMap_standardSemistableRing_zero O π))

theorem isDomain_semistablePolynomialRing (O : Type u) [CommRing O] [IsDomain O] (n : ℕ) (π : O) :
    IsDomain (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O 0 0 n π) :=
  have := isDomain_standardSemistableRing_zero O π
  inferInstance

theorem isIntegrallyClosed_semistablePolynomialRing (O : Type u) [CommRing O] [IsDomain O] [IsIntegrallyClosed O] (n : ℕ) (π : O) :
    IsIntegrallyClosed (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O 0 0 n π) :=
  have := isDomain_standardSemistableRing_zero O π
  have := isIntegrallyClosed_standardSemistableRing_zero O π
  isIntegrallyClosed_mvPolynomial _ _

theorem finiteType_semistablePolynomialRing (O : Type u) [CommRing O] (r c s : ℕ) (π : O) :
    Algebra.FiniteType O (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing O r c s π) :=
  have : Algebra.FiniteType O (Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) := inferInstance
  Algebra.FiniteType.trans (S := Desingularization.SemistableReduction.PositiveCharUniformization.StandardSemistableRing O r π) inferInstance inferInstance

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
