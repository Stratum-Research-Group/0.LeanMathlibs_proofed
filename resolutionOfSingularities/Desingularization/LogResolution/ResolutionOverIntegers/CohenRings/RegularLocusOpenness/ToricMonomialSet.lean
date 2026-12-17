import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.DivisibilityByPOfTeichmullerGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.ToricEtaleChartsModPow
universe u

open WittVector Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.ToricFormallyEtale

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift

section
variable {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ)

def monomialSet : Set (ToricPolynomialRing (ZMod p) Q c) := {a | (∃ q, a = toricMonomial (ZMod p) Q c q) ∨ ∃ i, a = MvPolynomial.X i}

theorem toricMonomial_zero : toricMonomial (ZMod p) Q c 0 = 1 := by
  have h := (monomialMonoidHom Q c (ZMod p)).map_one
  rw [← ofAdd_zero, monomialMonoidHom_ofAdd] at h
  exact h

theorem toricMonomial_add (q q' : Q) : toricMonomial (ZMod p) Q c (q + q') = toricMonomial (ZMod p) Q c q * toricMonomial (ZMod p) Q c q' := by
  have h := (monomialMonoidHom Q c (ZMod p)).map_mul (Multiplicative.ofAdd q) (Multiplicative.ofAdd q')
  rw [← ofAdd_add, monomialMonoidHom_ofAdd, monomialMonoidHom_ofAdd, monomialMonoidHom_ofAdd] at h
  exact h

theorem closure_monomialSet_eq_top : Subring.closure (monomialSet (p := p) Q c) = ⊤ := by
  rw [eq_top_iff]
  set T := Subring.closure (monomialSet (p := p) Q c)
  have hC : ∀ a : AddMonoidAlgebra (ZMod p) Q, (MvPolynomial.C a : ToricPolynomialRing (ZMod p) Q c) ∈ T := by
    intro a
    induction a using AddMonoidAlgebra.induction_on with
    | of g =>
      exact Subring.subset_closure (Or.inl ⟨g, by rw [AddMonoidAlgebra.of_apply]; rfl⟩)
    | add f g hf hg => rw [MvPolynomial.C_add]; exact T.add_mem hf hg
    | smul z f hf =>
      have hz : z • f = z.val • f := by
        conv_lhs => rw [← ZMod.natCast_zmod_val z]
        exact Nat.cast_smul_eq_nsmul (ZMod p) z.val f
      rw [hz, map_nsmul]
      exact nsmul_mem hf _
  have key : ∀ P : ToricPolynomialRing (ZMod p) Q c, P ∈ T := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => exact hC a
    | add f g hf hg => exact T.add_mem hf hg
    | mul_X f i hf => exact T.mul_mem hf (Subring.subset_closure (Or.inr ⟨i, rfl⟩))
  exact fun P _ => key P
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.TeichmullerLift
