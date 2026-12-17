import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LevelMonoidAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalChart
open scoped BigOperators NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {Ks : Type u} [Field Ks] {r c d m : ℕ}

theorem map_monomialEval_levelMonoidAlgebra_eq (L : DiscreteSubfieldOver g B) [Algebra L.E Ks] (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → Ksˣ) (y : Fin c → Ks) (W : Fin d → Ks) :
    (levelMonoidAlgebra L c d t).map ((monomialEval (k := L.E) e ⊤ y W).restrictScalars L.valuation.integer) =
      monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L t) y W := by
  have h1 : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoid L t := by
    change ((((1 : L.E) : L.E) : g.Eb), (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
    exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change monomialEval (k := L.E) e ⊤ y W x ∈ _
    rw [monomialEval_apply]
    exact Subalgebra.sum_mem _ fun a _ => smul_monomial_mem_monoidTermAlgebra e _ y W a _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L t x hx a)
  · refine Algebra.adjoin_le ?_
    rintro f ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨single (⟨q.2, trivial⟩, 0) q.1, single_mem_levelMonoidAlgebra L t _ _ hq, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, monomialTerm, laurentMonomial, Algebra.smul_def]
    · refine ⟨single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_levelMonoidAlgebra L t _ _ h1, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
    · refine ⟨single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_levelMonoidAlgebra L t _ _ h1, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
end

end Desingularization.SemistableReduction.LevelIdeals
