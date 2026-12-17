import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.TrivialPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.GlobalBlowupProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.AdmissibleIdealProperties
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationFiniteness
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra AddMonoidAlgebra
open Desingularization.SemistableReduction.FiniteNormalization.GlobalBlowup Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra
universe u

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality in
theorem monoidTermAlgebra_isIntegrallyClosed (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : MonoidTermAlgebraIsIntegrallyClosed vk := by
  rintro K _ _ r c d e Q y W ⟨m, t, -, rfl⟩ hli
  have hfg : AddMonoid.FG (Fin r → ℤ) :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  let eG := (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
  have hIC := isIntegrallyClosed_supportedIn (vk := vk) (Fintype.card (CoordIndex r c d)) eG
    (productImage c d ⊤) (productImage_fg ⊤ AddMonoid.FG.fg_top) (mem_productImage_of_nsmul_mem ⊤ fun _ _ _ _ => trivial) (exists_add_mem_productImage ⊤ (by simp))
  have hphi := monomialEval_injective e _ y W hli
  have hth : Function.Injective
      ((embedAlgHom (k := k) (c := c) (d := d) (⊤ : AddSubmonoid (Fin r → ℤ))).restrictScalars vk.integer) :=
    fun a b h => mapDomain_injective (embedExponents_injective ⊤) h
  have : IsDomain (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :=
    Function.Injective.isDomain (monomialEval (k := k) e ⊤ y W).toRingHom hphi
  have e2 : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) ≃ₐ[vk.integer]
      supportedIn (vk := vk) (productImage c d (⊤ : AddSubmonoid (Fin r → ℤ))) :=
    (AlgEquiv.ofInjective _ hth).trans (Subalgebra.equivOfEq _ _ (range_embedAlgHom ⊤))
  have : IsIntegrallyClosed (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :=
    IsIntegrallyClosed.of_equiv e2.symm.toRingEquiv
  have : IsIntegrallyClosedIn (polytopeSubalgebra (vk := vk) c d t)
      (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) := by
    refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, ?_⟩, rfl⟩⟩
    refine Algebra.mem_iInf.2 fun s => (Subalgebra.mem_comap _ _ _).2 ?_
    refine mem_twistedNormUnitBall_of_isIntegral _ (fun a => toLex (eG a)) (toLex.injective.comp eG.injective) ?_ _
      (isIntegral_map_of_le_comap _ _ _ (iInf_le _ s) hx)
    intro a b; simp
  have : IsIntegrallyClosed (polytopeSubalgebra (vk := vk) c d t) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _
      (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)))
  rw [← map_polytopeSubalgebra_monomialEval e t y W]
  exact IsIntegrallyClosed.of_equiv
    ((polytopeSubalgebra (vk := vk) c d t).equivMapOfInjective ((monomialEval (k := k) e ⊤ y W).restrictScalars vk.integer) hphi).toRingEquiv

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart
