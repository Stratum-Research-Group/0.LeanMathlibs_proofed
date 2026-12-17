import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.FormallyUnramifiedCharts
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem unramifiedOverMonoidAlgebraGood (hPN : SaturatedMonoidAlgebraIsNormal k) (hUE : EtaleOfFormallyUnramifiedOverNormalDomain.{u}) (hCG : LogChartPointHasLogCoord k) : UnramifiedOverMonoidAlgebraGood k := by
  intro K _ _ Λ _ χ Q' a₀ d W A hC hS hAfg hfrac hU
  obtain ⟨r, f, ψ, Q'', hfg, hsat, hgen, hQ', ha2, ha1, hunit⟩ := hS
  have heq := monomialSubalgebra_eq_monoidSubalgebra hC ψ Q' Q'' hQ'
  rw [IsFormallyUnramifiedInclusion, ← heq] at hU
  obtain ⟨h, hU⟩ := hU
  have : IsIntegrallyClosed (monomialSubalgebra (k := k) (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W) :=
    hPN K r f d _ Q'' _ W hfg hsat hgen (monomialsLinearIndependent_charUnitOnBasisFst hC ψ Q'')
  obtain ⟨hch, hE⟩ := isChart_and_isEtaleInclusion_of_formallyUnramified hUE _ A h (monomialSubalgebra_fg _ _ _ _ hfg) hAfg hfrac hU
  have hmono : laurentMonomial (charUnitOnBasisFst hC ψ) (ψ a₀).1 = χ a₀ := by
    rw [laurentMonomial_charUnitOnBasisFst hC]; congr 1; rw [← ha2]; simp
  have hL : IsEtaleLogChart (fun _ => ({χ a₀} : Set K)) A (charUnitOnBasisFst hC ψ) Q'' (charValueOnBasisSnd χ ψ) W (ψ a₀).1 :=
    ⟨hch, hfg, hsat, hgen, ⟨h, hE⟩, monomialsLinearIndependent_charUnitOnBasisFst hC ψ Q'', ha1, hunit, fun R _ => by rw [hmono]⟩
  refine ⟨hch, fun R hR π hπ => ?_⟩
  obtain ⟨C, -⟩ := hCG K _ A r f d _ Q'' _ W _ hL R hR
  obtain ⟨b, hb, hbu, hbr⟩ := C.bdry
  exact ⟨{ C with bdry := ⟨b, hb, hbu, hπ.trans hbr⟩ }⟩

end Desingularization.SemistableReduction.BallFamilies
