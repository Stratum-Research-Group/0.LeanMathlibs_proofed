import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonoidAlgebraEtaleCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GoodChartOverMonoidAlgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodChartOfUnramifiedOverMonomial
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem monomialChartsHaveLogCoordinatesOverInteger (hPN : MonoidTermAlgebraIsIntegrallyClosed vk) (hUE : EtaleOfFormallyUnramifiedInjective vk) (hCG : PointsOfLogChartGood vk) (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) : UnramifiedOverMonoidAlgebraIsGoodChart vk := by
  intro K _ _ Λ _ χ Q' a₀ d W A hC hS hAfg hfrac hU
  obtain ⟨r, f, m, ψ, t, κ, hm, hQ', ha2, ha1, hunit⟩ := hS
  have heq := monoidTermAlgebra_eq_monomialSubalgebra hC ψ t κ Q' hQ'
  rw [IsUnramifiedOver, ← heq] at hU
  obtain ⟨h, hU⟩ := hU
  have hOM : IsPolytopeMonoid vk (polytopeMonoid vk t) := ⟨m, t, fun h0 => absurd h0 hm.ne', rfl⟩
  have hLI := logMonomialsLinearIndependent_of_isIndependentCharacterSystem hC ψ κ (polytopeMonoid vk t)
  have : IsIntegrallyClosed (monoidTermAlgebra (vk := vk) (charBasisUnit hC ψ) (polytopeMonoid vk t) (freeCoordinate χ ψ κ) W) :=
    hPN K r f d _ _ _ W hOM hLI
  obtain ⟨hch, hE⟩ := isAffineChart_and_isEtaleInclusion_of_formallyUnramified hUE _ A h (monoidTermAlgebra_fg hM1 _ hOM _ _) hAfg hfrac hU
  have hκ0 : ∀ z : Λ, (ψ z).2 = 0 → ((∏ j, κ j ^ (ψ z).2 j : kˣ) : k) = 1 := fun z hz => by rw [hz]; simp
  have hterm : monomialTerm (charBasisUnit hC ψ) (a₀.1, (ψ a₀.2).1) = term χ a₀ := by
    rw [monomialTerm_charBasisUnit hC]
    show algebraMap k K a₀.1 * χ (ψ.symm ((ψ a₀.2).1, 0)) = algebraMap k K a₀.1 * χ a₀.2
    rw [← ha2]; simp
  have ha₀ := (hQ' a₀).1 ha1
  have ha₀Q : ((a₀.1, (ψ a₀.2).1) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := by
    have h2 := ha₀.2.1
    rwa [hκ0 _ ha2, mul_one] at h2
  have hord : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → ∃ n : ℕ, (a₀.1 ^ n / q.1, n • (ψ a₀.2).1 - q.2) ∈ polytopeMonoid vk t := by
    intro q hq hq0
    have hx : ((q.1, ψ.symm (q.2, 0)) : k × Λ) ∈ Q' := (hQ' _).2 ⟨hq0, by simpa using hq, fun j => by simp⟩
    obtain ⟨n, hn⟩ := hunit _ hx (by simp)
    refine ⟨n, ?_⟩
    have h2 := ((hQ' _).1 hn).2.1
    have h3 : (ψ (n • a₀.2 - ψ.symm (q.2, 0))).2 = 0 := by
      rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply]
      show n • (ψ a₀.2).2 - (0 : Fin f → ℤ) = 0
      rw [ha2, smul_zero, sub_zero]
    have h4 : (ψ (n • a₀.2 - ψ.symm (q.2, 0))).1 = n • (ψ a₀.2).1 - q.2 := by
      rw [map_sub, map_nsmul, AddEquiv.apply_symm_apply]
      rfl
    have h5 : ((a₀.1 ^ n / q.1 * ((∏ j, κ j ^ (ψ (n • a₀.2 - ψ.symm (q.2, 0))).2 j : kˣ) : k),
        (ψ (n • a₀.2 - ψ.symm (q.2, 0))).1) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := h2
    rwa [hκ0 _ h3, mul_one, h4] at h5
  have hL : IsLogChart (fun _ => ({term χ a₀} : Set K)) A (charBasisUnit hC ψ) (polytopeMonoid vk t) (freeCoordinate χ ψ κ) W (a₀.1, (ψ a₀.2).1) :=
    ⟨hch, hOM, ⟨h, hE⟩, hLI, ha₀Q, ha₀.1, hord, fun R _ => by rw [hterm]⟩
  refine ⟨hch, fun R hR π hπ => ?_⟩
  obtain ⟨C, -⟩ := hCG K _ A r f d _ _ _ W _ hL R hR
  obtain ⟨b, hb, hbu, hbr⟩ := C.bdry
  exact ⟨{ C with bdry := ⟨b, hb, hbu, hπ.trans hbr⟩ }⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
