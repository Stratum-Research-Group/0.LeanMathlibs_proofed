import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.SemistableReduction.SeriesFamilies.GeneratedByImages
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
open Desingularization.SemistableReduction.BallFamilies

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isAlgebraic_of_unramified (P A0 : Subalgebra k K) (hU : Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion P A0) (hfg : A0.FG)
    (hfrac : ∀ x : K, ∃ a ∈ A0, ∃ b ∈ A0, b ≠ 0 ∧ x = a / b) (t : K) : IsAlgebraic P t := by
  obtain ⟨hPA, hf⟩ := hU
  letI : Algebra P A0 := (Subalgebra.inclusion hPA).toRingHom.toAlgebra
  haveI : Algebra.FormallyUnramified P A0 := hf
  haveI : IsScalarTower P A0 K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FaithfulSMul A0 K :=
    (faithfulSMul_iff_algebraMap_injective A0 K).mpr Subtype.val_injective
  haveI : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective P K).mpr Subtype.val_injective
  haveI : IsFractionRing A0 K := IsFractionRing.of_field A0 K (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  haveI : Algebra.FormallyUnramified A0 K :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors A0)
  haveI : Algebra.FormallyUnramified P K := Algebra.FormallyUnramified.comp P A0 K
  letI := FractionRing.liftAlgebra P K
  haveI : Algebra.FormallyUnramified (FractionRing P) K :=
    Algebra.FormallyUnramified.of_restrictScalars P (FractionRing P) K
  haveI : Algebra.FiniteType k A0 := (Subalgebra.fg_iff_finiteType A0).mp hfg
  haveI : Algebra.EssFiniteType A0 K := Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A0)
  haveI : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A0 K
  haveI : Algebra.EssFiniteType (FractionRing P) K :=
    Algebra.EssFiniteType.of_comp k (FractionRing P) K
  haveI : Algebra.IsSeparable (FractionRing P) K :=
    Algebra.FormallyUnramified.isSeparable (FractionRing P) K
  exact (IsFractionRing.isAlgebraic_iff P (FractionRing P) K).mpr (Algebra.IsAlgebraic.isAlgebraic t)

end Desingularization.WeakFactorization.WallCharts.CharacterAlgebras
