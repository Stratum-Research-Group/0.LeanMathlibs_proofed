import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EquivarianceProperty
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding ConjugationProperty EquivarianceProperty FamilyProperty GenericAtIdentity conjugationProperty_of_familyProperty
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def ExistsDynamicalFamily : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∃ F : CompatibleFamily D, F.φ = familyPoint Z true t ∧ F.φi = familyPoint Z false t

def GenericAtIdentityPoint : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)

def IdentityDiskEquivariant : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ h : Ω ≃ₐ[k] Ω, (∀ y, ‖h y‖ = ‖y‖) → (∀ i, h (a i) = a i) → ∀ s, BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) s →
  ∀ P' ∈ D.domain (mapPointByAut Z h (BallDynamics.identityPoint Z)) (fun i => h (s i)), ∃ P'' ∈ D.domain (BallDynamics.identityPoint Z) s, P' = mapPointByAut Z h P''

theorem mapsIdentityDiskToConjugateDisk_of_existsDynamicalFamily (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hF : ExistsDynamicalFamily (X := X) (Y := Y))
    (hGI : GenericAtIdentityPoint (X := X) (Y := Y)) (hEq : IdentityDiskEquivariant (X := X) (Y := Y)) : MapsIdentityDiskToConjugateDisk (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG P hP
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hi, hg, -, -⟩ := id hG
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have h := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)),
      (FF t).map_param]
  have ga' : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm
  have hE : D.E0 (BallDynamics.identityPoint Z) := by
    rw [hE0]
    exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hs := hGI Z D J R₀ A₀ hH
  have hg0 : D.Gen (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hGen]
    exact hs
  obtain ⟨F, hF1, hF2⟩ := hF Z D J R₀ A₀ hH t ht g hG
  have hst := domainStableUnderFamily _ _ D F (BallDynamics.identityPoint Z) _ P hE hg0 hP
  obtain ⟨hpi1, hpi2⟩ := flow_identityPoint_eq_mapPointByAut hP1 hLF Z hGa t g hG
  constructor
  · have hgen : D.Gen (F.φ (BallDynamics.identityPoint Z))
        (fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF1, hpi1, hGen]
      exact isGenericParameter_mapPointByAut Z g hi _ _ hs
    have h1 := hst.1 _ hgen
    rw [hF1, hpi1] at h1
    exact hEq Z D J R₀ A₀ hH g hi ga _ hs _ h1
  · have hgen : D.Gen (F.φi (BallDynamics.identityPoint Z))
        (fun i => g.symm ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF2, hpi2, hGen]
      exact isGenericParameter_mapPointByAut Z g.symm hi' _ _ hs
    have h1 := hst.2 _ hgen
    rw [hF2, hpi2] at h1
    exact hEq Z D J R₀ A₀ hH g.symm hi' ga' _ hs _ h1

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
