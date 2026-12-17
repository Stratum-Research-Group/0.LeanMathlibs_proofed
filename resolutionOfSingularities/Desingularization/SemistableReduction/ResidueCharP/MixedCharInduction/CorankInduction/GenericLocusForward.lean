import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystemGenericLocus
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericSolutionsDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilySolvesProperty GenericAtIdentity
namespace GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilySolvesProperty GenericAtIdentity
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions hiding GenericSolutionsCorrespond PointsNearConjugateExtend exists_isGeneric_locus_of_isBasePoint exists_additiveSystem_solution_near
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_generic_locus_stable_forward (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hSys : AdditiveSystemSolvable p Ω)
    (hGS : SolutionsGenericIff (X := X) (Y := Y)) (hPN : DiskPointsExtendNearAutomorphism (X := X) (Y := Y)) (hGI : GenericAtIdentityPoint (X := X) (Y := Y))
    (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (t : Fin n) (ht : t ∈ J) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtension Z t g) (P : BallDynamics.ChartPoint Z) (hP : D.E0 P) :
    ∃ s t₀, D.Gen (familyPoint Z true t P) s ∧ D.Gen P t₀ ∧ X.Psi t P.1 s t₀ ∧
      ∀ P' ∈ D.domain P t₀, ∃ t', X.Psi t P'.1 s t' ∧ t₀ - t' ∈ D.tiny := by
  obtain ⟨hLev, -, -, -, hE0, -, hGen, -, -, htiny, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : ‖(p : Ω)‖ < 1 := FrobeniusNorm.norm_lt_one_of_normValuation_lt_one hch
  have hPl : P.1 ∈ X.Lev 6 := by
    have := D.E0_lev P hP; rw [hLev] at this; exact this.1
  rw [hE0] at hP
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  obtain ⟨eP, eφ, -⟩ := eq_mapPointByAut_and_familyPoint_eq hP1 hLF Z hGa t g hG P j hj hj1 hj2 hPl
  have hi := hG.1
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  have hg0 : BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  let σs : Fin X.e → Ω := fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)
  have hgσ : BallDynamics.IsGenericParameter Z (mapPointByAut Z g (BallDynamics.identityPoint Z)) σs := isGenericParameter_mapPointByAut Z g hi _ _ hg0
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin X.e → Ω, ∀ l, additiveSystemValue p (X.ψ t l) id σs τ = 0 := by
    obtain ⟨τ, hτ⟩ := hSys X.e X.D (mappedCoeffTableInr X t id)
      (by rw [mappedCoeffTableInr_lengthBound_eq_one t id rfl rfl, Matrix.det_one]; exact one_ne_zero)
      (fun l => -additiveSystemEval p X.D (mappedCoeffTableInl X t id) σs l)
    refine ⟨τ, fun l => ?_⟩
    rw [additiveSystemValue_eq_add_additiveSystemEval t id rfl, hτ l, add_neg_cancel]
  have hgτ : BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) τ := (hGS Z D J R₀ A₀ hH t ht g hG σs τ hτ).1 hgσ
  have hgs : BallDynamics.IsGenericParameter Z (familyPoint Z true t P) (fun i => j (σs i)) := by
    rw [eφ]; exact isGenericParameter_mapPointByAut Z (g.trans j) (fun z => by rw [AlgEquiv.trans_apply, hj, hi]) _ _ hg0
  have hgt : BallDynamics.IsGenericParameter Z P (fun i => j (τ i)) := by rw [eP]; exact isGenericParameter_mapPointByAut Z j hj _ _ hgτ
  have hπ := isCentredPoint_comp_isometry hpt j hj
  have hPe : (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
  have hzero : ∀ l, additiveSystemValue p (X.ψ t l) (fun z => j z) (fun i => j (σs i)) (fun i => j (τ i)) = 0 := by
    intro l
    have := additiveSystemValue_map (p := p) j (X.ψ t l) id σs τ
    rw [hτ l, map_zero] at this
    exact this
  refine ⟨fun i => j (σs i), fun i => j (τ i), by rw [hGen]; exact hgs, by rw [hGen]; exact hgt, ?_, ?_⟩
  · have := (X.psi_def S₂ hRa2 hS₂' _ hπ t (fun i => j (σs i)) (fun i => j (τ i)) (fun z => j z)
      (fun f => rfl)).1 hzero
    rw [hPe] at this; exact this
  · intro P' hP'
    rw [eP] at hP'
    obtain ⟨π', hπ', hcomp, hcl⟩ :=
      hPN Z D J R₀ A₀ hH S₂ hRa2 hS₂' j hj hja _ (by rw [← eP]; exact hgt) P' hP'
    have hmem := additiveSystem_coeff_mem (X := X) t hS₂'
    have hA : ∀ l j' i, ‖mappedCoeffTableInr X t (extendByZero π') l j' i‖ ≤ 1 := fun l j' i => by
      simp only [mappedCoeffTableInr]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact (hπ'.1 _).1
    have hAA : ∀ l j' i, ‖mappedCoeffTableInr X t (extendByZero π') l j' i - mappedCoeffTableInr X t (fun z => j z) l j' i‖ < 1 := fun l j' i => by
      simp only [mappedCoeffTableInr]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact hcl _
    have hBB : ∀ l j' i, ‖mappedCoeffTableInl X t (extendByZero π') l j' i - mappedCoeffTableInl X t (fun z => j z) l j' i‖ < 1 := fun l j' i => by
      simp only [mappedCoeffTableInl]; rw [extendByZero_coe π' ⟨_, hmem l _ i⟩]; exact hcl _
    have hdet : ‖(Matrix.of fun l j' => mappedCoeffTableInr X t (extendByZero π') l j' X.D).det‖ = 1 := by
      rw [mappedCoeffTableInr_lengthBound_eq_one t _ (extendByZero_zero π') (extendByZero_one π'), Matrix.det_one, norm_one]
    have h0 : ∀ l, additiveSystemEval p X.D (mappedCoeffTableInr X t (fun z => j z)) (fun i => j (τ i)) l +
        additiveSystemEval p X.D (mappedCoeffTableInl X t (fun z => j z)) (fun i => j (σs i)) l = 0 := fun l => by
      rw [add_comm, ← additiveSystemValue_eq_add_additiveSystemEval t (fun z => j z) (map_zero j)]; exact hzero l
    obtain ⟨z, hz, hzc⟩ := exists_near_solution_of_perturbed_additiveSystem p X.D hpn hSys _ _ _ _ hA hdet hAA hBB one_lt_inv_distinguishedRadius
      (fun i => j (σs i)) (fun i => j (τ i)) (norm_le_inv_distinguishedRadius_of_isGenericParameter Z _ _ hgs) (norm_le_inv_distinguishedRadius_of_isGenericParameter Z _ _ hgt) h0
    refine ⟨z, ?_, ?_⟩
    · have := (X.psi_def S₂ hRa2 hS₂' π' hπ' t (fun i => j (σs i)) z (extendByZero π') (fun f => extendByZero_coe π' f)).1
        (fun l => by rw [additiveSystemValue_eq_add_additiveSystemEval t (extendByZero π') (extendByZero_zero π'), add_comm]; exact hz l)
      rw [hcomp] at this; exact this
    · rw [htiny]; intro i; exact nnnorm_mul_distinguishedRadius_lt_one _ (hzc i)

end GenericSolutions
end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
