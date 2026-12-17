import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.GenericSolutions
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericIdentityPoint
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusForward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusBackward
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericSolutionsDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.TowerOverFieldDefs
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GaussPointsOfRadiusOne.GaussOfRadiusOneFrobenius
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GaussPointsOfRadiusOne.GaussOfRadiusOneSymmetry
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.AdmissibleBaseHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.HenselizationImmediate
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
open IntermediateField
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions hiding GenericSolutionsCorrespond genericSolutionsCorrespond
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions.GaussOfRadiusOne hiding isGaussOfRadiusOne_fst_of_snd isGaussOfRadiusOne_snd_of_fst
open Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions.GaussOfRadiusOne
theorem solutionsGenericIff : SolutionsGenericIff (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t _ht g hG s τ hsys
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : ‖(p : Ω)‖ < 1 := FrobeniusNorm.norm_lt_one_of_normValuation_lt_one hch
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).map_param]
  have hiS : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, AlgEquiv.apply_symm_apply]
  have hself : ∀ f ∈ K, f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun f hf =>
    Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationField.self_subset_henselization (normValuation Ω) (adjoinParams K a) ((le_sup_left : K ≤ adjoinParams K a) hf)
  have hKg : ∀ f ∈ K, g f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun f hf => by
    rw [hg f ((le_sup_left : K ≤ adjoinParams K a) hf)]; exact parameterFamily_aut_mem_henselization (FF t) (hself f hf)
  have hKgs : ∀ f ∈ K, g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a) := fun f hf => by
    rw [symm_eq_parameterFamily_aut_symm (FF t) g hi hg f hf]; exact parameterFamily_aut_symm_mem_henselization (FF t) (hself f hf)
  have gsa : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).2 (ga i).symm
  have gsu : g.symm Y.u = Y.u := (AlgEquiv.symm_apply_eq _).2 hu.symm
  have gsb : ∀ i, g.symm (Z.b i) = Z.b i := fun i => (AlgEquiv.symm_apply_eq _).2 (hb i).symm
  have clg := exists_near_adjoinedField_of_algEquiv Z g hKg ga hu hb
  have clgs := exists_near_adjoinedField_of_algEquiv Z g.symm hKgs gsa gsu gsb
  have h0 : (0 : Ω) ∈ (FamilyConjugation.adjoinedField Z : Set Ω) := (FamilyConjugation.adjoinedField Z).zero_mem
  have hsys' := additiveSystemEval_scaled_add_eq_zero (X := X) (Y := Y) hp.pos t s τ hsys
  have eσ : ∀ i, g.symm (s i) * Y.u = g.symm (s i * Y.u) := fun i => by rw [map_mul, gsu]
  constructor
  · intro hgs
    have h1 : BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      have := isGenericParameter_mapPointByAut Z g.symm hiS _ s hgs; rwa [mapPointByAut_symm_mapPointByAut] at this
    obtain ⟨hG1, hb1⟩ := isGaussOfRadiusOne_of_isGenericParameter Z _ h1
    have hσ : ∀ i, ‖s i * Y.u‖ ≤ 1 := fun i => by have := hb1 i; rwa [eσ, hiS] at this
    have hG1' : IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) (fun i => g.symm (s i * Y.u)) := by
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e] at hG1; exact hG1
    have hG2 : IsGaussOfRadiusOne (FamilyConjugation.adjoinedField Z : Set Ω) (fun i => s i * Y.u) := by
      have := isGaussOfRadiusOne_map_algEquiv h0 (fun i => by rw [hiS]; exact hσ i) hG1' g hi clgs
      simpa using this
    have hθ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledCoeffTableInl X Y t) (scaledCoeffTableInr X Y t) (norm_scaledCoeffTableInl_le_one hGK t) (norm_scaledCoeffTableInr_le_one hGK t)
      (by rw [scaledCoeffTableInr_leading_eq_one, Matrix.det_one, norm_one]) _ _ hσ hsys'
    exact isGenericParameter_of_isGaussOfRadiusOne Z τ (isGaussOfRadiusOne_inr_of_inl hpn hGK Z t _ _ hsys' hσ hθ hG2) hθ
  · intro hτ
    obtain ⟨hG1, hθ⟩ := isGaussOfRadiusOne_of_isGenericParameter Z τ hτ
    have hσ := norm_le_one_of_additiveSystemEval_add_eq_zero p X.D hp.two_le (scaledCoeffTableInr X Y t) (scaledCoeffTableInl X Y t) (norm_scaledCoeffTableInr_le_one hGK t) (norm_scaledCoeffTableInl_le_one hGK t)
      (by rw [scaledCoeffTableInl_leading_eq]; exact norm_det_leadingCoeffMatrix t) _ _ hθ (fun l => by rw [add_comm]; exact hsys' l)
    have hG2 := isGaussOfRadiusOne_inl_of_inr hpn hGK Z t _ _ hsys' hσ hθ hG1
    have hG3 := isGaussOfRadiusOne_map_algEquiv h0 hσ hG2 g.symm hiS (fun z hz ε hε => by simpa using clg z hz ε hε)
    have h4 : BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (fun i => g.symm (s i)) := by
      refine isGenericParameter_of_isGaussOfRadiusOne Z _ ?_ (fun i => by rw [eσ, hiS]; exact hσ i)
      have e : (fun i => g.symm (s i) * Y.u) = fun i => g.symm (s i * Y.u) := funext eσ
      rw [e]; exact hG3
    have := isGenericParameter_mapPointByAut Z g hi _ _ h4
    have e : (fun i => g (g.symm (s i))) = s := funext fun i => by simp
    rwa [e] at this

end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation.BallForm.DynamicalFamily.GenericSolutions
