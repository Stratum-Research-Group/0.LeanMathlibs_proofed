import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointSymmGenericLocus
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PerturbedAdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.GenericLocusForward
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions hiding GenericSolutionsCorrespond PointsNearConjugateExtend exists_isGeneric_locus_familyPoint_symm_of_isBasePoint exists_additiveSystem_solution_near
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem exists_generic_locus_stable_backward (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hSys : AdditiveSystemSolvable p Ω)
    (hGS : SolutionsGenericIff (X := X) (Y := Y)) (hPN : DiskPointsExtendNearAutomorphism (X := X) (Y := Y)) (hGI : GenericAtIdentityPoint (X := X) (Y := Y))
    (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (t : Fin n) (ht : t ∈ J) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtension Z t g) (Q : BallDynamics.ChartPoint Z) (hQ : D.E0 Q) :
    ∃ s₀ t', D.Gen Q s₀ ∧ D.Gen (familyPoint Z false t Q) t' ∧ X.Psi t (familyPoint Z false t Q).1 s₀ t' ∧
      ∀ Q' ∈ D.domain Q s₀, ∃ s, X.Psi t (familyPoint Z false t Q').1 s t' ∧ s₀ - s ∈ D.tiny := by
  obtain ⟨hLev, -, -, -, hE0, -, hGen, -, -, htiny, -, -, -, -, hGa, hp, hch, -⟩ := id hH
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : ‖(p : Ω)‖ < 1 := FrobeniusNorm.norm_lt_one_of_normValuation_lt_one hch
  have hQl : Q.1 ∈ X.Lev 6 := by
    have := D.E0_lev Q hQ; rw [hLev] at this; exact this.1
  rw [hE0] at hQ
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hQ
  obtain ⟨eQ, -, eφ⟩ := eq_mapPointByAut_and_familyPoint_eq hP1 hLF Z hGa t g hG Q j hj hj1 hj2 hQl
  have hi := hG.1
  have hg := hG.2.1
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  have hg0 : BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := hGI Z D J R₀ A₀ hH
  let τ' : Fin X.e → Ω := (Y.s' / fun _ => Y.u : Fin X.e → Ω)
  have hM : ‖(Matrix.of fun l j' => mappedCoeffTableInl X t id l j' X.D).det‖ = 1 := (X.ψ_lead t).2
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin X.e → Ω, ∀ l, additiveSystemValue p (X.ψ t l) id σ τ' = 0 := by
    obtain ⟨σ, hσ⟩ := hSys X.e X.D (mappedCoeffTableInl X t id)
      (by intro h; rw [h, norm_zero] at hM; exact zero_ne_one hM) (fun l => -additiveSystemEval p X.D (mappedCoeffTableInr X t id) τ' l)
    exact ⟨σ, fun l => (additiveSystemValue_eq_add_additiveSystemEval t id rfl σ τ' l).trans (by rw [hσ l, neg_add_cancel])⟩
  have hgσ : BallDynamics.IsGenericParameter Z (mapPointByAut Z g (BallDynamics.identityPoint Z)) σ := (hGS Z D J R₀ A₀ hH t ht g hG σ τ' hσ).2 hg0
  let s₀ : Fin X.e → Ω := fun i => (g.symm.trans j) (σ i)
  let t' : Fin X.e → Ω := fun i => (g.symm.trans j) (τ' i)
  have hgs : BallDynamics.IsGenericParameter Z Q s₀ := by
    have h1 := isGenericParameter_mapPointByAut Z g.symm hi' _ _ hgσ
    rw [mapPointByAut_symm_mapPointByAut] at h1
    rw [eQ]; exact isGenericParameter_mapPointByAut Z j hj _ _ h1
  have hgt : BallDynamics.IsGenericParameter Z (familyPoint Z false t Q) t' := by
    rw [eφ]; exact isGenericParameter_mapPointByAut Z (g.symm.trans j) (fun z => by rw [AlgEquiv.trans_apply, hj, hi']) _ _ hg0
  have hmem1 : ∀ l j' i, (X.ψ t l j').coeff i ∈ adjoinParams K a := fun l j' i => mem_adjoinParams_of_mem_productChartRing X.C₂ _ (X.ψ_mem t l j' i).1
  have hagree := symm_apply_eq_aut_symm_of_mem_adjoinParams t g hi hg
  have hmem2 : ∀ l j' i, (FF t).g.symm ((X.ψ t l j').coeff i) ∈ S₂ := fun l j' i => by
    rw [← SetLike.mem_coe, hS₂']; exact (X.ψ_mem t l j' i).2
  let c₀ : Ω → Ω := fun z => j ((FF t).g.symm z)
  have hc₀ : c₀ 0 = 0 := by show j ((FF t).g.symm 0) = 0; rw [map_zero, map_zero]
  have hzero : ∀ l, additiveSystemValue p (X.ψ t l) c₀ s₀ t' = 0 := by
    intro l
    have e1 : additiveSystemValue p (X.ψ t l) c₀ s₀ t' =
        additiveSystemValue p (X.ψ t l) (fun z => (g.symm.trans j) (id z)) s₀ t' :=
      additiveSystemValue_congr _ _ _ (fun j' i => by
        exact congrArg j (hagree _ (hmem1 l j' i)).symm) _ _
    rw [e1]
    exact (additiveSystemValue_map (p := p) (g.symm.trans j) (X.ψ t l) id σ τ').trans (by rw [hσ l, map_zero])
  have hπ := isCentredPoint_comp_isometry hpt j hj
  have hPe : (((j : Ω →ₐ[k] Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp S₂.val).comp (Subalgebra.inclusion hRa2) = Q.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgHom.restrictScalars_apply, AlgEquiv.coe_toAlgHom]
  refine ⟨s₀, t', by rw [hGen]; exact hgs, by rw [hGen]; exact hgt, ?_, ?_⟩
  · have := (X.psi_def S₂ hRa2 hS₂' _ hπ t s₀ t' (fun z => j z) (fun f => rfl)).2 hzero
    rw [hPe] at this; exact this
  · intro Q' hQ'
    rw [eQ] at hQ'
    obtain ⟨π', hπ', hcomp, hcl⟩ :=
      hPN Z D J R₀ A₀ hH S₂ hRa2 hS₂' j hj hja s₀ (by rw [← eQ]; exact hgs) Q' hQ'
    let c₁ : Ω → Ω := fun z => extendByZero π' ((FF t).g.symm z)
    have hc₁ : c₁ 0 = 0 := by show extendByZero π' ((FF t).g.symm 0) = 0; rw [map_zero, extendByZero_zero]
    have hA : ∀ l j' i, ‖mappedCoeffTableInl X t c₁ l j' i‖ ≤ 1 := fun l j' i => by
      show ‖extendByZero π' _‖ ≤ 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact (hπ'.1 _).1
    have hAA : ∀ l j' i, ‖mappedCoeffTableInl X t c₁ l j' i - mappedCoeffTableInl X t c₀ l j' i‖ < 1 := fun l j' i => by
      show ‖extendByZero π' _ - j _‖ < 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact hcl _
    have hBB : ∀ l j' i, ‖mappedCoeffTableInr X t c₁ l j' i - mappedCoeffTableInr X t c₀ l j' i‖ < 1 := fun l j' i => by
      show ‖extendByZero π' _ - j _‖ < 1
      rw [extendByZero_coe π' ⟨_, hmem2 l _ i⟩]; exact hcl _
    have hdet : ‖(Matrix.of fun l j' => mappedCoeffTableInl X t c₁ l j' X.D).det‖ = 1 := by
      let M0 : Matrix (Fin X.e) (Fin X.e) Ω := Matrix.of fun l j' => (X.ψ t l (Sum.inl j')).coeff X.D
      let Ms : Matrix (Fin X.e) (Fin X.e) S₂ := Matrix.of fun l j' => ⟨(FF t).g.symm (M0 l j'), hmem2 l _ X.D⟩
      have e1 : (Matrix.of fun l j' => mappedCoeffTableInl X t c₁ l j' X.D) = (π' : S₂ →+* Ω).mapMatrix Ms := by
        ext l j'
        show extendByZero π' ((FF t).g.symm (M0 l j')) = π' (Ms l j')
        exact extendByZero_coe π' (Ms l j')
      have e2 : ((Ms.det : S₂) : Ω) = (FF t).g.symm M0.det := by
        have h1 := RingHom.map_det (S₂.val : S₂ →+* Ω) Ms
        have h2 := RingHom.map_det ((FF t).g.symm : Ω →+* Ω) M0
        have h2' : (FF t).g.symm M0.det = (((FF t).g.symm : Ω →+* Ω).mapMatrix M0).det := h2
        rw [show ((Ms.det : S₂) : Ω) = (S₂.val : S₂ →+* Ω) Ms.det from rfl, h1, h2']
        congr 1
      have hiso : ‖(FF t).g.symm M0.det‖ = ‖M0.det‖ := by
        have := (FF t).iso ((FF t).g.symm M0.det); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
      rw [e1, ← RingHom.map_det]
      exact norm_apply_eq_one_of_isCentredPoint hπ' (inv_mem_localHenselization_of_norm_eq_one hP1 hLF hGK S₂ hS₂') Ms.det (by rw [e2, hiso]; exact (X.ψ_lead t).2)
    have h₀ : ∀ l, additiveSystemEval p X.D (mappedCoeffTableInl X t c₀) s₀ l + additiveSystemEval p X.D (mappedCoeffTableInr X t c₀) t' l = 0 := fun l =>
      (additiveSystemValue_eq_add_additiveSystemEval t c₀ hc₀ s₀ t' l).symm.trans (hzero l)
    obtain ⟨s, hs, hsc⟩ := exists_near_solution_of_perturbed_additiveSystem p X.D hpn hSys _ _ _ _ hA hdet hAA hBB one_lt_inv_distinguishedRadius t' s₀
      (norm_le_inv_distinguishedRadius_of_isGenericParameter Z _ _ hgt) (norm_le_inv_distinguishedRadius_of_isGenericParameter Z _ _ hgs) h₀
    refine ⟨s, ?_, ?_⟩
    · have := (X.psi_def S₂ hRa2 hS₂' π' hπ' t s t' (extendByZero π') (fun f => extendByZero_coe π' f)).2
        (fun l => (additiveSystemValue_eq_add_additiveSystemEval t c₁ hc₁ s t' l).trans (hs l))
      rw [hcomp] at this; exact this
    · rw [htiny]; intro i; exact nnnorm_mul_distinguishedRadius_lt_one _ (hsc i)

end GenericSolutions
end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
