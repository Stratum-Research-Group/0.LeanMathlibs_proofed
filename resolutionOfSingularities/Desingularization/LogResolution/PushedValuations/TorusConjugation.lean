import Desingularization.LogResolution.PushedValuations.PushedParameterConditions
import Desingularization.LogResolution.StableChartRefinement.IsometricExtension
import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussTupleAppend
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.IsometryImage
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleCorank
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleAppend
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTuple
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
namespace Conjugation
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {L : IntermediateField k Ω} {M : ℕ} {b : Fin M → Ω}

noncomputable def conjByAlgEquiv (τ : AutomorphismFamily κg L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M)) (hκL : ∀ c ∈ κg, c ∈ L)
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) : AutomorphismFamily κg L b where
  g := j.symm.trans (τ.g.trans j)
  iso z := by
    change ‖j (τ.g (j.symm z))‖ = ‖z‖
    rw [hj, τ.iso, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.norm_symm_apply_eq_of_norm_apply_eq hj]
  apply_param_eq i := by
    change j (τ.g (j.symm (b i))) = b i
    have h1 : j.symm (b i) = b (σ.symm i) := by
      rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply]
    rw [h1, τ.apply_param_eq, hjb, Equiv.apply_symm_apply]
  hens_eq := by
    have hM : ∀ f ∈ adjoinTuple L b, j f ∈ adjoinTuple L b := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.map_mem_adjoinTuple_of_fixes_of_permutes j σ hjL hjb
    have hM' : ∀ f ∈ adjoinTuple L b, j.symm f ∈ adjoinTuple L b :=
      Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.map_mem_adjoinTuple_of_fixes_of_permutes j.symm σ.symm (fun f hf => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hjL f hf))
        (fun i => by rw [AlgEquiv.symm_apply_eq, hjb, Equiv.apply_symm_apply])
    have hκ : ∀ c ∈ κg, c ∈ adjoinTuple L b → j c = c := fun c hc _ => hjL c (hκL c hc)
    have hκ' : ∀ c ∈ κg, c ∈ adjoinTuple L b → j.symm c = c := fun c hc _ =>
      Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hjL c (hκL c hc))
    have e1 := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algEquiv_image_eq_of_isometry (w := normValuation Ω) j hj hκ hM hM'
    have e2 := Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algEquiv_image_eq_of_isometry (w := normValuation Ω) j.symm (Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.norm_symm_apply_eq_of_norm_apply_eq hj) hκ' hM'
      (by simpa using hM)
    change (⇑j ∘ ⇑τ.g ∘ ⇑j.symm) '' _ = _
    rw [Set.image_comp, Set.image_comp, e2, τ.hens_eq, e1]
  linked := by
    obtain ⟨ρ, hρ, h⟩ := τ.linked
    refine ⟨ρ, hρ, fun c hc => ?_⟩
    change ‖j (τ.g (j.symm c)) - c‖ ≤ ρ
    have hc' : j c = c := hjL c (hκL c hc)
    rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self hc']
    calc ‖j (τ.g c) - c‖ = ‖j (τ.g c - c)‖ := by rw [map_sub, hc']
      _ = ‖τ.g c - c‖ := hj _
      _ ≤ ρ := h c hc

theorem conjByAlgEquiv_toAlgEquiv_apply (τ : AutomorphismFamily κg L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M)) (hκL : ∀ c ∈ κg, c ∈ L)
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (z : Ω) :
    (conjByAlgEquiv τ j hj σ hκL hjL hjb).g z = j (τ.g (j.symm z)) := rfl

theorem movesTo_of_conjByAlgEquiv_movesTo (τ : AutomorphismFamily κg L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M)) (hκL : ∀ c ∈ κg, c ∈ L)
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (a' : Fin M → Ω) (Q Q' : L →ₐ[k] Ω)
    (h : (conjByAlgEquiv τ j hj σ hκL hjL hjb).MovesTo true a' Q Q') : τ.MovesTo true (a' ∘ σ) Q Q' := by
  obtain ⟨j₁, hj₁, hQ, ha, hQ'⟩ := h
  refine ⟨j.trans j₁, fun z => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · change ‖j₁ (j z)‖ = ‖z‖
    rw [hj₁, hj]
  · change j₁ (j f) = Q f
    rw [hjL f f.2]
    exact hQ f
  · change j₁ (j (b i)) = a' (σ i)
    rw [hjb, ha]
  · have := hQ' f
    simp only [if_true] at this ⊢
    rw [this, conjByAlgEquiv_toAlgEquiv_apply]
    change j₁ (j (τ.g (j.symm f))) = j₁ (j (τ.g f))
    rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hjL f f.2)]

theorem injective_finSumFinEquiv_sumMap_perm (σ : Equiv.Perm (Fin M)) :
    Function.Injective (fun i : Fin (M + M) => finSumFinEquiv (Sum.map σ σ (finSumFinEquiv.symm i))) := by
  intro x y hxy
  have h1 := finSumFinEquiv.injective hxy
  have h2 : Sum.map σ σ (finSumFinEquiv.symm x) = Sum.map σ σ (finSumFinEquiv.symm y) := h1
  exact finSumFinEquiv.symm.injective (Sum.map_injective.2 ⟨σ.injective, σ.injective⟩ h2)

theorem isGaussTuple_append_comp_perm {a' a'' : Fin M → Ω} (σ : Equiv.Perm (Fin M))
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1) : IsGaussTuple (normValuation Ω) L.val (Fin.append (a' ∘ σ) (a'' ∘ σ)) 1 := by
  have h := AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective hG (injective_finSumFinEquiv_sumMap_perm σ)
  have he : (Fin.append a' a'' ∘ fun i : Fin (M + M) => finSumFinEquiv (Sum.map σ σ (finSumFinEquiv.symm i))) =
      Fin.append (a' ∘ σ) (a'' ∘ σ) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, finSumFinEquiv_apply_left,
        Fin.append_left]
    · simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.map_inr, finSumFinEquiv_apply_right,
        Fin.append_right]
  rw [he] at h
  exact h

theorem hasGroupLaw_conjByAlgEquiv (τ : AutomorphismFamily κg L b) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (σ : Equiv.Perm (Fin M)) (hκL : ∀ c ∈ κg, c ∈ L)
    (hjL : ∀ f ∈ L, j f = f) (hjb : ∀ i, j (b i) = b (σ i)) (hτ : τ.HasGroupLaw) :
    (conjByAlgEquiv τ j hj σ hκL hjL hjb).HasGroupLaw := by
  obtain ⟨c, hc, hg⟩ := hτ
  refine ⟨c ∘ σ.symm, fun i => hc _, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  have h3' := movesTo_of_conjByAlgEquiv_movesTo τ j hj σ hκL hjL hjb _ _ _ h3
  refine hg (a' ∘ σ) (a'' ∘ σ) (isGaussTuple_append_comp_perm σ hG) Q₁ Q₂ Q₃ (movesTo_of_conjByAlgEquiv_movesTo τ j hj σ hκL hjL hjb _ _ _ h1)
    (movesTo_of_conjByAlgEquiv_movesTo τ j hj σ hκL hjL hjb _ _ _ h2) ?_
  convert h3' using 2
  simp

theorem exists_isometric_algEquiv_permute_gaussTuple (hB : IsLargeHahnField k Ω) (hfin : IsSmall (adjoinTuple L b))
    (hG : IsGaussTuple (normValuation Ω) L.val b 1) (σ : Equiv.Perm (Fin M)) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ (∀ f ∈ L, j f = f) ∧ ∀ i, j (b i) = b (σ i) := by
  have h := AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective hG σ.injective
  have h1 : ((1 : Fin M → ℝ≥0) ∘ σ) = 1 := rfl
  rw [h1] at h
  obtain ⟨j, hj, hjL, hjb⟩ := DominatingCharts.exists_isometric_algEquiv_extending hB hfin hG L.val (fun _ => rfl) h
  exact ⟨j, hj, fun f hf => hjL ⟨f, hf⟩, hjb⟩

end Conjugation

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

open Desingularization.LogResolution.PushedBall.PushedRefinement.Conjugation in
theorem exists_torusAction_of_parameter : ExistsTorusOfPushedParameter k Ω := by
  intro κg _ _ _ hB K N a n FF hK hN p nA ℓA X Y
  classical
  obtain ⟨hfixK, l, hl⟩ := Y.τ_eq
  have hsub : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange, f ∈ Y.Q.fieldRange := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have hfix : ∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange, Y.τ.g f = f := by
    intro f hf
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hf
    exact hfixK _ x.2
  have huL : Y.u ∈ Y.Q.fieldRange :=
    AlgHom.mem_fieldRange.2 ⟨⟨Y.u, ChartCast.apply_mem_adjoinTuple K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  revert hl
  refine Fin.addCases (fun l0 hl0 => ?_) (fun m hm => ?_) l
  · exact ⟨Y.τ, l0, Y.grp.2.2, hfix, by rw [hl0, Fin.append_left]⟩
  · set σ : Equiv.Perm (Fin (N + X.e)) := Equiv.swap (Fin.castAdd X.e ⟨0, hN⟩) (Fin.natAdd N m) with hσ
    obtain ⟨j, hj, hjL, hjb⟩ := exists_isometric_algEquiv_permute_gaussTuple hB
      (Y.vff.1.2.adjoinTuple (Fin.append a Y.c)) Y.gauss₁ σ
    refine ⟨conjByAlgEquiv Y.τ j hj σ (movedGround_subset_fieldRange Y.Q) hjL hjb, ⟨0, hN⟩, hasGroupLaw_conjByAlgEquiv _ _ _ _ _ _ _ Y.grp.2.2, fun f hf => ?_, ?_⟩
    · rw [conjByAlgEquiv_toAlgEquiv_apply, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hjL f (hsub f hf)), hfix f hf, hjL f (hsub f hf)]
    · rw [conjByAlgEquiv_toAlgEquiv_apply, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.GaussTupleAppend.symm_apply_eq_self_of_apply_eq_self (hjL _ huL), hm, map_mul, map_add, map_one, hjL _ huL, hjb, hσ,
        Equiv.swap_apply_right, Fin.append_left]

end Desingularization.LogResolution.PushedBall.PushedRefinement
