import Desingularization.SemistableReduction.LevelModels.StableIdeals.DilatationRankZero
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.BlowupNormalCrossings
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.ConstantsAndJacobianCut.MonomialBase
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SeparatingBlowup
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.StableSncModel
import Desingularization.SemistableReduction.SncBlowups.StableIdealSncNearClosure
import Desingularization.SemistableReduction.SncBlowups.ChartsOfGaussPointSupport
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BallFamilies Desingularization.Families Desingularization.SemistableReduction.FamilyLocalUniformization.SingularLocusIdeals Desingularization.NormalCrossings Desingularization.SemistableReduction.Cubes
universe u

theorem spanIn_subset_spanIn_of_subset {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {S T : Set K} (h : S ⊆ Desingularization.LogRegularModels.spanIn R T) :
    Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.spanIn R T := fun _ hz => (Submodule.span_le.2 h) hz

theorem preservesCoeffs_expand_of_induces {kk K K' : Type u} [Field kk] [Field K] [Algebra kk K] [Field K'] [Algebra kk K'] {ξ : Subalgebra kk K}
    {ρ : ξ →ₐ[kk] K'} (hρ : Function.Surjective ρ) {p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K} {p₁ p₂ : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (h₁ : Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p₁) (h₂ : Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p₂)
    {S : Set K'} (h : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p₂.τ S) : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p₁.τ S := by
  obtain ⟨e₁, -, -, H₁⟩ := h₁
  obtain ⟨e₂, -, -, H₂⟩ := h₂
  intro z hz d
  obtain ⟨f, rfl⟩ := hρ z
  obtain ⟨hf₁, E₁⟩ := H₁ f d
  obtain ⟨hf₂, E₂⟩ := H₂ f (Finsupp.equivMapDomain (finCongr (e₁.trans e₂.symm)) d)
  have hd : Finsupp.equivMapDomain (finCongr e₂) (Finsupp.equivMapDomain (finCongr (e₁.trans e₂.symm)) d) =
      Finsupp.equivMapDomain (finCongr e₁) d := by
    rw [← Finsupp.equivMapDomain_trans]; rfl
  have key : (⟨_, hf₂⟩ : ξ) = ⟨_, hf₁⟩ := Subtype.ext (congrArg (fun d' => MvPowerSeries.coeff d' (p.τ (f : K))) hd)
  have := h _ hz (Finsupp.equivMapDomain (finCongr (e₁.trans e₂.symm)) d)
  rw [E₂, key, ← E₁] at this
  exact this

theorem exists_isStable_normalizedBlowup_isSemistableAt_of_residue (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (A : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk) (ϖ : A.K)
    (hπ : A.F.π = Desingularization.SemistableReduction.Cubes.principalIdeal ϖ) (hM : A.c.M = []) (ξ : Subalgebra kk A.K) (c : ℕ) (K' : Type u) [Field K'] [Algebra kk K']
    (ρ : ξ →ₐ[kk] K') (y : Fin c → A.K) (a : Desingularization.LogRegularModels.IdealSheaf kk K') (t' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') (hϖ : ϖ ∈ ξ)
    (hξ : ξ ∈ A.space) (hU : Desingularization.LogRegularModels.IsUnitIn ξ ϖ) (hc : 0 < c) (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) (hsst : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ)) (hy : Desingularization.SemistableReduction.SingularLocusIdeals.IsMinimalGeneratingSystem ξ y)
    (hcut : ∀ R ∈ A.space, R ≤ ξ → Desingularization.LogRegularModels.IsUnitIn R ϖ → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary A.F.π ξ R 0 c) (hInd : Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ A.c.tor t') (haI : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ) a)
    (hcos : Desingularization.LogRegularModels.IsCosupportedIn (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ) a (Desingularization.SemistableReduction.Cubes.principalIdeal (ρ ⟨ϖ, hϖ⟩))) (hkeep : ∀ R' ∈ Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ, Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs t'.τ (a R'))
    (hss : ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ) a, Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt (ρ ⟨ϖ, hϖ⟩) T ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ) (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvMinorsIdeal A.space ρ y)) T) :
    ∃ J, A.IsStable J ∧ (∀ R ∈ A.space, Desingularization.LogRegularModels.IsUnitIn R ϖ → (1 : A.K) ∈ J R) ∧ ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space J, R ≤ ξ → Desingularization.SemistableReduction.LevelSubrings.IsSemistableAt ϖ R := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hB := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartSpectrum_properties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hIc := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.integralClosure_properties kk p 0 hE
  have hN := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowup_basic_properties kk p 0 hE
  have hSO := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.isStableUnderIdealOps kk p 0 hE
  have hRE := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsRestrictionToClosure kk p 0 hE
  have hRS := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.stableIdealsRestrictAndPullBack kk p 0 hE
  have hDS := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.deltaIdealStableGeneratedByMinors kk p 0 hE
  have hStrictlyStableProps := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.strictlyStableProperties kk p 0 hE
  have hRB : Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties kk := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedClosureProperties kk p 0 hE
  have hMonomialDivisorUnitMul := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial kk p 0 hE
  have hMonoidMonomialsAreMonomial := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial kk p 0 hE
  have hMonomialUnitExponentZero := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialUnitExponentZero kk p 0 hE
  have hGS := Desingularization.SemistableReduction.LevelSubrings.NormalCrossingsBlowup.of_normalCrossingsOnChartBlowup hB hIc hI hN hV hRB (Desingularization.SemistableReduction.LevelSubrings.NormalCrossingsBlowup.normalCrossingsOnChartBlowup_of_perfectBaseField hB (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizationFinite kk p 0 hE) hIc
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.chartBlowupGeneratesClosureIdeal kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.existsSncLogCoordOfResidue kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.normalizedBlowupChartEqAdjoinPow kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.blowupIdentification kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.conormalGenOfDeltaPrincipal kk p 0 hE) (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.sncLogCoordProperties kk p 0 hE)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.consequencesOfCut kk p 0 hE))
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hϖmem : ∀ R ∈ A.space, ϖ ∈ R := fun R hR =>
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI hX A.F.idl hR (by rw [hπ]; exact Submodule.subset_span rfl)
  have h1U : ∀ R ∈ A.space, (1 : A.K) ∈ A.F.π R → Desingularization.LogRegularModels.IsUnitIn R ϖ := fun R hR h =>
    Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.isUnitIn_of_one_mem_spanIn (hϖmem R hR) (by rw [hπ] at h; exact h)
  have hU1 : ∀ R, Desingularization.LogRegularModels.IsUnitIn R ϖ → (1 : A.K) ∈ A.F.π R := fun R h => by rw [hπ]; exact Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup.one_mem_spanIn_of_isUnitIn h
  have hcut' : ∀ R ∈ A.space, R ≤ ξ → (1 : A.K) ∈ A.F.π R → Desingularization.SemistableReduction.SingularLocusIdeals.IsCutOutByBoundary A.F.π ξ R 0 c := fun R hR hle h => hcut R hR hle (h1U R hR h)
  have hφP : Desingularization.SemistableReduction.SingularLocusIdeals.IsStablePrincipal A A.F.π := ⟨(hSO A.K A.j A.F A.c).1, A.pp⟩
  have husnc : Desingularization.SemistableReduction.SingularLocusIdeals.SncWhereRadiusUnit A := fun R _ m hm => by rw [hM] at hm; cases hm
  obtain ⟨F', c', pp, hres⟩ := hRE A ξ K' ρ A.F.π 0 c hξ hρ hsst hφP (hU1 ξ hU) hcut' husnc
  have hc'M : c'.M = [] := by
    have := hres.lifts; rw [hM] at this; exact List.forall₂_nil_left_iff.1 this
  let B' : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk := ⟨K', A.j, F', c', pp⟩
  have hXe : F'.X = Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ := hres.X_eq
  have hnb : Desingularization.LogRegularModels.normalizedBlowup F'.X a = Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SingularLocusIdeals.restrictSpace A.space ρ) a := by rw [hXe]
  have hne : ξ ≠ ⊤ := by
    rintro rfl
    have hy0 : ∀ l, y l = 0 := fun l => by
      have h1 : y l ∈ Desingularization.LogRegularModels.nonUnits (⊤ : Subalgebra kk A.K) := by rw [hy.1]; exact Submodule.subset_span ⟨l, rfl⟩
      by_contra h0; exact h1.2 ⟨Algebra.mem_top, h0, Algebra.mem_top⟩
    have := hy.2 (fun _ => 1) (fun _ => Subalgebra.one_mem _) (by simp [hy0]) ⟨0, hc⟩
    exact this.2 ⟨Algebra.mem_top, one_ne_zero, Algebra.mem_top⟩
  have hone' : Desingularization.SemistableReduction.SingularLocusIdeals.IsStablePrincipal A Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := ⟨Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isStable_oneIdeal hV hI hStrictlyStableProps A, fun R _ => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isPrincipalAt_oneIdeal R⟩
  have hS : Desingularization.SemistableReduction.SingularLocusIdeals.StratumHypotheses A ξ 0 c (fun i : Fin 0 => i.elim0) A.F.π Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal :=
    { mem := hξ, ne := hne, inv := hsst, phi := hφP, unit := hU1 ξ hU, sig := hone'
      le := fun R hR => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI hX A.F.idl hR, E_st := fun i => i.elim0
      cut := fun R hR hle h => Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport.cutWithBoundaryIdeals_of_isCutOutByBoundary rfl (hcut' R hR hle h), rc := Or.inr rfl
      snc := fun R _ h => absurd R.one_mem h, usnc := husnc }
  have hπ' : ∀ R' ∈ F'.X, F'.π R' = Desingularization.LogRegularModels.spanIn R' {ρ ⟨ϖ, hϖ⟩} := by
    intro R' hR'
    rw [hres.π_eq R' hR']
    have hR'' := hR'
    rw [hXe] at hR''
    obtain ⟨R, hb, hs⟩ := hR''
    rw [(hRB A.space ξ ρ hX hξ hρ).2.2.2.2.1 A.F.π R' R (hB.spec_iff.1 hs).1 hb, hπ]
    refine Set.Subset.antisymm (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_subset_spanIn_of_subset ?_) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.spanIn_subset_spanIn_of_subset ?_)
    · rintro z ⟨f, hf, rfl⟩
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (show (f : A.K) ∈ Submodule.span R {ϖ} from hf)
      have hrξ : (r : A.K) ∈ ξ := hb.2.1 r.2
      have hfe : f = ⟨r, hrξ⟩ * ⟨ϖ, hϖ⟩ := Subtype.ext hr.symm
      rw [hfe, map_mul]
      exact Submodule.mem_span_singleton.2 ⟨⟨ρ ⟨r, hrξ⟩, hb.2.2.1 (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsChartBlowupSnc.mem_residueImage.2 ⟨_, r.2, rfl⟩)⟩, rfl⟩
    · rintro z rfl
      exact Submodule.subset_span ⟨⟨ϖ, hϖ⟩, Submodule.subset_span rfl, rfl⟩
  have haI' : Desingularization.LogRegularModels.IsCoherentIdeal F'.X a := by rw [hXe]; exact haI
  have hsst' : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable c' a := fun R' hR' q hq => by
    rcases hq with rfl | ⟨m, hm, -⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.preservesCoeffs_expand_of_induces hρ.1 hres.tor hInd (hkeep R' (by rw [← hXe]; exact hR'))
    · rw [hc'M] at hm; cases hm
  have hinv := ((hStrictlyStableProps B').2.2.2.2.2.2.2.2.2 a haI' hsst').1
  have hcos' : Desingularization.LogRegularModels.IsCosupportedIn F'.X a (Desingularization.LogRegularModels.pullback F'.X F'.π) := fun R' hR' => by
    rw [hI.pull_self F'.var F'.idl hR', hπ' R' hR']; exact hcos R' (by rw [← hXe]; exact hR')
  have haQ : F'.IsAdmissibleIdeal F'.X a := ⟨haI', hinv, hcos'⟩
  have haSt : B'.IsStable a := ⟨haQ, fun m hm => by rw [hc'M] at hm; cases hm⟩
  have hnv := hN.var F'.var haI'
  have hsnc' : ∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T := by
    intro T hT
    obtain ⟨C', hQ', -⟩ := (hss T (by rw [← hnb]; exact hT)).1
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hT
    have h1 : Desingularization.LogRegularModels.pullback F'.X F'.π T = Desingularization.LogRegularModels.pullback F'.X (Desingularization.SemistableReduction.Cubes.principalIdeal (ρ ⟨ϖ, hϖ⟩)) T := by
      unfold Desingularization.LogRegularModels.pullback; congr 1; ext f; constructor
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [hπ' R hR] at hf; exact hf⟩
      · rintro ⟨R, hR, hd, hf⟩; exact ⟨R, hR, hd, by rw [hπ' R hR]; exact hf⟩
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings
    rw [h1, Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates _ _ _ ⟨R₀, hR₀, hd⟩]
    exact ⟨C', hQ'⟩
  have hd := hDS A K' F' c' ξ ρ A.F.π c y hres A.F.idl hsst hy hcut'
  obtain ⟨s₁, d, e, hgl⟩ := hGS A ξ 0 c _ A.F.π Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal K' F' c' ρ a hS hres haQ hsnc'
    (Or.inr ⟨y, hy, fun T hT => by have := (hss T (by rw [← hnb]; exact hT)).2; rwa [← hXe] at this, hd.1.1.1, hd.2⟩)
  have hSO' := hSO K' A.j F' c'
  have hπ'st : B'.IsStable F'.π := hSO'.1
  have hPst : B'.IsStable (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal F'.π s₁) (Desingularization.SemistableReduction.BallPresentations.powIdeal a d)) :=
    (hSO'.2 _ _ ((hSO'.2 _ _ hπ'st hπ'st).2.2 s₁) ((hSO'.2 _ _ haSt haSt).2.2 d)).2.1
  have hRS' := hRS A K' F' c' ξ ρ A.F.π hres hφP.1 hsst
  obtain ⟨hJ0st, hJ0sst, hJ0cl⟩ := hRS'.2 _ hPst
  set J0 := Desingularization.SemistableReduction.SingularLocusIdeals.preimageIdeal A.space ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal F'.π s₁) (Desingularization.SemistableReduction.BallPresentations.powIdeal a d))) with hJ0def
  set E : Fin 0 → Desingularization.LogRegularModels.IdealSheaf kk A.K := fun i : Fin 0 => i.elim0 with hEdef
  have hJ0I : Desingularization.LogRegularModels.IsCoherentIdeal A.space J0 := hJ0st.1.1
  have hclI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) := (hI.closure hX hξ hne).1
  have hX2I : Desingularization.LogRegularModels.IsCoherentIdeal A.space (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J0 e) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ)) (Desingularization.SemistableReduction.BallPresentations.powIdeal J0 (e + 2 * e))) :=
    (hI.ops (hI.ops ((hI.ops hJ0I hJ0I).2.2.1 e) hclI).1 ((hI.ops hJ0I hJ0I).2.2.1 (e + 2 * e))).2.1
  have hX1I := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isCoherentIdeal_add_sum hV hI hX E (fun i => i.elim0) hX2I
  have hJI : Desingularization.LogRegularModels.IsCoherentIdeal A.space (Desingularization.SemistableReduction.SingularLocusIdeals.weightedBlowupIdeal J0 (Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) e (2 * e)) := (hI.ops hJ0I hX1I).1
  have hSBA := hStrictlyStableProps A
  have hsstJ : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.SingularLocusIdeals.weightedBlowupIdeal J0 (Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) e (2 * e)) := by
    have hops := hSBA.2.2.2.2.1
    have hEs : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) := hSBA.2.2.2.2.2.1 0 E fun i => i.elim0
    have h2 : Desingularization.SemistableReduction.SingularLocusIdeals.IsStrictlyStable A.c (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.addIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal J0 e) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ)) (Desingularization.SemistableReduction.BallPresentations.powIdeal J0 (e + 2 * e))) :=
      (hops _ _ (hops _ _ ((hops _ _ hJ0sst hJ0sst).2.2 e) hsst).1 ((hops _ _ hJ0sst hJ0sst).2.2 (e + 2 * e))).2.1
    exact (hops _ _ hJ0sst (hops _ _ hEs h2).2.1).1
  have hπφ : ∀ R ∈ A.space, A.F.π R ⊆ Desingularization.LogRegularModels.radical R (J0 R) := fun R hR f hf => (hJ0cl R hR).2 hf
  have hcosJ := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isCosupportedIn_weightedBlowupIdeal hV hI hX (E := Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) e (2 * e) hJ0I hπφ hclI hX1I
  have hJst : A.IsStable (Desingularization.SemistableReduction.SingularLocusIdeals.weightedBlowupIdeal J0 (Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) e (2 * e)) := hSBA.1 _ hJI hcosJ hsstJ
  have hφ1 : ∀ R ∈ A.space, (1 : A.K) ∈ A.F.π R → (1 : A.K) ∈ J0 R := fun R hR h =>
    Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.one_mem_of_one_mem_radical (Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.spanIn_eq_self_of_isCoherentIdeal hV hI hX hJ0I hR) ((hJ0cl R hR).2 h)
  refine ⟨Desingularization.SemistableReduction.SingularLocusIdeals.weightedBlowupIdeal J0 (Desingularization.SemistableReduction.SingularLocusIdeals.sumIdeal E) (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ) e (2 * e), hJst,
    fun R hR h => Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.one_mem_weightedBlowupIdeal e (2 * e) (hφ1 R hR (hU1 R h)), fun R hR hle => ?_⟩
  obtain ⟨hsncR, hTn⟩ := hgl R hR hle
  obtain ⟨C', hQ', hu'⟩ := (hss _ (by rw [← hnb]; exact hTn)).1
  obtain ⟨chart, hA0, hRA0, -⟩ := hV.pt (hN.var hX hJI).1 hR
  obtain ⟨A1, hA1, hTA1, -⟩ := hV.pt hnv.1 hTn
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := id hR
  have hπR : A.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {ϖ} := by
    show Desingularization.LogRegularModels.pullback A.F.X A.F.π R = _
    rw [hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates _ _ _ ⟨R₀, hR₀, hdom⟩
  obtain ⟨C, hQ⟩ : ∃ C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {ϖ}), ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i := by
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hsncR; rw [hπR] at hsncR; exact hsncR
  exact ⟨C, hQ, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.isUnitIn_mul_inv_prod_monomialBase_of_residueImage hMonomialDivisorUnitMul hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hρ hle (hB.spec_iff.1 hRA0).1 ⟨chart, hA0, hRA0⟩ ⟨A1, hA1, hTA1⟩
    (hdom.1 (hϖmem R₀ hR₀)) hU C hQ C' hQ' hu'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels

theorem semistableDilatationRankZero_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.SemistableDilatationRankZero kk := by
  intro B ξ c K' _ _ ρ y a t' hϖ hM hξ hU hc hρ hsst hy hcut hInd haI hcos hkeep hss
  let c₀ : Desingularization.SemistableReduction.BallPresentations.PresentationChain B.F B.F.X :=
    { tor := B.c.tor, isTor := B.c.isTor, M := [], πst := fun m hm => (by cases hm), rad := fun m hm => (by cases hm),
      commT := fun m hm => (by cases hm), comm := List.Pairwise.nil, unit := fun m hm => (by cases hm) }
  obtain ⟨J, hJ, h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalCrossingsBlowup.exists_isStable_normalizedBlowup_isSemistableAt_of_residue p kk ⟨B.K, B.j, B.F, c₀, B.pp⟩ B.ϖ B.hπ rfl ξ c K' ρ y a t' hϖ hξ hU hc hρ
    (fun R hR q hq => hsst R hR q (hq.imp id fun ⟨m, hm, _⟩ => by cases hm)) hy hcut hInd haI hcos hkeep hss
  exact ⟨J, ⟨hJ.1, fun m hm => by rw [hM] at hm; cases hm⟩, h1, h2⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
