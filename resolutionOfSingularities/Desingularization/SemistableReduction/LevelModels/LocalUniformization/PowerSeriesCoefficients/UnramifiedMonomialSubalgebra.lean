import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MaximalIdealGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u

theorem exists_isUnramifiedOver_away_of_formallyUnramified {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk)
    {P A R : Subalgebra vk.integer K} (hA : GlobalPrincipalization.IsAffineChart A) (hR : R ∈ spec A) (h : P ≤ A) (hAR : A ≤ R)
    (hUR : @Algebra.FormallyUnramified P R _ _ (Subalgebra.inclusion (h.trans hAR)).toRingHom.toAlgebra) :
    ∃ f ∈ A, IsUnitIn R f ∧ IsUnramifiedOver P (away A f) := by
  classical
  obtain ⟨-, -, -, hAFT⟩ := hB.chart hA
  obtain ⟨p, hpP, hp, -, hIsLoc⟩ := hB.atPrime hAR hR
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let _ : Algebra A R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let _ : Algebra P R := (Subalgebra.inclusion (h.trans hAR)).toRingHom.toAlgebra
  have : Algebra.FormallyUnramified P R := hUR
  have : IsScalarTower P A R := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsScalarTower vk.integer P A := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : Algebra.FiniteType vk.integer A := hAFT
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P A
  have : IsLocalization.AtPrime R p := hIsLoc
  let e : Localization.AtPrime p ≃ₐ[P] R :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) R).restrictScalars P
  have : Algebra.IsUnramifiedAt P p := Algebra.FormallyUnramified.of_equiv e.symm
  obtain ⟨f, hfp, hfU⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := P) p
  have hfR : IsUnitIn R (f : K) := by
    have := (hp f).not.1 hfp; exact not_not.1 this
  have hf0 : (f : K) ≠ 0 := hfR.2.1
  let _ : Algebra A (away A (f : K)) := (Subalgebra.inclusion (LogCharts.LogChartsNearGoodPoints.le_away A (f : K))).toRingHom.toAlgebra
  let _ : Algebra P (away A (f : K)) := (Subalgebra.inclusion (h.trans (LogCharts.LogChartsNearGoodPoints.le_away A (f : K)))).toRingHom.toAlgebra
  have : IsScalarTower P A (away A (f : K)) := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : IsLocalization.Away f (away A (f : K)) := LogCharts.LogChartsNearGoodPoints.isLocalization_away hB f hf0
  let e2 : Localization.Away f ≃ₐ[P] (away A (f : K)) :=
    (IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) (away A (f : K))).restrictScalars P
  have hfin : Algebra.FormallyUnramified P (away A (f : K)) := Algebra.FormallyUnramified.of_equiv e2
  exact ⟨f, f.2, hfR, h.trans (LogCharts.LogChartsNearGoodPoints.le_away A (f : K)), hfin⟩

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}
variable (D : HomogeneousLogCoordinates i μ M g R')

theorem nonunitsIn_eq_span_maximalIdealGenerators (hB : SpecLocalizationProperties vk) (hL : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer))) :
    nonunitsIn (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) (maximalIdealGenerators D) := by
  apply Set.Subset.antisymm
  · intro t ht
    have h1 := D.maxl t ht
    have hS : {h | ∃ x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk D.t) D.c, D.wt x.2 = 0 ∧ (x.1⁻¹, -x.2) ∉ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk D.t) D.c ∧ h = term D.χ x} ⊆
        i '' maximalIdealGenerators D := by
      rintro h ⟨x, hx, hw, h0, rfl⟩
      exact ⟨term (characterBelow D) (x.1, ⟨x.2, hw⟩), ⟨(x.1, ⟨x.2, hw⟩), hx, h0, rfl⟩, apply_term_characterBelow D _⟩
    have h2 : i t ∈ span ((R'.comap (i.restrictScalars vk.integer)).map (i.restrictScalars vk.integer)) (i '' maximalIdealGenerators D) :=
      Submodule.span_mono hS h1
    obtain ⟨y, hy, hyt⟩ := exists_eq_of_mem_span_map i _ _ h2
    rw [inj i hyt]
    exact hy
  · intro t ht
    rw [← hB.nonU_add hL]
    exact Submodule.span_mono (maximalIdealGenerators_subset_nonunitsIn D) ht

theorem formallyUnramified_monomialSubalgebra (hB : SpecLocalizationProperties vk) (hR : IsPoint (R'.comap (i.restrictScalars vk.integer)))
    (hPR : monomialSubalgebra vk (characterBelow D) {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W ≤ R'.comap (i.restrictScalars vk.integer)) :
    @Algebra.FormallyUnramified (monomialSubalgebra vk (characterBelow D) {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W)
      (R'.comap (i.restrictScalars vk.integer) : Subalgebra vk.integer K) _ _ (Subalgebra.inclusion hPR).toRingHom.toAlgebra :=
  LogCharts.LogChartsNearGoodPoints.formallyUnramified_of_isPoint hB hPR hR (maximalIdealGenerators_subset_monomialSubalgebra D) (maximalIdealGenerators_subset_nonunitsIn D) (nonunitsIn_eq_span_maximalIdealGenerators D hB (hB.pt hR).1).subset
    (fun l => Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)) D.sep
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsInvariantUnramifiedChart
