import Desingularization.LogResolution.RegularSystemMonomials.PrincipalStages
import Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfModel
import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma snc_of_apply_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hs ⊢
  rw [← h]
  exact hs

lemma principal_of_apply_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R) (hs : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π R) :
    Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt π' R := by
  unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt at hs ⊢
  obtain ⟨g, hg⟩ := hs
  exact ⟨g, h.symm.trans hg⟩

lemma isTransverseCut_of_apply_eq {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {c : ℕ} (h : π R = π' R) (hs : Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c) :
    Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π' ξ R c := by
  unfold Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut at hs ⊢
  rw [← h]
  exact hs

lemma dominates_trans {R R' R'' : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates R R') (h2 : _root_.Desingularization.LogRegularModels.Dominates R' R'') :
    _root_.Desingularization.LogRegularModels.Dominates R R'' := by
  unfold _root_.Desingularization.LogRegularModels.Dominates at h1 h2 ⊢
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end

theorem ne_top_of_isTransverseCut_of_pos (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]
    {N : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ξ : Subalgebra k K} {c : ℕ} (hN : _root_.Desingularization.LogRegularModels.IsNormalVariety N) (hξ : ξ ∈ N)
    (hT : Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ ξ c) (hc : 0 < c) : ξ ≠ ⊤ := by
  obtain ⟨C, b, -, -⟩ := hT
  intro hξtop
  subst hξtop
  have hunit : ∀ f : K, _root_.Desingularization.LogRegularModels.IsUnitIn (⊤ : Subalgebra k K) f ↔ f ≠ 0 := by
    intro f
    simp [_root_.Desingularization.LogRegularModels.IsUnitIn]
  obtain ⟨hres1, hres2⟩ := C.res
  have hind : AlgebraicIndependent k C.W := by
    rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
    intro p hp
    by_contra hne
    exact (hunit _).1 (hres1 p hne) hp
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range C.W)) K := by
    refine ⟨fun f => ?_⟩
    obtain ⟨q, hq0, hq⟩ := hres2 f Algebra.mem_top
    obtain ⟨-, hq2⟩ := hq
    have hq' : MvPolynomial.aeval (fun o : Option (Fin C.d) => o.elim f C.W) q = 0 := by
      by_contra hne
      exact hq2 ((hunit _).2 hne)
    have hdep : ¬ AlgebraicIndependent k (fun o : Option (Fin C.d) => o.elim f C.W) := by
      rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
      intro hinj
      exact hq0 (hinj q hq')
    rw [AlgebraicIndependent.option_iff] at hdep
    by_contra hnot
    exact hdep ⟨hind, hnot⟩
  have hb : IsTranscendenceBasis k C.W := hind.isTranscendenceBasis_iff_isAlgebraic.2 halg
  have hd : Algebra.trdeg k K = (C.d : Cardinal) := by
    have := hb.lift_cardinalMk_eq_trdeg
    simpa using this.symm
  have hdim := C.dim
  rw [hd] at hdim
  have hdn : C.d = C.r + C.c + C.d := by exact_mod_cast hdim
  have hlt := (b ⟨0, hc⟩).isLt
  omega

private lemma isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup' {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K}
    (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧
      ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hspec, hdom⟩ := h
  obtain ⟨p, hp, rfl⟩ := hspec
  exact ⟨Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocalSubalgebra_localizationAt hp,
    R, hR, hdom⟩

theorem embeddedResolutionOfSpace_of_allCenters (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hS : Desingularization.LogResolution.RegularSystemMonomials.SeparateCenters k) (hA : Desingularization.LogResolution.RegularSystemMonomials.TransverseCutAllCenters k n) (hF : Desingularization.LogResolution.RegularSystemMonomials.NormalCrossingsTransverseCut k n) (hSU : Desingularization.LogResolution.RegularSystemMonomials.StageNormalizedBlowup k) (hC : Desingularization.LogResolution.RegularSystemMonomials.NormalizedBlowupCompClosed k) : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolutionOfSpace k n := by
  intro K _ _ N π₀ h ξ c htr hN hπ₀ hgood hcen hc hanti hdisj
  have hmem : ∀ i, ξ i ∈ N := fun i => And.left (hcen i)
  have hone : ∀ i, 1 ∈ π₀ (ξ i) := fun i => And.left (And.right (hcen i))
  have hne : ∀ i, ξ i ≠ ⊤ := fun i =>
    ne_top_of_isTransverseCut_of_pos k hN (hmem i)
      (And.right (And.right (hcen i)) (ξ i) (hmem i) le_rfl (hone i)) (hc i)
  
  obtain ⟨J₁, hJ₁, hJ₁o, hJ₁p, hJ₁s⟩ := hS K N π₀ h ξ hN hπ₀ hmem hne hanti hone hdisj
  obtain ⟨e₁a, -, -, -, e₁e, -, e₁g⟩ := hSU K N π₀ J₁ hN hπ₀ hgood hJ₁ hJ₁o
  have P₁ := e₁a hJ₁p
  have cen₁ := fun i => e₁e (ξ i) (c i) (hcen i)
  
  obtain ⟨J₂, hJ₂, hJ₂o, hJ₂t⟩ := hA K _ _ h ξ c htr P₁ cen₁ hc hJ₁s
  obtain ⟨e₂a, e₂b, -, -, e₂e, e₂f, e₂g⟩ :=
    hSU K _ _ J₂ P₁.isNormalVariety P₁.isCoherentIdeal P₁.good_of_one_mem hJ₂ hJ₂o
  have P₂ := e₂a (e₂b P₁.isPrincipalAt)
  have cen₂ := fun i => e₂e (ξ i) (c i) (cen₁ i)
  have sep₂ := e₂f h ξ hJ₁s
  
  obtain ⟨J₃, hJ₃, hJ₃o, hJ₃r, hJ₃t⟩ := hF K _ _ h ξ c htr P₂ (fun i => And.left (cen₂ i)) hne
    (fun i => And.left (And.right (cen₂ i))) sep₂ hJ₂t
  obtain ⟨-, e₃b, -, -, -, e₃f, -⟩ :=
    hSU K _ _ J₃ P₂.isNormalVariety P₂.isCoherentIdeal P₂.good_of_one_mem hJ₃ hJ₃o
  have prin₃ := e₃b P₂.isPrincipalAt
  have sep₃ := e₃f h ξ sep₂
  
  obtain ⟨J₂₃, hJ₂₃, hJ₂₃o, hJ₂₃e⟩ :=
    hC K _ _ J₂ J₃ P₁.isNormalVariety P₁.isCoherentIdeal hJ₂ hJ₂o hJ₃ hJ₃o
  obtain ⟨J, hJ, hJo, hJe⟩ := hC K N π₀ J₁ J₂₃ hN hπ₀ hJ₁ hJ₁o hJ₂₃ hJ₂₃o
  have hJX := hJe.trans hJ₂₃e
  
  have hpull : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup N J₁) J₂) J₃,
      _root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup N J₁) J₂)
        (_root_.Desingularization.LogRegularModels.pullback (_root_.Desingularization.LogRegularModels.normalizedBlowup N J₁) (_root_.Desingularization.LogRegularModels.pullback N π₀)) R'
        = _root_.Desingularization.LogRegularModels.pullback N π₀ R' := by
    intro R' hR'
    obtain ⟨hloc, R₂, hR₂, hd₂⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup' hR'
    obtain ⟨-, R₁, hR₁, hd₁⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup' hR₂
    rw [e₂g R' hloc ⟨R₂, hR₂, hd₂⟩, e₁g R' hloc ⟨R₁, hR₁, dominates_trans hd₂ hd₁⟩]
  refine ⟨J, hJ, hJo, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [hJX] at hR'
    exact ⟨snc_of_apply_eq (hpull R' hR') (hJ₃r R' hR'),
      principal_of_apply_eq (hpull R' hR') (prin₃ R' hR')⟩
  · intro i R' hR' hle
    rw [hJX] at hR'
    exact isTransverseCut_of_apply_eq (hpull R' hR') (hJ₃t i R' hR' hle)
  · rw [hJX]
    exact sep₃

end Desingularization.LogResolution.RegularSystemMonomials
