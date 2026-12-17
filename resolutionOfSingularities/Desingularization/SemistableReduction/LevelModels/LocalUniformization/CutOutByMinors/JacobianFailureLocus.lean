import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.JacobianCriterionTranscendence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.StableRadicalClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def boundaryComplement (A : LocalizedFrame vk) : ModelSpace vk A.K := {R | R ∈ A.variety ∧ (1 : A.K) ∈ A.F.π R}

def jacobianLocus (A : LocalizedFrame vk) (ξ : Subalgebra vk.integer A.K) (c : ℕ) : ModelSpace vk A.K := {R | R ∈ boundaryComplement A ∧ (R ≤ ξ → JacobianCriterion R (closureIdeal ξ R) c)}

def jacobianFailureLocusIdeal (A : LocalizedFrame vk) (ξ : Subalgebra vk.integer A.K) (c : ℕ) : IdealSheaf vk A.K :=
  fun R => {f | f ∈ R ∧ ∀ R' ∈ boundaryComplement A, R ≤ R' → R' ∉ jacobianLocus A ξ c → f ∈ nonunitsIn R'}

theorem mem_jacobianFailureLocusIdeal_iff {A : LocalizedFrame vk} {ξ : Subalgebra vk.integer A.K} {c : ℕ} {R : Subalgebra vk.integer A.K} {f : A.K} :
    f ∈ jacobianFailureLocusIdeal A ξ c R ↔ f ∈ R ∧ ∀ R' ∈ boundaryComplement A, R ≤ R' → R' ∉ jacobianLocus A ξ c → f ∈ nonunitsIn R' := Iff.rfl

theorem isOpenSubspace_boundaryComplement (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) : IsOpenSubspace (boundaryComplement A) A.variety :=
  (hI.unit_open (isOpenSubspace_self hV A.F.var) A.F.idl).1

theorem isOpenSubspace_jacobianLocus (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} (hξX : ξ ∈ A.variety) (hξt : ξ ≠ ⊤) (c : ℕ) :
    IsOpenSubspace (jacobianLocus A ξ c) (boundaryComplement A) := by
  have hU := isOpenSubspace_boundaryComplement hV hI A
  refine ⟨fun R hR => hR.1, fun R hR => ?_⟩
  by_cases hRξ : R ≤ ξ
  · obtain ⟨affineChart, hA0, hRA0, hA0U⟩ := hU.2 R hR.1
    obtain ⟨h, hhA, hhU, f, D, hf, hall⟩ := exists_away_forall_jacobianCriterion hB hA0 hRA0 (by intro f hf; exact hf.1) (hR.2 hRξ)
    obtain ⟨hch, hsp⟩ := hB.away_chart hA0 hhA hhU.2.1
    refine ⟨away affineChart h, hch, by rw [hsp]; exact ⟨hRA0, hhU⟩, fun R' hR' => ?_⟩
    have hmem : R' ∈ spec affineChart ∧ IsUnitIn R' h := by rw [hsp] at hR'; exact hR'
    obtain ⟨hfR, hDR, hdet⟩ := hall R' hR'
    exact ⟨hA0U hmem.1, fun _ => ⟨f, D, fun i => ⟨hfR i, fun _ => (hf i).2 hRξ⟩, hDR, hdet⟩⟩
  · have hO := (hI.closure A.F.var hξX hξt).2
    have hUO := hV.inter hU hO
    obtain ⟨affineChart, hA0, hRA0, hsub⟩ := hUO.2 R ⟨hR.1, hR.1.1, hRξ⟩
    exact ⟨affineChart, hA0, hRA0, fun R' hR' => ⟨(hsub hR').1, fun h => absurd h (hsub hR').2.2⟩⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isStrictlyStable_extendFrom_jacobianFailureLocusIdeal (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hS : SemistableCoordinatesPropertiesOffBoundary vk) (hJS : JacobianFailureLocusIsStable vk) (hSt : StrictlyStablePropertiesCoherentRadicalClosure vk)
    (A : LocalizedFrame vk) {ξ : Subalgebra vk.integer A.K} (hξX : ξ ∈ A.variety) (hξt : ξ ≠ ⊤) (hcl : IsStrictlyStable A.c (closureIdeal ξ)) (c : ℕ) :
    IsStrictlyStable A.c (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom (boundaryComplement A) (jacobianFailureLocusIdeal A ξ c)) := by
  have hX := A.F.var
  have hone : IsStrictlyStable A.c oneIdeal := (hSt A).2.2.2.1
  have hξloc : IsLocalSubalgebra ξ := NormalizedClosureRestrictionProperties.isLocalSubalgebra_of_mem hV hX hξX
  intro R hRX p hp f hf d
  have hfR : f ∈ R := hf.1
  have hgR : MvPowerSeries.coeff d (p.τ f) ∈ R := hone R hRX p hp f hfR d
  refine mem_extendFrom_iff.2 ⟨hgR, fun R' hR'U hRR' => mem_jacobianFailureLocusIdeal_iff.2 ⟨hRR' hgR, fun R'' hR''U hR'R'' hR''V => ?_⟩⟩
  have hR''ξ : R'' ≤ ξ := by
    by_contra hn; exact hR''V ⟨hR''U, fun h => absurd h hn⟩
  have hnJ : ¬ JacobianCriterion R'' (closureIdeal ξ R'') c := fun hJ => hR''V ⟨hR''U, fun _ => hJ⟩
  have hRR'' : R ≤ R'' := hRR'.trans hR'R''
  have hR''X := hR''U.1
  have hloc := NormalizedClosureRestrictionProperties.isLocalSubalgebra_of_mem hV hX hR''X
  have hp'' : p = A.c.tor ∨ ∃ m ∈ A.c.M, p ∈ m.presentationsAt R'' := by
    rcases hp with hp | ⟨m, hm, i, rfl, R0, hR0, hdom⟩
    · exact Or.inl hp
    · right
      refine ⟨m, hm, i, rfl, ?_⟩
      have hAi : m.A i ≤ R'' := ((hB.spec_iff.1 hR0).2.1).trans (hdom.1.trans hRR'')
      obtain ⟨R0', ⟨hR0', hdom'⟩, -⟩ := hB.centre hloc hAi
      exact ⟨R0', hR0', hdom'⟩
  obtain ⟨C⟩ := A.F.reg R'' hR''X hR''U.2
  have hC : IsSemistableCoordinates C := Or.inl (LogCharts.RegularityOfSemistableCharts.numVertices_eq_zero R'' C (algebraMap_mem_of_one_mem_boundaryIdeal A.F hR''X hR''U.2))
  obtain ⟨affineChart, hA0, hR''A0, -⟩ := hV.pt hX hR''X
  have hess : IsEssentiallyFiniteType R'' := ⟨affineChart, hA0.1, hA0.2.1, hR''A0⟩
  obtain ⟨D, hD⟩ := hS.coord C hess hC hR''U.2
  haveI : IsLocalRing R'' := hB.loc_iff.1 hloc
  haveI : Algebra.EssFiniteType vk.integer R'' := (hB.pt ⟨affineChart, hA0, hR''A0⟩).2.2.2.2.2.2
  have hnoeth : IsNoetherianRing R'' := LogCharts.RegularityOfSemistableCharts.isNoetherianRing_of_forall_algebraMap_mem R'' (algebraMap_mem_of_one_mem_boundaryIdeal A.F hR''X hR''U.2)
  suffices key : HasCoeffsIn (nonunitsIn R'') (p.τ f) from key d
  refine hJS R'' (closureIdeal ξ R'') c _ _ D p f hloc hnoeth hD ?_ ?_ ?_ ?_ hnJ (hRR'' hfR) ?_
  · intro g hg; exact ⟨hg.1, fun hu => (hg.2 hR''ξ).2 (NormalizedClosureRestrictionProperties.isUnitIn_of_le hR''ξ hu)⟩
  · exact span_closureIdeal hB hξloc
  · exact hone R'' hR''X p hp''
  · exact hcl R'' hR''X p hp''
  · intro R₂ hR₂ hsub hnJ₂
    obtain ⟨hR₂X, hR''R₂⟩ := (hV.gen hX hR''X).1 hR₂
    have h1 : (1 : A.K) ∈ A.F.π R₂ := by
      rw [hI.gen hX A.F.idl hR''X hR₂X hR''R₂]; exact Submodule.subset_span hR''U.2
    have hR₂ξ : R₂ ≤ ξ := le_of_closureIdeal_subset_nonunitsIn hB hR₂ hR''ξ hsub
    have hcl₂ : closureIdeal ξ R₂ = span R₂ (closureIdeal ξ R'') := closureIdeal_eq_span_closureIdeal hB hξloc hR₂ hR₂ξ
    have hR₂U : R₂ ∈ boundaryComplement A := ⟨hR₂X, h1⟩
    have hR₂V : R₂ ∉ jacobianLocus A ξ c := fun h => hnJ₂ (hcl₂ ▸ h.2 hR₂ξ)
    exact (mem_jacobianFailureLocusIdeal_iff.1 ((mem_extendFrom_iff.1 hf).2 R₂ hR₂U (hRR''.trans hR''R₂))).2 R₂ hR₂U le_rfl hR₂V

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ExistsSingularLocusIdeal
