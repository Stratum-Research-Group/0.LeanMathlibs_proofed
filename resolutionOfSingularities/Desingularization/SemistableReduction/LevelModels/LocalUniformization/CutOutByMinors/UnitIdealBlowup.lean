import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.NormalizedBlowupDomination
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
universe u

namespace LocalizationPreservesStructure
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isPrincipalAt_one (R : Subalgebra vk.integer K) : IsPrincipalAt (oneIdeal : IdealSheaf vk K) R := by
  refine ⟨1, Set.ext fun x => ?_⟩
  show x ∈ R ↔ x ∈ Submodule.span R {(1 : K)}
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx; exact ⟨⟨x, hx⟩, by show x * 1 = x; exact mul_one x⟩
  · rintro ⟨a, rfl⟩; show (a : K) * 1 ∈ R; rw [mul_one]; exact a.2

theorem normalizedBlowup_one (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) (hN : NormalizedBlowupProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X)
    {π : IdealSheaf vk K} (hπ : IsCoherentIdealSheaf X π) : normalizedBlowup X oneIdeal = X := by
  have h1 : IsCoherentIdealSheaf X oneIdeal := (hI.ops hπ hπ).2.2.2.2
  have hin : ∀ R ∈ X, R ∈ normalizedBlowup X oneIdeal := fun R hR => (hN.of_princ hX h1 hR).2 (isPrincipalAt_one R)
  refine Set.ext fun R => ⟨fun hR => ?_, hin R⟩
  obtain ⟨hRl, R₁, hR₁, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
  have : R = R₁ := hV.dom_eq (hN.var hX h1).1 hR (hin R₁ hR₁) hRl (dominates_refl R) hd
  exact this ▸ hR₁

theorem mem_integralClosureIdeal_of_mem (hIc : IntegralClosureOfIdealProperties vk) {R : Subalgebra vk.integer K} {I : Set K} {f : K} (hf : f ∈ I) : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R I :=
  (hIc.span).2.2.1 (Submodule.subset_span hf)

end LocalizationPreservesStructure

theorem of_normalizedBlowupProperties {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk)
    (hIc : IntegralClosureOfIdealProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hM : ModelProperties vk) (hStableIdealBasicProperties : GlobalPrincipalization.StableIdealBasicProperties vk)
    (hLF : CubeTowers.LocalizationProperties vk) : ExtendStableIdealFromOpen vk := by
  intro A F' c' hL I' hI'
  obtain ⟨-, -, -, hpull, -, -, -⟩ := hLF A oneIdeal F' c' hL
  have hop : IsOpenSubspace F'.X A.variety := by
    have := hL.op; rwa [normalizedBlowup_one hB hV hI hN A.F.var A.F.idl] at this
  have hne : F'.X.Nonempty := ⟨⊤, hV.top F'.var⟩
  have hinv : A.F.G.IsCoveredByHomogeneousCharts F'.X := hL.G_eq ▸ F'.inv
  have hqI : A.F.IsAdmissibleIdeal F'.X I' := by
    refine ⟨hI'.1.1, hL.G_eq ▸ hI'.1.2.1, fun R hR => ?_⟩
    have h := hI'.1.2.2 R hR
    rwa [(hpull R (isLocalSubalgebra_of_mem_variety hB hV F'.var hR) ⟨R, hR, dominates_refl R⟩).1] at h
  have hmX : A.F.IsAdmissibleBlowup A.variety := (hM.self A.F).1
  have hq : A.F.IsAdmissibleIdeal F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I') := (hM.qops hmX hop hqI hqI).2.2.2
  obtain ⟨hqc, hceq⟩ := hM.closeUp A.K A.j A.F A.variety F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I') hmX hop hne hinv hq
  have hSS' : ∀ m' ∈ c'.M, m'.StrictlyStabilizesIdeal F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I') :=
    ((hStableIdealBasicProperties A.K A.j F' F'.X F'.X c' (hM.self F').1 (isOpenSubspace_self hV F'.var) F'.inv).1 I' hI').2
  have hSS : ∀ m ∈ A.c.M, m.StrictlyStabilizesIdeal F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I') := by
    intro m hm R hR p hp
    obtain ⟨m', hm', hmm⟩ := forall₂_exists_of_mem_left hL.lifts m hm
    exact hSS' m' hm' R hR p (hmm R hR ▸ hp)
  have hSSX := (hStableIdealBasicProperties A.K A.j A.F A.variety A.variety A.c hmX (isOpenSubspace_self hV A.F.var) A.F.inv).2.1 F'.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal I')
    hop hne hinv hq hSS
  refine ⟨⟨hqc, fun m hm R hR p hp f hf => fun d => mem_integralClosureIdeal_of_mem hIc (hSSX m hm R hR p hp f hf d)⟩,
    fun R hR => hceq R hR, ?_⟩
  rw [← (hN.res A.F.var hqc.1 hop).1, hN.congr hceq]
  refine hN2.icl F'.var hI'.1.1 (hIc.idl hI'.1.1) fun R _ => ?_
  exact ((hIc.span).2.2.2).symm

end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
