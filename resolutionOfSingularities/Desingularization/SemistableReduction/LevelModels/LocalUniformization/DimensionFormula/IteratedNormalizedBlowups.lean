import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AdmissibleIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra vk.integer K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_dominates (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} (hW : IsSeparatedVariety W) {R1 R2 S : Subalgebra vk.integer K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pullback_eq_span_of_dominates (hB : SpecLocalizationProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R0 R : Subalgebra vk.integer K} (h0 : R0 ∈ X)
    (hR : IsLocalSubalgebra R) (hd : Dominates R R0) (J : IdealSheaf vk K) : pullback X J R = span R (J R0) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_dominates hB hX h1 h0 hR d1 hd] at hf
  · intro hf
    exact ⟨R0, h0, hd, hf⟩

theorem exists_dominates_of_mem_normalizedBlowup {X : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (h : R ∈ normalizedBlowup X J) :
    ∃ R0 ∈ X, Dominates R R0 := by
  obtain ⟨R0, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R0, h0, hd⟩

theorem span_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) : span S (span R A) = span S A :=
  congrArg (fun N : Submodule S K => (N : Set K)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.span_span_of_le h A)

theorem span_subset_span_of_le {R S : Subalgebra vk.integer K} (h : R ≤ S) (A : Set K) : span R A ⊆ span S A := by
  intro x hx
  rw [← span_span_of_le h]
  exact Submodule.subset_span hx

theorem mem_normalizedBlowup_normalizedBlowup (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hMo : ModelProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j)
    {I I' : IdealSheaf vk K} {R S : Subalgebra vk.integer K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) :
    S ∈ normalizedBlowup (normalizedBlowup F.X I) (pullback F.X I') := by
  have hX := F.var
  have hW : IsSeparatedVariety (normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : IsSeparatedVariety (normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hJ : IsCoherentIdealSheaf (normalizedBlowup F.X I) (pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hW) hI').1
  obtain ⟨R0, h0, d0⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have hSl : IsLocalSubalgebra S := ModelProperties.isLocalSubalgebra_of_isSeparatedVariety hB hW' hS
  have hRl : IsLocalSubalgebra R := ModelProperties.isLocalSubalgebra_of_isSeparatedVariety hB hW hR
  have hSn : IsNormal S := (hB.pt (ModelProperties.isPoint_of_isSeparatedVariety hW' hS)).2.1
  have dS0 := dominates_trans hd d0
  obtain ⟨g, hg⟩ := (hN.var hX hI'.1).2.2.1 S hS
  have hprin : ∃ g, span S (pullback F.X I' R) = span S {g} := by
    refine ⟨g, ?_⟩
    rw [pullback_eq_span_of_dominates hB hX h0 hRl d0, ← hg, pullback_eq_span_of_dominates hB hX h0 hSl dS0]
    exact span_span_of_le hd.1 _
  obtain ⟨S', hS', dS'⟩ := hN.up hW hJ hR hSl hSn hd hprin
  have e1 := hN2.mul hX hI.1 hI'.1
  have e2 := (hN2.mul hX hI'.1 hI.1).1
  have hS'' : S' ∈ normalizedBlowup (normalizedBlowup F.X I') (pullback F.X I) := by
    rw [← e2, ← e1.2, e1.1]
    exact hS'
  obtain ⟨S'', h'', d''⟩ := exists_dominates_of_mem_normalizedBlowup hS''
  have eS : S'' = S := eq_of_dominates_of_dominates hB hW' h'' hS hSl (dominates_trans dS' d'') (ModelProperties.dominates_refl S)
  have e3 : S' = S := le_antisymm dS'.1 (eS ▸ d''.1)
  rw [← e3]
  exact hS'

theorem exists_finite_subset_mem_spec_chart (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hMo : ModelProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j)
    {I I' : IdealSheaf vk K} {R S : Subalgebra vk.integer K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) {T : Set K} (hT : T ⊆ R)
    (hPullbackEqSpan : pullback F.X I' R = span R T) :
    ∃ T0 ⊆ T, T0.Finite ∧ ∃ s ∈ T0, s ≠ 0 ∧ S ∈ spec (normalizedBlowupChart R T0 s) := by
  have hW : IsSeparatedVariety (normalizedBlowup F.X I) := (hN.var F.var hI.1).1
  have hJ : IsCoherentIdealSheaf (normalizedBlowup F.X I) (pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hW) hI').1
  have hfin : ∃ T' : Set K, T'.Finite ∧ span R T' = span R T := by
    obtain ⟨s, -, -, hs, hWs⟩ := hW.1
    have hRm : R ∈ ⋃ A ∈ s, spec A := by
      rw [← hWs]
      exact hR
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hRm
    have hAW : spec A ⊆ normalizedBlowup F.X I := by
      rw [hWs]
      exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
    obtain ⟨S0, hS0f, -, -, hS0⟩ := hJ A (hs A hA) hAW
    exact ⟨S0, hS0f, (hS0 R hRA).symm.trans hPullbackEqSpan⟩
  obtain ⟨T0, h0, hf, he⟩ := hB.fin_span hfin hT
  obtain ⟨s, hs, hs0, hsp⟩ := (hN.at_pt (R' := S) hW hJ hR (hPullbackEqSpan.trans he.symm)).1
    ⟨mem_normalizedBlowup_normalizedBlowup hB hN hN2 hMo F hI hI' hR hS hd, hd.1⟩
  exact ⟨T0, h0, hf, s, hs, hs0, hsp⟩

end NormalizedBlowupCharts
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
