import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasics
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates A B) (h2 : Desingularization.LogRegularModels.Dominates B C) : Desingularization.LogRegularModels.Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_mem_variety (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R1 R2 S : Subalgebra k K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Desingularization.LogRegularModels.Dominates S R1) (d2 : Desingularization.LogRegularModels.Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pull_eq_spanIn_of_dominates (hB : SubalgebraSpectrumProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R0 R : Subalgebra k K} (h0 : R0 ∈ X)
    (hR : IsLocalSubalgebra R) (hd : Desingularization.LogRegularModels.Dominates R R0) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.pullback X J R = Desingularization.LogRegularModels.spanIn R (J R0) := by
  unfold Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_mem_variety hB hX h1 h0 hR d1 hd] at hf
  · intro hf
    exact ⟨R0, h0, hd, hf⟩

theorem exists_dominated_of_mem_normalizedBlowup {X : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.normalizedBlowup X J) :
    ∃ R0 ∈ X, Desingularization.LogRegularModels.Dominates R R0 := by
  obtain ⟨R0, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R0, h0, hd⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.spanIn R A) = Desingularization.LogRegularModels.spanIn S A :=
  congrArg (fun N : Submodule S K => (N : Set K)) (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.span_coe_span_of_le h A)

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : Desingularization.LogRegularModels.spanIn R A ⊆ Desingularization.LogRegularModels.spanIn S A := by
  intro x hx
  rw [← spanIn_spanIn_of_le h]
  exact Submodule.subset_span hx

theorem mem_normalizedBlowup_normalizedBlowup_of_dominates (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hMo : NormalizedBlowupModelProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j)
    {I I' : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I) (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I') (hd : Desingularization.LogRegularModels.Dominates S R) :
    S ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X I) (Desingularization.LogRegularModels.pullback F.X I') := by
  have hX := F.var
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X I) (Desingularization.LogRegularModels.pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (Desingularization.LogRegularModels.normalizedBlowup F.X I) (Desingularization.LogRegularModels.normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (NormalizedBlowupModelProperties.isOpenSubspace_self hW) hI').1
  obtain ⟨R0, h0, d0⟩ := exists_dominated_of_mem_normalizedBlowup hR
  have hSl : IsLocalSubalgebra S := NormalizedBlowupModelProperties.isLocalSubalgebra_of_mem_variety hB hW' hS
  have hRl : IsLocalSubalgebra R := NormalizedBlowupModelProperties.isLocalSubalgebra_of_mem_variety hB hW hR
  have hSn : IsNormal S := (hB.pt (NormalizedBlowupModelProperties.isPoint_of_mem_variety hW' hS)).2.1
  have dS0 := dominates_trans hd d0
  obtain ⟨g, hg⟩ := (hN.var hX hI'.1).2.2.1 S hS
  have hprin : ∃ g, Desingularization.LogRegularModels.spanIn S (Desingularization.LogRegularModels.pullback F.X I' R) = Desingularization.LogRegularModels.spanIn S {g} := by
    refine ⟨g, ?_⟩
    rw [pull_eq_spanIn_of_dominates hB hX h0 hRl d0, ← hg, pull_eq_spanIn_of_dominates hB hX h0 hSl dS0]
    exact spanIn_spanIn_of_le hd.1 _
  obtain ⟨S', hS', dS'⟩ := hN.up hW hJ hR hSl hSn hd hprin
  have e1 := hN2.mul hX hI.1 hI'.1
  have e2 := (hN2.mul hX hI'.1 hI.1).1
  have hS'' : S' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup F.X I') (Desingularization.LogRegularModels.pullback F.X I) := by
    rw [← e2, ← e1.2, e1.1]
    exact hS'
  obtain ⟨S'', h'', d''⟩ := exists_dominated_of_mem_normalizedBlowup hS''
  have eS : S'' = S := eq_of_dominates_of_mem_variety hB hW' h'' hS hSl (dominates_trans dS' d'') (NormalizedBlowupModelProperties.dominates_refl S)
  have e3 : S' = S := le_antisymm dS'.1 (eS ▸ d''.1)
  rw [← e3]
  exact hS'

theorem exists_finite_mem_spec_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) (hMo : NormalizedBlowupModelProperties k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j)
    {I I' : Desingularization.LogRegularModels.IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I) (hS : S ∈ Desingularization.LogRegularModels.normalizedBlowup F.X I') (hd : Desingularization.LogRegularModels.Dominates S R) {T : Set K} (hT : T ⊆ R)
    (hPullbackEqSpan : Desingularization.LogRegularModels.pullback F.X I' R = Desingularization.LogRegularModels.spanIn R T) :
    ∃ T0 ⊆ T, T0.Finite ∧ ∃ s ∈ T0, s ≠ 0 ∧ S ∈ Desingularization.LogRegularModels.spec (normalizedBlowupChart R T0 s) := by
  have hW : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup F.X I) := (hN.var F.var hI.1).1
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X I) (Desingularization.LogRegularModels.pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (Desingularization.LogRegularModels.normalizedBlowup F.X I) (Desingularization.LogRegularModels.normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (NormalizedBlowupModelProperties.isOpenSubspace_self hW) hI').1
  obtain ⟨T0, h0, hf, he⟩ := hB.fin_span (hB.pt (NormalizedBlowupModelProperties.isPoint_of_mem_variety hW hR)).2.2.2.1 hT
  obtain ⟨s, hs, hs0, hsp⟩ := (hN.at_pt (R' := S) hW hJ hR (hPullbackEqSpan.trans he.symm)).1
    ⟨mem_normalizedBlowup_normalizedBlowup_of_dominates hB hN hN2 hMo F hI hI' hR hS hd, hd.1⟩
  exact ⟨T0, h0, hf, s, hs, hs0, hsp⟩

end NormalizedBlowupCharts
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
