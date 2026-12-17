import Foliation.AllRanks.Global.FieldCriterion.ComplementOfBUnchanged
import Foliation.AllRanks.Global.EtaleSpreading.BadLocusIsFrame
import Foliation.Curves.GlobalStep.PrincipalPullbackLemmas
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Compat.Algebra.BoundaryComponentValuation

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section GenJ1

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_rad_of_pow_mem {R : Subalgebra k L} {I : Set L} {f : L} (hf : f ∈ R) {n : ℕ} (h : f ^ n ∈ radical R I) :
    f ∈ radical R I := by
  obtain ⟨-, m, hm⟩ := h
  exact ⟨hf, n * m, by rw [pow_mul]; exact hm⟩

end GenJ1

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem cosuppInZOfCosuppOverBoundary : CosuppInZOfCosuppOverBoundary K F X π := by
  intro hS ff U i hU _hi hcos R hR
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := hS.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := hS.2.2.2.2.2.2.1
  have hUv : IsNormalVariety U := isNormalVariety_of_isFrameOpen K F X π ff hU ⟨R, hR⟩
  have hRl : IsLocalSubalgebra R := Curves.GlobalStep.Seeing.isLocalSubalgebra_of_mem_isVariety hUv hR
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_mem_W K F X π ff hU hR
  obtain ⟨J', -, -, hWeq, -⟩ := ff.isNormalizedBlowupModel
  have hR₀' := hR₀
  rw [hWeq] at hR₀'
  obtain ⟨R₁, hR₁, -, -, -, -, -, -, hd1⟩ := hR₀'
  have hdR1 : Dominates R R₁ := dominates_trans hd hd1
  have hpR : pullback X π R = spanIn R (π R₁) := Curves.GlobalStep.Seeing.pull_eq_spanIn hX π hR₁ hRl hdR1
  have hsubR : pullback X π R ⊆ (R : Set K) := Curves.GlobalStep.pull_subset_of_dominates' hX hπ hR₁ hRl hdR1
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · have h1β : (1 : K) ∈ pullback ff.model ff.β R := by
      apply Submodule.subset_span
      refine ⟨R₀, hR₀, hd, one_mem _, fun R' hR'W _ hξ hV' => ?_⟩
      have hmem : R' ∈ ff.residualLocus := ⟨⟨hR'W, hξ⟩, hV'⟩
      rw [hB] at hmem; exact absurd hmem (Set.notMem_empty _)
    obtain ⟨-, m, hm⟩ := hcos R hR h1β
    rw [one_pow] at hm
    intro f hf
    refine ⟨hsubR hf, 1, ?_⟩
    rw [pow_one]
    have h2 := Submodule.smul_mem (Submodule.span R (i R)) (⟨f, hsubR hf⟩ : R) hm
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h2
    exact h2
  · have hFr := ((EtaleSpreading.badLocusClosedInCentre K F X π) hS ff).2.2.2.2 hB
    have hW0 : pullback X π R₀ ⊆ radical R₀ (ff.β R₀) := hFr.2.2.2.1 R₀ hR₀
    have hpβ : pullback ff.model ff.β R = spanIn R (ff.β R₀) := Curves.GlobalStep.Seeing.pull_eq_spanIn ff.isNormalVariety ff.β hR₀ hRl hd
    rw [hpR]
    apply ToricResolution.MonomialGenerators.spanIn_subset_radical
    intro f hf
    have hf0 : f ∈ pullback X π R₀ := Submodule.subset_span ⟨R₁, hR₁, hd1, hf⟩
    obtain ⟨hfR₀, n, hn⟩ := hW0 hf0
    have hn' : f ^ n ∈ pullback ff.model ff.β R := by
      rw [hpβ]; exact Curves.GlobalStep.FrameOfVariety.spanIn_mono hd.1 hn
    exact mem_rad_of_pow_mem (hd.1 hfR₀) (hcos R hR hn')

end Foliation.AllRanks.Global.FieldCriterion
