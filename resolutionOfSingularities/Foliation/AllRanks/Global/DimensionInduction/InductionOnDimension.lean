import Foliation.AllRanks.Global.DimensionInduction.Statement
import Foliation.Curves.GlobalStep.LocalStructureInduction
import Foliation.Curves.GlobalStep.PointDimensionBound
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem one_mem_beta_generic (ff : FrameData K F X π) : (1 : K) ∈ ff.β ff.ξ := by
  refine ⟨ff.ξ.one_mem, fun R' _ h1 h2 h3 => ?_⟩
  rw [le_antisymm h2 h1] at h3
  exact absurd ff.mem_adaptedNbhd h3

theorem not_overB_generic (ff : FrameData K F X π) : ¬ ff.IsOverResidualLocus ff.ξ := fun h =>
  h (Submodule.subset_span ⟨ff.ξ, ff.hξ, ⟨le_rfl, subset_rfl⟩, one_mem_beta_generic ff⟩)

theorem generic_mem_of_isFrameBlowupModel [Desingularization.PerfectBaseField k] (ff : FrameData K F X π) {W₁ : Model k K} (h : IsFrameBlowupModel ff.model ff.β W₁) :
    ff.ξ ∈ W₁ := by
  obtain ⟨J, ⟨hJi, hJc⟩, rfl⟩ := h
  refine ((ChartProperties.normalizedBlowupChartDescription k).of_princ ff.isNormalVariety hJi ff.hξ).2 ⟨1, ?_⟩
  obtain ⟨-, n, hn⟩ := hJc ff.ξ ff.hξ (one_mem_beta_generic ff)
  rw [one_pow, Seeing.spanIn_isCoherentIdeal_eq ff.isNormalVariety hJi ff.hξ] at hn
  have hsub := Seeing.isCoherentIdeal_subset ff.isNormalVariety hJi ff.hξ
  ext f
  constructor
  · intro hf
    have hfξ : f ∈ ff.ξ := Set.mem_of_subset_of_mem hsub hf
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hfξ⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · intro hf
    rw [← Seeing.spanIn_isCoherentIdeal_eq ff.isNormalVariety hJi ff.hξ]
    exact (Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span hn))) hf

theorem ringKrullDim_lt_inner (hS : FoliationSetting K F X π) (ff ff₁ : FrameData K F X π) (hW₁ : IsFrameBlowupModel ff.model ff.β ff₁.model)
    (hle : ff₁.ξ ≤ ff.ξ) (hOB : ff.IsOverResidualLocus ff₁.ξ) : ringKrullDim ff.ξ < ringKrullDim ff₁.ξ := by
  have : CharZero k := hS.2.1
  haveI := perfectBaseField_of_charZero k
  have hne : ff₁.ξ ≠ ff.ξ := fun h => not_overB_generic ff (h ▸ hOB)
  exact ringKrullDim_lt_of_lt ff₁.isNormalVariety ff₁.hξ (generic_mem_of_isFrameBlowupModel ff hW₁) hle hne

theorem existsListedPieceByDimensionInduction : ExistsListedPieceByDimensionInduction K F X π := by
  intro hE hL hEnd hS
  have : CharZero k := hS.2.1
  haveI := perfectBaseField_of_charZero k
  obtain ⟨N, hN⟩ := pointKrullDimBounded k K
  have key : ∀ n : ℕ, ∀ ff : FrameData K F X π, N - krullDimTrunc N ff.ξ ≤ n →
      ∃ (W' V : Model k K) (La : DivisorList k K), IsListedPieceOnModel K F X π ff W' V La := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ff hn
      by_cases hB : ff.residualLocus = ∅
      · exact ⟨_, _, _, hE hS ff hB⟩
      · have hBne : ff.residualLocus.Nonempty := Set.nonempty_iff_ne_empty.2 hB
        refine hEnd hS ff hBne (hL hS ff hBne (fun ff₁ hW₁ hle hOB => ?_))
        have hdim := ringKrullDim_lt_inner hS ff ff₁ hW₁ hle hOB
        have hb := hN ff₁.ξ (FrameOfVariety.isPoint_of_mem_isVariety ff₁.isNormalVariety ff₁.hξ)
        have hlt := krullDimTrunc_lt hdim hb
        have hle' : krullDimTrunc N ff₁.ξ ≤ N := Nat.findGreatest_le N
        exact ih (N - krullDimTrunc N ff₁.ξ) (by omega) ff₁ le_rfl
  intro ff
  exact key _ ff le_rfl

end Foliation.AllRanks.Global.DimensionInduction
