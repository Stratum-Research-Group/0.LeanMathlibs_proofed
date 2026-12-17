import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FlowExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariableOfGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleRestriction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace StabilizingGaussExtensionCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    Set.range (Fin.append T u) = Set.range T ∪ Set.range u := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp⟩
    · exact ⟨Fin.natAdd j i, by simp⟩

theorem adjoinParams_adjoinParams (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinParams (adjoinParams K₀ T) u = adjoinParams K₀ (Fin.append T u) := by
  simp only [adjoinParams]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]

theorem adjoinParams_singleton (L : IntermediateField k Ω) (u : Ω) : adjoinParams L ![u] = L ⊔ k⟮u⟯ := by
  simp only [adjoinParams]
  congr 2
  ext x
  simp [eq_comm]

theorem hasPositiveCorank_of_corank_pos (K : IntermediateField k Ω) (h : 0 < corank K) : HasPositiveCorank (normValuation Ω) K := by
  unfold corank at h
  unfold HasPositiveCorank
  have hfin : Algebra.trdeg k K < Cardinal.aleph0 := by
    by_contra hc
    push Not at hc
    rw [Cardinal.toNat_apply_of_aleph0_le hc] at h
    simp at h
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hm] at h ⊢
  simp only [Cardinal.toNat_natCast] at h
  exact_mod_cast (by omega : _root_.Desingularization.SemistableReduction.TerminalPresentations.rationalRank k (_root_.Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) + _root_.Desingularization.SemistableReduction.TerminalPresentations.residueTrdeg k (_root_.Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) < m)

theorem trdeg_finite_of_corank_pos (K : IntermediateField k Ω) (h : 0 < corank K) :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  unfold corank at h
  by_contra hc
  push Not at hc
  rw [Cardinal.toNat_apply_of_aleph0_le hc] at h
  simp at h

theorem hasMonomialLocalUniformization_of_everywhere {K₀ : IntermediateField k Ω} (h : HasMonomialLocalUniformizationEverywhere (normValuation Ω) K₀) : HasMonomialLocalUniformization (normValuation Ω) K₀ := by
  have := h K₀.val
  rwa [IntermediateField.fieldRange_val] at this

theorem mem_henselization_of_mem {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ henselization (normValuation Ω) F := by
  refine ⟨?_, fun ε hε => ⟨f, hf, by simpa using hε⟩⟩
  have : IsSeparable F (algebraMap F Ω ⟨f, hf⟩) := isSeparable_algebraMap _
  simpa using this

def familyCast {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) :
    ParameterFamily K' a where
  g := Φ.g
  iso := Φ.iso
  map_param := Φ.map_param
  hens_eq := by subst h; exact Φ.hens_eq

@[simp] theorem familyCast_aut {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : ParameterFamily K a) : (familyCast h Φ).g = Φ.g := rfl

theorem familyCast_hasGroupLaw {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : ParameterFamily K a) (hΦ : Φ.HasGroupLaw) : (familyCast h Φ).HasGroupLaw := by
  subst h
  exact hΦ

end StabilizingGaussExtensionCorankSucc

namespace StabilizingGaussExtensionCorankSucc
variable {k κ : Type u} [Field k] [Field κ] [Algebra k (AbsorbingWords.RealHahnSeriesField κ)]

theorem nonempty_startingFamilyData_cast {K K' : IntermediateField k (AbsorbingWords.RealHahnSeriesField κ)} (h : K = K') {N : ℕ} {a : Fin N → AbsorbingWords.RealHahnSeriesField κ}
    (Φ : ParameterFamily K a) {j₀ : Fin N} (sd : AbsorbingWords.StartingFamilyData Φ j₀) : Nonempty (AbsorbingWords.StartingFamilyData (familyCast h Φ) j₀) := by
  subst h
  exact ⟨sd⟩

end StabilizingGaussExtensionCorankSucc
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
