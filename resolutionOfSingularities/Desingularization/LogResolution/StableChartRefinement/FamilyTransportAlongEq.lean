import Desingularization.LogResolution.StableChartRefinement.FlowExtension
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.ValuationCharts.RationalRankTrdeg
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureSubfield
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StabilizingChartTheoremCorankSucc
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_fin_append {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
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

theorem adjoinTuple_adjoinTuple_eq_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_fin_append]

theorem adjoinTuple_singleton (L : IntermediateField k Ω) (u : Ω) : adjoinTuple L ![u] = L ⊔ k⟮u⟯ := by
  simp only [adjoinTuple]
  congr 2
  ext x
  simp [eq_comm]

theorem corankPos_of_corank_pos (K : IntermediateField k Ω) (h : 0 < corank κg K) : CorankPos κg K := h

theorem mem_henselizationOver_of_mem {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) :
    f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) F :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

def familyOfEq {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) :
    AutomorphismFamily κg K' a where
  g := Φ.g
  iso := Φ.iso
  apply_param_eq := Φ.apply_param_eq
  hens_eq := by subst h; exact Φ.hens_eq
  linked := Φ.linked

@[simp] theorem familyOfEq_toAlgEquiv {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : AutomorphismFamily κg K a) : (familyOfEq h Φ).g = Φ.g := rfl

theorem hasGroupLaw_familyOfEq {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω}
    (Φ : AutomorphismFamily κg K a) (hΦ : Φ.HasGroupLaw) : (familyOfEq h Φ).HasGroupLaw := by
  subst h
  exact hΦ

end StabilizingChartTheoremCorankSucc

namespace StabilizingChartTheoremCorankSucc
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}

theorem nonempty_entireAdditiveData_of_fieldEq {K K' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} (h : K = K') {N : ℕ}
    {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (Φ : AutomorphismFamily κg K a) {j₀ : Fin N} (sd : AdditiveWords.EntireAdditiveFamilyData Φ j₀) :
    Nonempty (AdditiveWords.EntireAdditiveFamilyData (familyOfEq h Φ) j₀) := by
  subst h
  exact ⟨sd⟩

end StabilizingChartTheoremCorankSucc
end Desingularization.LogResolution.PushedBall
