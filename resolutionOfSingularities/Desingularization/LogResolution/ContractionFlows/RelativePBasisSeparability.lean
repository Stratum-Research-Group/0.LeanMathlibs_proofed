import Desingularization.LogResolution.ContractionFlows.ConstantNormEvaluation
import Desingularization.LogResolution.ContractionFlows.PBasisReindexing
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k M : Type u} [Field k] [Field M] [Algebra k M]

lemma isSeparatingBasis_of_isRelativePBasis_bot [PerfectField k] {n : ℕ} {y : Fin n → M}
    (h : IsRelativePBasis (⊥ : IntermediateField k M) y) : IsSeparatingBasis k y :=
  Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.isPBasis_of_isRelativePBasis_bot h

lemma isRelativePBasis_comp_equiv {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {B : IntermediateField k M} {y : ι → M} (h : IsRelativePBasis B y)
    (e : ι' ≃ ι) : IsRelativePBasis B (y ∘ e) := by
  obtain ⟨l, tb, hB, hP⟩ := h
  refine ⟨l, tb, hB, ?_⟩
  have h2 := Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.isPBasis_comp_equiv hP ((Equiv.refl (Fin l)).sumCongr e)
  have he : Sum.elim tb y ∘ ((Equiv.refl (Fin l)).sumCongr e) = Sum.elim tb (y ∘ e) := by
    funext x
    rcases x with x | x <;> rfl
  rwa [he] at h2

end

section
variable {n j : ℕ}

def baseSumVerticalEquiv (hj : j ≤ n) : Fin n ≃ Desingularization.NonarchimedeanAnalysis.FinBelow n j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun a := if h : (a : ℕ) < j then .inl ⟨a, h⟩ else .inr ⟨a, not_lt.1 h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv a := by
    by_cases h : (a : ℕ) < j <;> simp [h]
  right_inv x := by
    rcases x with ⟨a, h⟩ | ⟨a, h⟩
    · simp [h]
    · simp [not_lt.2 h]

def baseIndexEquiv (hj : j ≤ n) : Fin j ≃ {a : Fin n // (a : ℕ) < j} where
  toFun m := ⟨Fin.castLE hj m, m.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv m := rfl
  right_inv a := rfl

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
