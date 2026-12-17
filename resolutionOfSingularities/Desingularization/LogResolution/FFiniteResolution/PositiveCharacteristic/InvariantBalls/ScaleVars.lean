import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.DirectionHypotheses
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem exists_eq_aeval_div_aeval (i : K →ₐ[k] K') (μ : ι → K') (hV : IsPureTranscendentalBy i μ) (y : K') :
    ∃ P Q : MvPolynomial ι i.fieldRange, y = MvPolynomial.aeval μ P / MvPolynomial.aeval μ Q := by
  have hy : y ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range μ) := by
    rw [hV.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hy
  have hle : Algebra.adjoin k (Set.range i ∪ Set.range μ) ≤
      ((MvPolynomial.aeval μ : MvPolynomial ι i.fieldRange →ₐ[i.fieldRange] K').range.restrictScalars k) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨MvPolynomial.C ⟨i f, AlgHom.mem_fieldRange.mpr ⟨f, rfl⟩⟩, by simp⟩
    · exact ⟨MvPolynomial.X b, by simp⟩
  have h1 := hle hr
  have h2 := hle hs
  simp only [Subalgebra.mem_restrictScalars, AlgHom.mem_range] at h1 h2
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  exact ⟨P, Q, by rw [← hP, ← hQ]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
