import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.HomogeneousDenominators
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.NormalizedBlowupDenominator
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

namespace PiecePowers

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem pow_mem_piece {j : ℕ} (G : TorusGrading k L j) {g : L} {e : Fin j → ℤ} (hg : g ∈ G.pc e) :
    ∀ m : ℕ, g ^ m ∈ G.pc (m • e)
  | 0 => by simpa using G.one
  | m + 1 => by
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ (pow_mem_piece G hg m) hg

end PiecePowers

open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.AwaySubalgebra Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.PiecePowers in
theorem gradedNormalizedBlowupDenominator_of_homogeneousLocalizationFraction (k : Type u) [CommRing k] (hC : HomogeneousLocalizationFraction k) : GradedNormalizedBlowupDenominator k := by
  intro L _ _ j G Ag R1 S g hT _ hSA hSd hgS hg0 hBinv hR1 h hh l' hl'
  have hgT : g ∈ Ag := hSA hgS
  set A := Algebra.adjoin k ((Ag : Set L) ∪ (fun f => f / g) '' S) with hA
  have hTA : Ag ≤ A := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAS : A ≤ AwaySubalgebra.awaySubalgebra Ag g hgT := by
    rw [hA]
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by rw [pow_one, div_mul_cancel₀ f hg0]; exact hSA hf⟩
  have hBS : ToricExtension.normalization A ≤ AwaySubalgebra.awaySubalgebra Ag g hgT := by
    unfold ToricExtension.normalization
    exact Algebra.adjoin_le fun x hx => mem_awaySubalgebra_of_isIntegral hgT hT hTA hAS hx
  obtain ⟨P, hP, rfl⟩ := hR1
  obtain ⟨y, hyB, t, ht, ls, hy, htl, rfl⟩ := hC L G _ P hP hBinv h hh l' hl'
  obtain ⟨e, he⟩ := hSd g hgS
  obtain ⟨m1, h1⟩ := hBS hyB
  obtain ⟨m2, h2⟩ := hBS t.2
  set m := m1 + m2
  have hgm : g ^ m ≠ 0 := pow_ne_zero _ hg0
  refine ⟨y * g ^ m, mul_pow_mem_of_le hgT (Nat.le_add_right _ _) h1, (t : L) * g ^ m,
    mul_pow_mem_of_le hgT (Nat.le_add_left _ _) h2, ls + m • e, m, ?_, ?_, (mul_div_mul_right _ _ hgm).symm, ?_⟩
  · rw [← add_assoc]
    exact G.mul _ _ _ _ hy (pow_mem_piece G he m)
  · exact G.mul _ _ _ _ htl (pow_mem_piece G he m)
  · rw [mul_div_cancel_right₀ _ hgm]
    exact TrivialSeminorm.isUnitIn_localizationAt ht

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
