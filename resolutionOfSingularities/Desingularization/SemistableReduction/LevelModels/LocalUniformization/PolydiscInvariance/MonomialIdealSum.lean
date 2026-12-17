import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.EmptyChain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {A B : LocalizedFrame vk} (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (J : (ι → ℕ) → IdealSheaf vk A.K)

def monomialValue (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem span_image_mul_monomialValue (R : Subalgebra vk.integer B.K) (a : ι → ℕ) :
    span R ((fun g => g * monomialValue v a) '' pullbackIdeal i A.variety (J a) R) = idealMul (pullbackIdeal i A.variety (J a)) (principalIdeal (monomialValue v a)) R := by
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    rintro x ⟨g, hg, rfl⟩
    exact subset_span R _ ⟨g, hg, monomialValue v a, subset_span R _ rfl, rfl⟩
  · apply span_subset_span_of_subset_span
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton_iff.1 hx2
    have hre : x1 * (r * monomialValue v a) = (r * x1) * monomialValue v a := by ring
    rw [hre]
    exact subset_span R _ ⟨r * x1, mul_mem_span hr hx1, rfl⟩

theorem monomialIdealSum_singleton (R : Subalgebra vk.integer B.K) (a : ι → ℕ) :
    monomialIdealSum A B i v {a} J R = idealMul (pullbackIdeal i A.variety (J a)) (principalIdeal (monomialValue v a)) R := by
  unfold monomialIdealSum
  rw [← span_image_mul_monomialValue]
  congr 1
  ext x; simp [monomialValue]

theorem monomialIdealSum_cons (R : Subalgebra vk.integer B.K) (a : ι → ℕ) (D : Finset (ι → ℕ)) (h : a ∉ D) :
    monomialIdealSum A B i v (Finset.cons a D h) J R = idealAdd (idealMul (pullbackIdeal i A.variety (J a)) (principalIdeal (monomialValue v a))) (monomialIdealSum A B i v D J) R := by
  show span R _ = span R (_ ∪ _)
  rw [← span_image_mul_monomialValue]
  apply Set.Subset.antisymm
  · apply span_subset_span_of_subset_span
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    rcases Finset.mem_cons.1 hd with rfl | hd
    · exact subset_span R _ (Or.inl (subset_span R _ hxd))
    · exact subset_span R _ (Or.inr (subset_span R _ (Set.mem_biUnion hd hxd)))
  · apply span_subset_span_of_subset_span
    rintro x (hx | hx)
    · refine span_subset_span_of_subset_span (fun y hy => subset_span R _ ?_) hx
      exact Set.mem_biUnion (Finset.mem_cons_self a D) hy
    · refine span_subset_span_of_subset_span (fun y hy => subset_span R _ ?_) hx
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨d, hd, hyd⟩ := hy
      exact ⟨d, Finset.mem_cons.2 (Or.inr hd), hyd⟩
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
