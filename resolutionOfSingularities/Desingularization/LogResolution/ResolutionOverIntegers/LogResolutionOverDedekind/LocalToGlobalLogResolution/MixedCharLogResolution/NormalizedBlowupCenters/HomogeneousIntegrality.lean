import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.TorusAction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses DirectSum
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

theorem mem_normalization_iff_isIntegral {A : Subalgebra k K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem piece_coe_mem_of_isHomogeneous {A : Subalgebra k K} (hA : G.IsHomogeneous A) (r : DirectSumPieces G) (hr : inclusion G r ∈ A) (a : Fin j → ℤ) :
    ((r a : G.pc a) : K) ∈ A := by
  classical
  have h1 := hA (show inclusion G r ∈ Subalgebra.toSubmodule A from hr)
  obtain ⟨f, hf, hfr⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 h1
  set r' : DirectSumPieces G := ∑ l ∈ f.support, of (fun l => G.pc l) l ⟨f l, (Submodule.mem_inf.1 (hf l)).1⟩ with hr'
  have e : r' = r := by
    apply inclusion_injective G
    rw [← hfr, hr', map_sum]
    exact Finset.sum_congr rfl fun l _ => inclusion_of G l _
  rw [← e, hr', DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Subalgebra.sum_mem _ fun l _ => ?_
  by_cases hl : l = a
  · subst hl
    rw [DirectSum.of_eq_same]
    exact (Submodule.mem_inf.1 (hf l)).2
  · rw [DirectSum.of_eq_of_ne l a _ (Ne.symm hl)]
    exact A.zero_mem

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsHomogeneous
