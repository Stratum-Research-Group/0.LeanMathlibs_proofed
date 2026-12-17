import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitLocusLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
open scoped BigOperators
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_dominates {R R' : Subalgebra k K} (hd : Dominates R' R) {x : K} (hx : x ∈ R) (hu : IsUnitIn R' x) : IsUnitIn R x := by
  refine ⟨hx, hu.2.1, ?_⟩
  by_contra hn
  exact (hd.2 ⟨hx, fun h => hn h.2.2⟩).2 hu

theorem eq_of_dominates_of_le {A' R R' : Subalgebra k K} (hR' : R' ∈ spec A') (hd : Dominates R' R) (hA'R : A' ≤ R) : R' = R := by
  obtain ⟨P, hP, rfl⟩ := hR'
  refine le_antisymm ?_ hd.1
  apply Algebra.adjoin_le
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact hA'R hx
  · have hbR : (b : K) ∈ R := hA'R b.2
    have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext (by rw [h]; rfl)]; exact P.zero_mem)
    have hbU' : IsUnitIn (localizationAt A' P) (b : K) :=
      ⟨Algebra.subset_adjoin (Or.inl b.2), hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
    exact (isUnitIn_of_dominates hd hbR hbU').2.2

theorem unitMonomial_sum_smul_mem {O : Subalgebra k K} {r n : ℕ} (e : Fin r → Kˣ) (t : Fin n → Fin r → ℤ) (c : Fin n → ℤ)
    (hc : ∀ l, 0 ≤ c l) (ht : ∀ l, unitMonomial e (t l) ∈ O) : unitMonomial e (∑ l, c l • t l) ∈ O := by
  classical
  have key : ∀ s : Finset (Fin n), unitMonomial e (∑ l ∈ s, c l • t l) ∈ O := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [Finset.sum_empty, unitMonomial_zero]
      exact O.one_mem
    · intro l s hl ih
      rw [Finset.sum_insert hl, unitMonomial_add, unitMonomial_zsmul]
      refine O.mul_mem ?_ ih
      rw [← Int.toNat_of_nonneg (hc l), zpow_natCast]
      exact O.pow_mem (ht l) _
  exact key Finset.univ

theorem isUnitIn_prod {O : Subalgebra k K} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, IsUnitIn O (g i)) :
    IsUnitIn O (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitIn_one O
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionBlowup
