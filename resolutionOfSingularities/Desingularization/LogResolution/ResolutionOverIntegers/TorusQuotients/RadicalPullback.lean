import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorModelDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpanInAndPointValues
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorusGrading
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isUnitIn_of_dominates {S R : Subalgebra k K} (hd : Dominates S R) {x : K} (hx : x ∈ R) (hu : IsUnitIn S x) : IsUnitIn R x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem pow_mem_piece {j : ℕ} (G : TorusGrading k K j) {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) :
    x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem prod_mem_pow {R : Subalgebra k K} {P : Submodule R K} :
    ∀ (n : ℕ) (s : Fin n → K), (∀ i, s i ∈ P) → ∏ i, s i ∈ P ^ n := by
  intro n
  induction n with
  | zero =>
    intro s _
    rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, Submodule.mem_one]
    exact ⟨1, by simp⟩
  | succ n ih =>
    intro s hs
    rw [Fin.prod_univ_castSucc, pow_succ]
    exact Submodule.mul_mem_mul (ih _ (fun i => hs _)) (hs _)

theorem radicalIn_spanIn {R : Subalgebra k K} {S : Set K} : radicalIn R (spanIn R S) = radicalIn R S := by
  unfold radicalIn
  rw [spanIn_spanIn_of_le le_rfl]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem spanIn_image_subset_radicalIn_pullToExtension (hv : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {π J : IdealSheaf k K}
    (hcos : ∀ R ∈ X, π R ⊆ radicalIn R (J R)) {R' : Subalgebra k K'} (hl : IsLocalSubalgebra R') {Rx : Subalgebra k K}
    (hRx : Rx ∈ X) (hdx : Dominates (comapBase (K := K) R') Rx) :
    spanIn R' (algebraMap K K' '' π Rx) ⊆ radicalIn R' (pullToExtension X J R') := by
  rw [pullToExtension_eq_spanIn_image_of_isNormalVariety hv hX hl hRx hdx, radicalIn_spanIn]
  refine CubeExtension.spanIn_subset_radicalIn ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hfR, n, hn⟩ := hcos Rx hRx hf
  refine ⟨hdx.1 hfR, n, ?_⟩
  rw [← map_pow]
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hdx.1 hn

theorem pullToExtension_eq_spanIn_singleton_of_eq (hv : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K} {R' : Subalgebra k K'}
    (hl : IsLocalSubalgebra R') {Rw : Subalgebra k K} (hRw : Rw ∈ X) (hdw : Dominates (comapBase (K := K) R') Rw) {m : K}
    (hm : J Rw = spanIn Rw {m}) : pullToExtension X J R' = spanIn R' {algebraMap K K' m} := by
  rw [pullToExtension_eq_spanIn_image_of_isNormalVariety hv hX hl hRw hdw, hm, spanIn_image_spanIn_eq_spanIn_image hdw.1, Set.image_singleton]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
