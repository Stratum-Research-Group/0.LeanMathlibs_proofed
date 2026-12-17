import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOverSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormGeneratedOnChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def extendOffBoundary (π J : IdealSheaf k K) : IdealSheaf k K :=
  fun R => {x | ((1 : K) ∈ π R ∧ x ∈ R) ∨ ((1 : K) ∉ π R ∧ x ∈ J R)}

theorem extendOffBoundary_of_one_mem {π J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∈ π R) : extendOffBoundary π J R = (R : Set K) := by
  ext x; simp only [extendOffBoundary, Set.mem_ofPred_eq, SetLike.mem_coe]; tauto

theorem extendOffBoundary_of_one_not_mem {π J : IdealSheaf k K} {R : Subalgebra k K} (h : (1 : K) ∉ π R) : extendOffBoundary π J R = J R := by
  ext x; simp only [extendOffBoundary, Set.mem_ofPred_eq]; tauto

theorem spanIn_eq_of_one_mem {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) (h1 : (1 : K) ∈ spanIn R S) :
    spanIn R S = (R : Set K) := by
  apply le_antisymm (α := Set K)
  · rw [← ExistsIdealOfLocalRootsOfMaxNorm.spanIn_one R]
    intro x hx
    simp only [spanIn, SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 (fun s hs => ?_) hx
    have hs' : s ∈ spanIn R {(1 : K)} := by rw [ExistsIdealOfLocalRootsOfMaxNorm.spanIn_one]; exact hS hs
    exact hs'
  · intro x hx
    have hmem : (⟨x, hx⟩ : R) • (1 : K) ∈ Submodule.span R S := Submodule.smul_mem _ _ h1
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at hmem
    exact hmem

theorem iSup_eq_of_forall_le (T : Finset K) (φ : K → ℝ) (hφ : ∀ x, 0 ≤ φ x) {g : K} (hg : g ∈ T) (hmax : ∀ f ∈ T, φ f ≤ φ g) :
    (⨆ f ∈ T, φ f) = φ g := by
  have hin : ∀ f : K, (⨆ (_ : f ∈ T), φ f) ≤ φ g := by
    intro f
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]; exact hmax f hf
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; exact hφ g
  apply le_antisymm
  · exact ciSup_le hin
  · have hb : BddAbove (Set.range fun f : K => ⨆ (_ : f ∈ T), φ f) :=
      ⟨φ g, by rintro _ ⟨f, rfl⟩; exact hin f⟩
    refine le_trans ?_ (le_ciSup hb g)
    rw [ciSup_pos hg]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormGeneratedOnChart
