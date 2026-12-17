import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeDomination
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IdealIntegralClosureComap
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem spanIn_image_spanIn_eq_spanIn_image {R₀ : Subalgebra k K} {R' : Subalgebra k K'} (hle : R₀ ≤ comapBase (K := K) R') (S : Set K) :
    spanIn R' (algebraMap K K' '' spanIn R₀ S) = spanIn R' (algebraMap K K' '' S) := by
  apply Set.Subset.antisymm
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase hle hx
  · exact spanIn_mono (Set.image_mono subset_spanIn)

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {μ : K'} {U : PointSpace k K}

theorem image_boundaryIdeal_subset_spanIn_of_dominates_cube (hv : VarietyProperties k) (hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X)
    (hCU : ∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, ∃ Ru ∈ U, Dominates (comapBase (K := K) Rc) Ru)
    {R Rc : Subalgebra k K'} (hRc : Rc ∈ cube U (pullback F.X F.π) 1 μ) (hlc : IsLocalSubalgebra Rc) (hd : Dominates R Rc)
    {Rx : Subalgebra k K} (hRx : Rx ∈ F.X) (hdx : Dominates (comapBase (K := K) Rc) Rx) :
    algebraMap K K' '' F.π Rx ⊆ spanIn R {μ} := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨Ru, hRu, hdu⟩ := hCU Rc hRc
  obtain ⟨Rx', hRx', hdx'⟩ := hUX Ru hRu
  have e : Rx' = Rx := hv.dom_eq F.var hRx' hRx (CubeExtension.isLocalSubalgebra_comapBase hlc) (dominates_trans hdu hdx') hdx
  subst e
  have h1 : f ∈ idealPow (pullback F.X F.π) 1 Ru := by
    show f ∈ ((Submodule.span Ru (pullback F.X F.π Ru) ^ 1 : Submodule Ru K) : Set K)
    rw [pow_one]
    exact Submodule.subset_span (subset_spanIn ⟨Rx', hRx', hdx', hf⟩)
  have h2 : algebraMap K K' f ∈ pullToExtension U (idealPow (pullback F.X F.π) 1) Rc := subset_spanIn ⟨f, ⟨Ru, hRu, hdu, h1⟩, rfl⟩
  exact spanIn_mono_subalgebra hd.1 _ (hRc.2 h2)

variable {Z : PointSpace k K} {Fp : EquivariantBoundaryVariety k K' (j + 1)}

theorem pullback_boundaryIdeal_subset_spanIn_of_dominates_cube (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X)
    (hCU : ∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, ∃ Ru ∈ U, Dominates (comapBase (K := K) Rc) Ru)
    (hZl : ∀ R₀ ∈ Z, IsLocalSubalgebra R₀) (hZX : ∀ R₀ ∈ Z, ∃ Rx ∈ F.X, Dominates R₀ Rx) (hY : IsNormalVariety Fp.X)
    (hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension Z (pullback F.X F.π) Rt)
    {R Rt Rc : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hRt : Rt ∈ Fp.X) (hdt : Dominates R Rt)
    (hRc : Rc ∈ cube U (pullback F.X F.π) 1 μ) (hlc : IsLocalSubalgebra Rc) (hd : Dominates R Rc) :
    pullback Fp.X Fp.π R ⊆ spanIn R {μ} := by
  obtain ⟨Ru, hRu, hdu⟩ := hCU Rc hRc
  obtain ⟨Rx, hRx, hdx⟩ := hUX Ru hRu
  have hdcx : Dominates (comapBase (K := K) Rc) Rx := dominates_trans hdu hdx
  exact (pullback_subset_spanIn_image_algebraMap hv hI F.var hZl hZX hY hπp hl hRt hdt hRx
    (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hdcx)).trans (spanIn_subset_of_subset_spanIn (image_boundaryIdeal_subset_spanIn_of_dominates_cube hv hUX hCU hRc hlc hd hRx hdcx))

theorem spanSingletonAddBoundary_subset_spanIn_of_dominates_cube (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hUX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U F.X)
    (hCU : ∀ Rc ∈ cube U (pullback F.X F.π) 1 μ, ∃ Ru ∈ U, Dominates (comapBase (K := K) Rc) Ru)
    (hZl : ∀ R₀ ∈ Z, IsLocalSubalgebra R₀) (hZX : ∀ R₀ ∈ Z, ∃ Rx ∈ F.X, Dominates R₀ Rx) (hY : IsNormalVariety Fp.X)
    (hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension Z (pullback F.X F.π) Rt)
    {R Rt Rc : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hRt : Rt ∈ Fp.X) (hdt : Dominates R Rt)
    (hRc : Rc ∈ cube U (pullback F.X F.π) 1 μ) (hlc : IsLocalSubalgebra Rc) (hd : Dominates R Rc) :
    spanSingletonAddBoundary μ Fp.π Rt ⊆ spanIn R {μ} := by
  have hπ := pullback_boundaryIdeal_subset_spanIn_of_dominates_cube hv hI hUX hCU hZl hZX hY hπp hl hRt hdt hRc hlc hd
  show spanIn Rt (spanIn Rt {μ} ∪ Fp.π Rt) ⊆ _
  refine (spanIn_mono_subalgebra hdt.1 _).trans (spanIn_subset_of_subset_spanIn (Set.union_subset (spanIn_mono_subalgebra hdt.1 _) ?_))
  have h1 : Fp.π Rt ⊆ pullback Fp.X Fp.π R := fun x hx => subset_spanIn ⟨Rt, hRt, hdt, hx⟩
  exact h1.trans hπ

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
