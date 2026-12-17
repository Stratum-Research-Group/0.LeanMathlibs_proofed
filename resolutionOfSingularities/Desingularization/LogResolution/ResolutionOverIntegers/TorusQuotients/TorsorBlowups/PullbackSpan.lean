import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.Domination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace CubeDomination
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']

theorem pullback_subset_spanIn_image_algebraMap (hv : VarietyProperties k) (hI : IdealSheafProperties k) {X Z : PointSpace k K} {πX : IdealSheaf k K} (hX : IsNormalVariety X)
    (hZl : ∀ R₀ ∈ Z, IsLocalSubalgebra R₀) (hZX : ∀ R₀ ∈ Z, ∃ Rx ∈ X, Dominates R₀ Rx)
    {Y : PointSpace k K'} {πY : IdealSheaf k K'} (hY : IsNormalVariety Y) (hπY : ∀ Rt ∈ Y, πY Rt = pullToExtension Z (pullback X πX) Rt)
    {R Rt : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hRt : Rt ∈ Y) (hd : Dominates R Rt)
    {Rx : Subalgebra k K} (hRx : Rx ∈ X) (hdx : Dominates (comapBase (K := K) R) Rx) :
    pullback Y πY R ⊆ spanIn R (algebraMap K K' '' πX Rx) := by
  rw [hI.pull_at hY hRt hl hd, hπY Rt hRt]
  have hlR : IsLocalSubalgebra (comapBase (K := K) R) := CubeExtension.isLocalSubalgebra_comapBase hl
  refine spanIn_subset_of_subset_spanIn ((spanIn_mono_subalgebra hd.1 _).trans (spanIn_subset_of_subset_spanIn ?_))
  rintro _ ⟨f, ⟨R₀, hR₀, hd₀, hf⟩, rfl⟩
  obtain ⟨Rx', hRx', hdx'⟩ := hZX R₀ hR₀
  rw [hI.pull_at hX hRx' (hZl R₀ hR₀) hdx'] at hf
  have e : Rx' = Rx := hv.dom_eq hX hRx' hRx hlR
    (dominates_trans (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hd₀) hdx') hdx
  subst e
  exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.algebraMap_mem_spanIn_image_of_le_comapBase ((dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hd₀).1) hf

theorem image_algebraMap_subset_pullback (hv : VarietyProperties k) {X : PointSpace k K} {πX : IdealSheaf k K} (hX : IsNormalVariety X)
    {Y' : PointSpace k K'} {πY' : IdealSheaf k K'} (hπY' : ∀ R ∈ Y', πY' R = pullToExtension X πX R)
    (hY'X : ∀ R ∈ Y', ∃ Rx ∈ X, Dominates (comapBase (K := K) R) Rx)
    {Rc R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra Rc) (hR₀ : R₀ ∈ Y') (hd : Dominates Rc R₀)
    {Rx : Subalgebra k K} (hRx : Rx ∈ X) (hdx : Dominates (comapBase (K := K) Rc) Rx) :
    algebraMap K K' '' πX Rx ⊆ pullback Y' πY' Rc := by
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨Rx', hRx', hdx'⟩ := hY'X R₀ hR₀
  have e : Rx' = Rx := hv.dom_eq hX hRx' hRx (CubeExtension.isLocalSubalgebra_comapBase hl)
    (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hdx') hdx
  subst e
  have h1 : algebraMap K K' f ∈ πY' R₀ := by
    rw [hπY' R₀ hR₀]
    exact subset_spanIn ⟨f, ⟨Rx', hRx', hdx', hf⟩, rfl⟩
  exact subset_spanIn ⟨R₀, hR₀, hd, h1⟩

theorem pullback_subset_spanIn_pullback (hv : VarietyProperties k) (hI : IdealSheafProperties k) {X Z : PointSpace k K} {πX : IdealSheaf k K} (hX : IsNormalVariety X)
    (hZl : ∀ R₀ ∈ Z, IsLocalSubalgebra R₀) (hZX : ∀ R₀ ∈ Z, ∃ Rx ∈ X, Dominates R₀ Rx)
    {Y : PointSpace k K'} {πY : IdealSheaf k K'} (hY : IsNormalVariety Y) (hπY : ∀ Rt ∈ Y, πY Rt = pullToExtension Z (pullback X πX) Rt)
    {Y' : PointSpace k K'} {πY' : IdealSheaf k K'} (hπY' : ∀ R ∈ Y', πY' R = pullToExtension X πX R)
    (hY'X : ∀ R ∈ Y', ∃ Rx ∈ X, Dominates (comapBase (K := K) R) Rx)
    {R Rt Rc R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hRt : Rt ∈ Y) (hdt : Dominates R Rt)
    (hlc : IsLocalSubalgebra Rc) (hR₀ : R₀ ∈ Y') (hd₀ : Dominates Rc R₀) (hd : Dominates R Rc) :
    pullback Y πY R ⊆ spanIn R (pullback Y' πY' Rc) := by
  obtain ⟨Rx, hRx, hdx⟩ := hY'X R₀ hR₀
  have hdc : Dominates (comapBase (K := K) Rc) Rx := dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd₀) hdx
  exact (pullback_subset_spanIn_image_algebraMap hv hI hX hZl hZX hY hπY hl hRt hdt hRx
    (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hdc)).trans
    (spanIn_mono (image_algebraMap_subset_pullback hv hX hπY' hY'X hlc hR₀ hd₀ hRx hdc))

end
end CubeDomination
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
