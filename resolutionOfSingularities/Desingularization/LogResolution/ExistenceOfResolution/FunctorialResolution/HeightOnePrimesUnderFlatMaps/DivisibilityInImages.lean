import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.FlatRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.Uniformizers
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityInImages
universe u

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.algebraMap_notMem_map_of_notMem {p : Ideal A} {s : A} (hs : s ∉ p) :
    algebraMap A B s ∉ p.map (algebraMap A B) := by
  intro h
  apply hs
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) p]
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.exists_dvd_mul_of_mem_map {p : Ideal A} [hp : p.IsPrime] {π : A} (hπ : ∀ x ∈ p, ∃ s ∉ p, π ∣ s * x)
    {y : B} (hy : y ∈ p.map (algebraMap A B)) :
    ∃ s ∉ p, algebraMap A B π ∣ algebraMap A B s * y := by
  obtain ⟨n, c, a, ha, rfl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.mem_map_algebraMap_iff_sum p y).mp hy
  choose s hs hd using fun k => hπ (a k) (ha k)
  refine ⟨∏ k, s k, ?_, ?_⟩
  · intro h
    obtain ⟨k, _, hk⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hp)).mp h
    exact hs k hk
  · rw [Finset.mul_sum]
    refine Finset.dvd_sum fun k _ => ?_
    have h1 : π ∣ (∏ k, s k) * a k :=
      (hd k).trans (mul_dvd_mul_right (Finset.dvd_prod_of_mem s (Finset.mem_univ k)) _)
    have h2 := map_dvd (algebraMap A B) h1
    rw [map_mul] at h2
    calc algebraMap A B π ∣ algebraMap A B (∏ k, s k) * algebraMap A B (a k) := h2
      _ ∣ _ := ⟨c k, by ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HeightOnePrimesUnderFlatMaps.DivisibilityInImages
