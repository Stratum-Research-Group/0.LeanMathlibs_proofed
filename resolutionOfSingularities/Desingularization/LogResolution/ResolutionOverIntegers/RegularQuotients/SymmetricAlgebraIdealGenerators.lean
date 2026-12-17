import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
namespace SymmetricAlgebraGenerators

theorem sub_sum_mul_eq {S : Type*} [CommRing S] {m : ℕ} (e : Fin m → Fin m → S) (a z : Fin m → S) (j : Fin m) :
    z j - ∑ i, e i j * z i =
      (∑ i, e i j * (a i - z i) + z j) - ∑ i, e i j * (∑ k, e k i * (a k - z k) + z i) +
        ∑ k, ((∑ i, e k i * e i j) - e k j) * (a k - z k) := by
  have h : ∑ i, e i j * (∑ k, e k i * (a k - z k)) = ∑ k, (∑ i, e k i * e i j) * (a k - z k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, e i j * (∑ k, e k i * (a k - z k) + z i) =
      ∑ i, e i j * (∑ k, e k i * (a k - z k)) + ∑ i, e i j * z i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 : ∑ k, ((∑ i, e k i * e i j) - e k j) * (a k - z k) =
      ∑ k, (∑ i, e k i * e i j) * (a k - z k) - ∑ k, e k j * (a k - z k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, h3, h]
  ring

theorem sum_mul_sub_add_mem_map_sup_span {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (φ : F) {m : ℕ}
    (II : Ideal R) (n : Fin m → R) (E : Matrix (Fin m) (Fin m) R) (z : Fin m → S) (hn : ∀ j, n j ∈ II)
    (j : Fin m) :
    (∑ i, φ (E i j) * (φ (n i) - z i) + z j) ∈
      Ideal.map φ II ⊔ Ideal.span (Set.range fun i => z i - ∑ j, φ (E j i) * z j) := by
  have e : (∑ i, φ (E i j) * (φ (n i) - z i) + z j) =
      ∑ i, φ (E i j) * φ (n i) + (z j - ∑ i, φ (E i j) * z i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e]
  exact Ideal.add_mem _
    (Ideal.mem_sup_left (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem φ (hn i))))
    (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))

end SymmetricAlgebraGenerators
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
