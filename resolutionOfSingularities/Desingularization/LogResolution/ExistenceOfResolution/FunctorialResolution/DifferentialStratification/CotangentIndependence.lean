import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.CotangentIndependence
section

open IsLocalRing Module

section

variable {R : Type*} [CommRing R] [IsLocalRing R]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_eq_zero_iff {a : R} (ha : a ∈ maximalIdeal R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a = 0 ↔ a ∈ maximalIdeal R ^ 2 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem ha, Ideal.toCotangent_eq_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_zero : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (0 : R) = 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_of_mem (zero_mem _)]
  exact map_zero _

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.mem_maximalIdeal_of_cotangent_ne_zero {a : R} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass a ≠ 0) : a ∈ maximalIdeal R := by
  classical
  by_contra ha
  exact h (by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass, ha])

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_sum {ι : Type*} (s : Finset ι) (a w : ι → R) (hw : ∀ i, w i ∈ maximalIdeal R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (∑ i ∈ s, a i * w i) = ∑ i ∈ s, (algebraMap R (ResidueField R) (a i)) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_zero]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_add (Ideal.mul_mem_left _ _ (hw j))
      (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hw i))), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass_mul _ (hw j), ih]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.mem_maximalIdeal_of_map_mem {S : Type*} [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] {a : R}
    (h : φ a ∈ maximalIdeal S) : a ∈ maximalIdeal R := by
  by_contra ha
  have hu : IsUnit a := by simpa [mem_maximalIdeal, mem_nonunits_iff] using ha
  exact (mem_maximalIdeal _).1 h (hu.map φ)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.map_mem_maximalIdeal_sq {S : Type*} [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] {a : R}
    (h : a ∈ maximalIdeal R ^ 2) : φ a ∈ maximalIdeal S ^ 2 := by
  have h1 : maximalIdeal R ≤ (maximalIdeal S).comap φ := fun b hb => map_nonunit φ b hb
  have h2 : maximalIdeal R ^ 2 ≤ ((maximalIdeal S) ^ 2).comap φ :=
    (Ideal.pow_right_mono h1 2).trans (Ideal.le_comap_pow φ 2)
  exact h2 h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_linearIndependent_sum_of_map {S : Type*} [CommRing S] [IsLocalRing S] (φ : R →+* S) [IsLocalHom φ] {ι κ : Type*} [Fintype ι]
    [Fintype κ] (x : ι → R) (e : κ → R) (hx : ∀ l, x l ∈ maximalIdeal R)
    (hxli : LinearIndependent (ResidueField R) (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (x l))) (hφx : ∀ l, φ (x l) = 0)
    (hli : LinearIndependent (ResidueField S) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (φ (e i)))) :
    LinearIndependent (ResidueField R) (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (Sum.elim x e k)) := by
  classical
  have hφe : ∀ i, φ (e i) ∈ maximalIdeal S := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.mem_maximalIdeal_of_cotangent_ne_zero (hli.ne_zero i)
  have he : ∀ i, e i ∈ maximalIdeal R := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.mem_maximalIdeal_of_map_mem φ (hφe i)
  have hw : ∀ k, Sum.elim x e k ∈ maximalIdeal R := by
    rintro (l | i)
    exacts [hx l, he i]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose a ha using fun k => residue_surjective (g k)
  have hag : ∀ k, algebraMap R (ResidueField R) (a k) = g k := by
    intro k; rw [ResidueField.algebraMap_eq]; exact ha k
  have hg' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (∑ k, a k * Sum.elim x e k) = 0 := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_sum _ _ _ hw]
    simp_rw [hag]
    exact hg
  have h2 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_eq_zero_iff (Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_left _ _ (hw k)))).1 hg'
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.map_mem_maximalIdeal_sq φ h2
  rw [map_sum, Fintype.sum_sum_type] at h3
  simp only [Sum.elim_inl, Sum.elim_inr, map_mul, hφx, mul_zero, Finset.sum_const_zero, zero_add] at h3
  have h4 : ∑ i, algebraMap S (ResidueField S) (φ (a (Sum.inr i))) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (φ (e i)) = 0 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_sum _ _ _ hφe]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_eq_zero_iff (Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hφe i)))).2 h3
  have hb : ∀ i, a (Sum.inr i) ∈ maximalIdeal R := by
    intro i
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.mem_maximalIdeal_of_map_mem φ
    have := Fintype.linearIndependent_iff.1 hli _ h4 i
    rwa [ResidueField.algebraMap_eq, residue_eq_zero_iff] at this
  have hgi : ∀ i, g (Sum.inr i) = 0 := by
    intro i; rw [← ha]; exact (residue_eq_zero_iff _).2 (hb i)
  have h5 : ∑ l, g (Sum.inl l) • _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (x l) = 0 := by
    rw [Fintype.sum_sum_type] at hg
    simpa [hgi] using hg
  rintro (l | i)
  · exact Fintype.linearIndependent_iff.1 hxli _ h5 l
  · exact hgi i

end

section

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.cotangent_linearIndependent_of_span_maximalIdeal {m : ℕ} (z : Fin m → R) (hz : Ideal.span (Set.range z) = maximalIdeal R)
    (hd : ringKrullDim R = m) : LinearIndependent (ResidueField R) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (z i)) := by
  have hzm : ∀ i, z i ∈ maximalIdeal R := fun i => hz ▸ Ideal.subset_span ⟨i, rfl⟩
  have hspan := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.span_eq_maximalIdeal_iff_cotangent_span_eq_top z hzm).1 hz
  have hfr : finrank (ResidueField R) (CotangentSpace R) = m := by
    have := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hd] at this
    exact_mod_cast this
  exact linearIndependent_of_top_le_span_of_card_eq_finrank (hspan ▸ le_rfl) (by simp [hfr])

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.CotangentIndependence
