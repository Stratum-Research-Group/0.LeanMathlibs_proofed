import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.GradedIdempotentSplitting
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.ConormalGenerators
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting

section
variable {P : Type*} [CommRing P] (I : Ideal P) {k : ℕ} (f : Fin k → P) (hf : ∀ j, f j ∈ I)

theorem toCotangent_sum_mul (t : Fin k → P) (h : ∑ j, t j * f j ∈ I) :
    I.toCotangent ⟨∑ j, t j * f j, h⟩ = ∑ j, Ideal.Quotient.mk I (t j) • I.toCotangent ⟨f j, hf j⟩ := by
  have e : (⟨∑ j, t j * f j, h⟩ : I) = ∑ j, t j • (⟨f j, hf j⟩ : I) := Subtype.ext (by simp [smul_eq_mul])
  rw [e, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← algebraMap_smul (P ⧸ I) (t j), Ideal.Quotient.algebraMap_eq]

theorem mk_toCotangent_eq_zero_iff (x : P) (hx : x ∈ I) :
    Submodule.Quotient.mk (p := Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩))
        (I.toCotangent ⟨x, hx⟩) = 0 ↔ x ∈ I ^ 2 ⊔ Ideal.span (Set.range f) := by
  have hts : ∀ t : Fin k → P, ∑ j, t j * f j ∈ I := fun t => I.sum_mem fun j _ => I.mul_mem_left _ (hf j)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨q, hq⟩
    choose t ht using fun j => Ideal.Quotient.mk_surjective (q j)
    have hq' : I.toCotangent ⟨∑ j, t j * f j, hts t⟩ = I.toCotangent ⟨x, hx⟩ := by
      rw [toCotangent_sum_mul I f hf t, ← hq]
      exact Finset.sum_congr rfl fun j _ => by rw [ht j]
    rw [Ideal.toCotangent_eq] at hq'
    have h2 : x - ∑ j, t j * f j ∈ I ^ 2 := by
      have := (I ^ 2).neg_mem hq'
      simpa using this
    refine Submodule.mem_sup.mpr ⟨x - ∑ j, t j * f j, h2, ∑ j, t j * f j,
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨t, rfl⟩, by ring⟩
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨t, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
    refine ⟨fun j => Ideal.Quotient.mk I (t j), ?_⟩
    rw [← toCotangent_sum_mul I f hf t (hts t), Ideal.toCotangent_eq]
    simpa using (I ^ 2).neg_mem hy

theorem mk_toCotangent_eq_of_sub_mem (x y : P) (hx : x ∈ I) (hy : y ∈ I) (h : x - y ∈ I ^ 2 ⊔ Ideal.span (Set.range f)) :
    Submodule.Quotient.mk (p := Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩)) (I.toCotangent ⟨x, hx⟩) =
      Submodule.Quotient.mk (p := Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩)) (I.toCotangent ⟨y, hy⟩) := by
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, ← map_sub]
  have := (mk_toCotangent_eq_zero_iff I f hf (x - y) (I.sub_mem hx hy)).mpr h
  have e : (⟨x, hx⟩ - ⟨y, hy⟩ : I) = ⟨x - y, I.sub_mem hx hy⟩ := rfl
  rw [e]; exact this

end

section
variable {P : Type*} [CommRing P] (I : Ideal P) {k : ℕ} (f : Fin k → P) (hf : ∀ j, f j ∈ I) {m : ℕ} (n : Fin m → P) (hn : ∀ j, n j ∈ I)
include hn

noncomputable def conormalQuotientGenerator (j : Fin m) : I.Cotangent ⧸ Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩) :=
  Submodule.Quotient.mk (I.toCotangent ⟨n j, hn j⟩)

theorem mk_toCotangent_sum_mul (c : Fin m → P) (h : ∑ j, c j * n j ∈ I) :
    Submodule.Quotient.mk (p := Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩)) (I.toCotangent ⟨∑ j, c j * n j, h⟩) =
      Fintype.linearCombination (P ⧸ I) (conormalQuotientGenerator I f hf n hn) (fun j => Ideal.Quotient.mk I (c j)) := by
  have e : (⟨∑ j, c j * n j, h⟩ : I) = ∑ j, c j • (⟨n j, hn j⟩ : I) := Subtype.ext (by simp [smul_eq_mul])
  rw [e, map_sum, Fintype.linearCombination_apply, ← Submodule.mkQ_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, ← algebraMap_smul (P ⧸ I) (c j), map_smul, Ideal.Quotient.algebraMap_eq]
  rfl

theorem exists_matrix_of_projective_conormalQuotient (hgen : I ≤ Ideal.span (Set.range n) ⊔ I ^ 2 ⊔ Ideal.span (Set.range f))
    [Module.Projective (P ⧸ I) (I.Cotangent ⧸ Submodule.span (P ⧸ I) (Set.range fun j => I.toCotangent ⟨f j, hf j⟩))] :
    ∃ E : Matrix (Fin m) (Fin m) P, (∀ j, ∑ i, E i j * n i - n j ∈ I ^ 2 ⊔ Ideal.span (Set.range f)) ∧
      (∀ c : Fin m → P, ∑ j, c j * n j ∈ I ^ 2 ⊔ Ideal.span (Set.range f) → ∀ i, ∑ j, E i j * c j ∈ I) := by
  classical
  set π := Fintype.linearCombination (P ⧸ I) (conormalQuotientGenerator I f hf n hn) with hπ
  have hsum : ∀ c : Fin m → P, ∑ j, c j * n j ∈ I := fun c => I.sum_mem fun j _ => I.mul_mem_left _ (hn j)
  have surj : Function.Surjective π := by
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨⟨x, hx⟩, rfl⟩ := I.toCotangent_surjective z
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hgen hx)
    obtain ⟨a1, ha1, a2, ha2, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp ha1
    refine ⟨fun j => Ideal.Quotient.mk I (c j), ?_⟩
    rw [hπ, ← mk_toCotangent_sum_mul I f hf n hn c (hsum c)]
    refine (mk_toCotangent_eq_of_sub_mem I f hf _ _ hx (hsum c) ?_).symm
    rw [show ∑ j, c j * n j + a2 + b - ∑ j, c j * n j = a2 + b by ring]
    exact Submodule.add_mem_sup ha2 hb
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id surj
  have hs' : ∀ y, π (s y) = y := fun y => LinearMap.congr_fun hs y
  let ee : Fin m → Fin m → P ⧸ I := fun j k => if j = k then 1 else 0
  let E : Matrix (Fin m) (Fin m) P := fun i j =>
    Function.surjInv (Ideal.Quotient.mk_surjective (I := I)) (s (π (ee j)) i)
  have hE : ∀ i j, Ideal.Quotient.mk I (E i j) = s (π (ee j)) i := fun i j => Function.surjInv_eq _ _
  refine ⟨E, fun j => ?_, fun c hc i => ?_⟩
  · set c : Fin m → P := fun i => E i j - if j = i then 1 else 0 with hcdef
    have hc : ∑ i, E i j * n i - n j = ∑ i, c i * n i := by
      simp [hcdef, sub_mul, Finset.sum_sub_distrib]
    rw [hc, ← mk_toCotangent_eq_zero_iff I f hf _ (hsum c), mk_toCotangent_sum_mul I f hf n hn c (hsum c)]
    have : (fun i => Ideal.Quotient.mk I (c i)) = s (π (ee j)) - ee j := by
      ext i; by_cases h : j = i <;> simp [hcdef, hE, ee, h]
    rw [← hπ, this, map_sub, hs', sub_self]
  · have h0 : π (fun j => Ideal.Quotient.mk I (c j)) = 0 := by
      rw [hπ, ← mk_toCotangent_sum_mul I f hf n hn c (hsum c)]; exact (mk_toCotangent_eq_zero_iff I f hf _ (hsum c)).mpr hc
    have h1 : s (π (fun j => Ideal.Quotient.mk I (c j))) = 0 := by rw [h0, map_zero]
    rw [pi_eq_sum_univ (fun j => Ideal.Quotient.mk I (c j)), map_sum, map_sum] at h1
    have h2 := congr_fun h1 i
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    rw [← h2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hE, mul_comm]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.ConormalGenerators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.GradedIdempotentLifting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity.ConormalGenerators
universe u
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem existsGradedIdempotentSplitting : ExistsGradedIdempotentSplitting.{u} := by
  intro Λ _ _ r N₀ m' k M _ w II FF n d hFF hG hF0 hn hgen hproj
  classical
  obtain ⟨G, hGeq, hGh⟩ := hG
  have hI : II.IsHomogeneous (weightedHomogeneousSubmodule Λ w) := hGeq ▸ isHomogeneous_span w hGh
  have hJ : (II ^ 2 ⊔ Ideal.span (Set.range FF)).IsHomogeneous (weightedHomogeneousSubmodule Λ w) := by
    rw [pow_two]
    exact (hI.mul hI).sup (isHomogeneous_span w (G := Set.range FF) (by rintro g ⟨j, rfl⟩; exact ⟨0, hF0 j⟩))
  obtain ⟨E0, h1, h2⟩ := exists_matrix_of_projective_conormalQuotient II FF hFF n (fun j => (hn j).1) hgen
  let E1 : Matrix (Fin m') (Fin m') (PresentationRing Λ r N₀) := fun i j => weightedHomogeneousComponent w (d j - d i) (E0 i j)
  have h1' : ∀ j, ∑ i, E1 i j * n i - n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF) :=
    homogenized_sum_mul_sub_mem w n d E0 hJ (fun j => (hn j).2) h1
  have h2' : ∀ c : Fin m' → PresentationRing Λ r N₀, ∑ j, c j * n j ∈ II ^ 2 ⊔ Ideal.span (Set.range FF) →
      ∀ i, ∑ j, E1 i j * c j ∈ II :=
    homogenized_sum_mul_mem w n d E0 hI hJ (fun j => (hn j).2) h2
  have hg1 : IsGradedMatrix w d E1 := fun i j => weightedHomogeneousComponent_isWeightedHomogeneous _ _
  obtain ⟨a, b, c⟩ := newton_iteration_spec II (II ^ 2 ⊔ Ideal.span (Set.range FF)) le_sup_left n (fun j => (hn j).1) E1 h1' h2'
  refine ⟨E1 * E1 + E1 * E1 + E1 * E1 - E1 * E1 * E1 - E1 * E1 * E1, ?_, a, b, c⟩
  have h11 := isGradedMatrix_mul hg1 hg1
  have h111 := isGradedMatrix_mul h11 hg1
  exact isGradedMatrix_sub (isGradedMatrix_sub (isGradedMatrix_add (isGradedMatrix_add h11 h11) h11) h111) h111

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
