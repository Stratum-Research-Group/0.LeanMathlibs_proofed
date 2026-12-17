import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib
namespace Desingularization.FunctorialResolution.LaurentDescent

open AddMonoidAlgebra Polynomial
open scoped AlgebraMonoidAlgebra

variable {n : ℕ}

noncomputable def natCastHom (n : ℕ) : (Fin n →₀ ℕ) →+ (Fin n →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

theorem natCastHom_injective (n : ℕ) : Function.Injective (natCastHom n) := by
  intro a b h
  ext i
  have h' := DFunLike.congr_fun h i
  simpa [natCastHom] using h'

theorem mem_range_natCastHom {m : Fin n →₀ ℤ} (hm : ∀ i, 0 ≤ m i) : m ∈ Set.range (natCastHom n) := by
  refine ⟨Finsupp.mapRange Int.toNat (by simp) m, ?_⟩
  ext i
  simp [natCastHom, Int.toNat_of_nonneg (hm i)]

noncomputable abbrev polynomialToMultiLaurent (S : Type*) [CommRing S] (n : ℕ) :
    MvPolynomial (Fin n) S →+* AddMonoidAlgebra S (Fin n →₀ ℤ) :=
  mapDomainRingHom S (natCastHom n)

theorem polynomialToMultiLaurent_injective (S : Type*) [CommRing S] (n : ℕ) : Function.Injective (polynomialToMultiLaurent S n) := by
  intro x y h
  exact AddMonoidAlgebra.mapDomain_injective (natCastHom_injective n) h

theorem coeff_polynomialToMultiLaurent {S : Type*} [CommRing S] (x : MvPolynomial (Fin n) S) (a : Fin n →₀ ℕ) :
    (polynomialToMultiLaurent S n x).coeff (natCastHom n a) = MvPolynomial.coeff a x := by
  show (AddMonoidAlgebra.mapDomain (natCastHom n) x).coeff (natCastHom n a) = MvPolynomial.coeff a x
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_apply_of_injective (natCastHom_injective n)]

theorem mem_range_polynomialToMultiLaurent {S : Type*} [CommRing S] {g : AddMonoidAlgebra S (Fin n →₀ ℤ)}
    (hg : ∀ m ∈ g.coeff.support, ∀ i, 0 ≤ m i) : g ∈ Set.range (polynomialToMultiLaurent S n) := by
  refine ⟨AddMonoidAlgebra.comapDomain (natCastHom n) (natCastHom_injective n) g, ?_⟩
  exact AddMonoidAlgebra.mapDomain_comapDomain (fun m hm => mem_range_natCastHom (hg m hm)) _

theorem nonneg_exponents_mul_single {S : Type*} [CommRing S] (x : AddMonoidAlgebra S (Fin n →₀ ℤ)) (e k : ℕ) (hk : 1 ≤ k)
    (hx : ∀ m ∈ x.coeff.support, ∀ i, -(m i) ≤ e) :
    ∀ m ∈ (x * single (k • Finsupp.equivFunOnFinite.symm fun _ : Fin n => (e : ℤ)) 1).coeff.support,
      ∀ i, 0 ≤ m i := by
  classical
  intro m hm i
  rw [AddMonoidAlgebra.support_coeff_mul_single _ _ (by simp) _] at hm
  obtain ⟨m', hm', rfl⟩ := Finset.mem_map.mp hm
  have h1 := hx m' hm' i
  have h2 : (e : ℤ) ≤ (k : ℤ) * e := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
  have h3 : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => (e : ℤ)) i = e := rfl
  rw [addRightEmbedding_apply, Finsupp.add_apply, Finsupp.smul_apply, h3, nsmul_eq_mul]
  linarith

private lemma exists_neg_le_bound (s : Finset (Fin n →₀ ℤ)) :
    ∃ e : ℕ, ∀ m ∈ s, ∀ i, -(m i) ≤ e := by
  refine ⟨∑ m ∈ s, ∑ i, (m i).natAbs, fun m hm i => ?_⟩
  have h1 : (m i).natAbs ≤ ∑ i, (m i).natAbs :=
    Finset.single_le_sum (f := fun i => (m i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ i, (m i).natAbs ≤ ∑ m ∈ s, ∑ i, (m i).natAbs :=
    Finset.single_le_sum (f := fun m : Fin n →₀ ℤ => ∑ i, (m i).natAbs) (fun _ _ => Nat.zero_le _) hm
  have h3 : -(m i) ≤ ((m i).natAbs : ℤ) := by simpa using Int.le_natAbs (a := -(m i))
  have h4 : (((m i).natAbs : ℕ) : ℤ) ≤ ((∑ m ∈ s, ∑ i, (m i).natAbs : ℕ) : ℤ) := by exact_mod_cast h1.trans h2
  exact h3.trans h4

theorem isIntegral_coeff {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {f : AddMonoidAlgebra L (Fin n →₀ ℤ)} (hf : IsIntegral (AddMonoidAlgebra R (Fin n →₀ ℤ)) f)
    (m : Fin n →₀ ℤ) : IsIntegral R (f.coeff m) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hf
  obtain ⟨e, he⟩ := exists_neg_le_bound
    (f.coeff.support ∪ p.support.biUnion fun j => (p.coeff j).coeff.support)
  set D : Fin n →₀ ℤ := Finsupp.equivFunOnFinite.symm fun _ : Fin n => (e : ℤ) with hD
  set u : AddMonoidAlgebra R (Fin n →₀ ℤ) := single D 1 with hu
  have hφu : algebraMap (AddMonoidAlgebra R (Fin n →₀ ℤ)) (AddMonoidAlgebra L (Fin n →₀ ℤ)) u =
      single D 1 := by
    simp [hu]
  set g : AddMonoidAlgebra L (Fin n →₀ ℤ) := f * single (1 • D) 1 with hg_def
  have hg : ∀ m ∈ g.coeff.support, ∀ i, 0 ≤ m i :=
    nonneg_exponents_mul_single f e 1 le_rfl (fun m hm => he m (Finset.mem_union_left _ hm))
  obtain ⟨G, hG⟩ := mem_range_polynomialToMultiLaurent hg
  have hq : ∀ j, (p.scaleRoots u).coeff j ∈ Set.range (polynomialToMultiLaurent R n) := by
    intro j
    rw [Polynomial.coeff_scaleRoots]
    apply mem_range_polynomialToMultiLaurent
    rcases lt_trichotomy j p.natDegree with hj | rfl | hj
    · have hk : 1 ≤ p.natDegree - j := by omega
      rw [hu, AddMonoidAlgebra.single_pow, one_pow]
      refine nonneg_exponents_mul_single (p.coeff j) e _ hk ?_
      intro m hm
      by_cases hj' : j ∈ p.support
      · exact he m (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj', hm⟩))
      · simp [Polynomial.notMem_support_iff.mp hj'] at hm
    · rw [hpm.coeff_natDegree, Nat.sub_self, pow_zero, one_mul]
      intro m hm i
      have h0 : m = 0 := by simpa using AddMonoidAlgebra.support_coeff_one_subset hm
      simp [h0]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, zero_mul]
      simp
  obtain ⟨Q, hQmap, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).mpr hq) ((Polynomial.monic_scaleRoots_iff u).mpr hpm)
  have hcomp : (polynomialToMultiLaurent L n).comp
      (algebraMap (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) L)) =
      (algebraMap (AddMonoidAlgebra R (Fin n →₀ ℤ)) (AddMonoidAlgebra L (Fin n →₀ ℤ))).comp
        (polynomialToMultiLaurent R n) := by
    rw [AddMonoidAlgebra.algebraMap_def, AddMonoidAlgebra.algebraMap_def]
    exact (AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom _ _).symm
  have hGint : IsIntegral (MvPolynomial (Fin n) R) G := by
    refine ⟨Q, hQm, polynomialToMultiLaurent_injective L n ?_⟩
    rw [Polynomial.hom_eval₂, hcomp, hG, ← Polynomial.eval₂_map, hQmap, map_zero]
    have h0 := Polynomial.scaleRoots_eval₂_eq_zero
      (algebraMap (AddMonoidAlgebra R (Fin n →₀ ℤ)) (AddMonoidAlgebra L (Fin n →₀ ℤ))) (s := u) hp
    rw [hφu, mul_comm] at h0
    simpa [hg_def] using h0
  have hGc := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hGint
  by_cases hm : m ∈ f.coeff.support
  · obtain ⟨a, ha⟩ := mem_range_natCastHom (m := m + D) (fun i => by
      have h1 := he m (Finset.mem_union_left _ hm) i
      have h3 : D i = e := rfl
      simp only [Finsupp.coe_add, Pi.add_apply, h3]
      linarith)
    have hgm : g.coeff (m + D) = f.coeff m := by
      rw [hg_def, one_smul, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul m (by simp), mul_one]
    rw [← hgm, ← ha, ← hG, coeff_polynomialToMultiLaurent]
    exact hGc a
  · rw [Finsupp.notMem_support_iff.mp hm]
    exact isIntegral_zero

theorem isIntegral_of_coeff {R L : Type*} [CommRing R] [CommRing L] [Algebra R L]
    {f : AddMonoidAlgebra L (Fin n →₀ ℤ)} (h : ∀ m, IsIntegral R (f.coeff m)) :
    IsIntegral (AddMonoidAlgebra R (Fin n →₀ ℤ)) f := by
  classical
  rw [← AddMonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine IsIntegral.sum _ fun m _ => ?_
  have e1 : (single m (f.coeff m) : AddMonoidAlgebra L (Fin n →₀ ℤ)) =
      algebraMap (AddMonoidAlgebra R (Fin n →₀ ℤ)) _ (single m 1) *
        algebraMap L (AddMonoidAlgebra L (Fin n →₀ ℤ)) (f.coeff m) := by
    simp [AddMonoidAlgebra.algebraMap_def]
  rw [e1]
  refine isIntegral_algebraMap.mul ?_
  refine IsIntegral.map_of_comp_eq (algebraMap R (AddMonoidAlgebra R (Fin n →₀ ℤ)))
    (algebraMap L (AddMonoidAlgebra L (Fin n →₀ ℤ))) ?_ (h m)
  ext r
  simp

end Desingularization.FunctorialResolution.LaurentDescent
