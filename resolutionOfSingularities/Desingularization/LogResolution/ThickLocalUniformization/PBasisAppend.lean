import Desingularization.LogResolution.ThickLocalUniformization.GaussTupleValuation
open scoped NNReal
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.ThickLocalUniformization.GaussTupleExponents

theorem GaussTupleExponents.sum_pMonomial_append {p : ℕ} {K' : Type u} [Field K'] {D N : ℕ} (t : Fin D → K') (a : Fin N → K')
    (A : (Fin (D + N) → Fin p) → K') :
    ∑ I, pMonomial p (Fin.append t a) I * A I ^ p =
      ∑ z : (Fin D → Fin p) × (Fin N → Fin p), pMonomial p t z.1 * pMonomial p a z.2 * A (Fin.append z.1 z.2) ^ p := by
  rw [← (Fin.appendEquiv D N).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← pMonomial_append]
  rfl

theorem isPBasisAppendAndThickIffOfGauss : IsPBasisAppendAndThickIffOfGauss.{u} := by
  intro p hp K K' _ _ _ _ v N a r hr hG hg D t ht
  classical
  have : CharP K p := (algebraMap K K').charP (algebraMap K K').injective p
  set t' : Fin D → K' := fun i => algebraMap K K' (t i) with ht'
  have hmon : ∀ I, pMonomial p t' I = algebraMap K K' (pMonomial p t I) := fun I => by simp [pMonomial, ht']
  have hind : ∀ x : (Fin D → Fin p) → K, ∑ j, pMonomial p t j * x j ^ p = 0 → ∀ i, x i = 0 := fun x hx i =>
    congrFun (FrobeniusComponents.eq_zero_of_ofComponents_eq_zero ht x hx) i
  have hI : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p (Fin.append t' a) := by
    intro A hA I
    rw [GaussTupleExponents.sum_pMonomial_append] at hA
    simp only [hmon] at hA
    have := eq_zero_of_sum_pMonomial_mul_pow_eq_zero hr hG hg (pMonomial p t) hind (fun z => A (Fin.append z.1 z.2)) hA ((Fin.appendEquiv D N).symm I)
    have e : Fin.append ((Fin.appendEquiv D N).symm I).1 ((Fin.appendEquiv D N).symm I).2 = I :=
      (Fin.appendEquiv D N).apply_symm_apply I
    rwa [e] at this
  have hT : ∀ i, Fin.append t' a i ∈ (⊤ : Subalgebra K K') := fun _ => trivial
  have hvar : ∀ i, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (Fin.append t' a i) := fun i => by
    have := hasPBasisComponentsIn_prod_pow (p := p) (Fin.append t' a) ⊤ hT (Pi.single i 1)
    rwa [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp), Pi.single_eq_same,
      pow_one] at this
  have hK : ∀ c : K, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (algebraMap K K' c) := fun c => by
    obtain ⟨x, hx, -⟩ := ht c
    rw [hx, map_sum]
    refine hasPBasisComponentsIn_sum _ _ _ _ fun I _ => ?_
    rw [map_mul, map_pow]
    refine hasPBasisComponentsIn_mul_pow _ _ ?_ trivial
    have := hasPBasisComponentsIn_prod_pow (p := p) (Fin.append t' a) ⊤ hT (Fin.append (fun i => (I i : ℕ)) fun _ => 0)
    simpa [Fin.prod_univ_add, ht'] using this
  have hP : ∀ P : MvPolynomial (Fin N) K, HasPBasisComponentsIn p (Fin.append t' a) (⊤ : Subalgebra K K') (aeval a P) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact hK c
    | add P Q hP hQ => rw [map_add]; exact hasPBasisComponentsIn_add _ _ hP hQ
    | mul_X P i hP =>
      rw [map_mul, aeval_X]
      exact hasPBasisComponentsIn_mul _ _ hT hP (by simpa using hvar (Fin.natAdd D i))
  have hB : IsPBasis p (Fin.append t' a) := by
    intro f
    obtain ⟨q, C, hq, hC⟩ := exists_aeval_eq_mul_of_adjoin_eq_top a hg (fun b : Bool => if b then f else 1)
    have h1 : aeval a (C true) = q * f := by simpa using hC true
    have h2 : aeval a (C false) = q := by simpa using hC false
    have e : f = aeval a (C true * C false ^ (p - 1)) * q⁻¹ ^ p := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
      rw [map_mul, map_pow, h1, h2, inv_pow, hm, Nat.add_sub_cancel, pow_succ]; field_simp
    obtain ⟨A, -, hA⟩ := hasPBasisComponentsIn_mul_pow _ _ (hP (C true * C false ^ (p - 1))) (c := q⁻¹) trivial
    rw [← e] at hA
    exact ⟨A, hA, fun B hB => eq_of_sum_pMonomial_mul_pow_eq_of_isPIndependent hI B A (hB.symm.trans hA)⟩
  refine ⟨hB, fun hth => ?_, fun hth => ?_⟩
  · let ε := Fintype.equivFin (Fin D → Fin p)
    obtain ⟨c, hc0, hc⟩ := hth _ (fun j => pMonomial p t (ε.symm j)) (fun x hx j => by
      have := hind (fun I => x (ε I)) (by rw [← hx, ← ε.sum_comp]; simp) (ε.symm j)
      simpa using this)
    have hc' : ∀ (x : (Fin D → Fin p) → K) i,
        c * v (algebraMap K K' (x i)) ^ p ≤ v (algebraMap K K' (∑ j, pMonomial p t j * x j ^ p)) := fun x i => by
      have := hc (fun j => x (ε.symm j)) (ε i)
      rw [ε.symm.sum_comp (fun I => pMonomial p t I * x I ^ p)] at this
      simpa [Valuation.comap_apply] using this
    obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin N → Fin p))
      (fun J => ∏ l, r l ^ (J l : ℕ)) ⟨fun _ => ⟨0, hp.out.pos⟩, Finset.mem_univ _⟩
    refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.isThick_of_components p v _ hB (c * ∏ l, r l ^ (J₀ l : ℕ))
      (mul_pos hc0 (Finset.prod_pos fun l _ => pow_pos (hr l) _)) fun A I => ?_
    have h := mul_valuation_pow_le_valuation_sum_of_isGaussTuple hG hg (pMonomial p t) c hc' (fun z => A (Fin.append z.1 z.2)) ((Fin.appendEquiv D N).symm I).1
      ((Fin.appendEquiv D N).symm I).2
    have e : Fin.append ((Fin.appendEquiv D N).symm I).1 ((Fin.appendEquiv D N).symm I).2 = I :=
      (Fin.appendEquiv D N).apply_symm_apply I
    have e2 := GaussTupleExponents.sum_pMonomial_append (p := p) t' a A
    simp only [hmon] at e2
    simp only [e] at h
    rw [← e2] at h
    refine le_trans ?_ h
    exact mul_le_mul' (mul_le_mul' le_rfl (hJ₀ _ (Finset.mem_univ _))) le_rfl
  · refine thickComapOfPIndependentPreserved p K K' v (fun m b hb x hx i => ?_) hth
    let z : Fin N → Fin p := fun _ => ⟨0, hp.out.pos⟩
    have := eq_zero_of_sum_pMonomial_mul_pow_eq_zero hr hG hg b hb (fun y => if y.2 = z then x y.1 else 0) (by
      refine Eq.trans ?_ hx
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single z (fun J _ hJ => by simp [hJ, hp.out.ne_zero]) (by simp)]
      simp [pMonomial, z]) (i, z)
    simpa using this

end Desingularization.LogResolution.ThickLocalUniformization
