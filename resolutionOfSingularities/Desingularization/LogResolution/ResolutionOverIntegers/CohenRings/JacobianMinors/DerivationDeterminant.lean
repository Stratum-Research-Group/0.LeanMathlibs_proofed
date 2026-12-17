import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.IndependenceSpreading
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
namespace CotangentIndependence

open IsLocalRing MvPolynomial

universe u

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem height_le_of_natCast_notMem {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) {N : ℕ} (Q : Ideal (MvPolynomial (Fin N) Λ)) [Q.IsPrime]
    (hpQ : (p : MvPolynomial (Fin N) Λ) ∉ Q) : Q.height ≤ ((m + N : ℕ) : ℕ∞) := by
  have := hB.noeth
  have hpq : (p : Λ) ∉ Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ) := by
    rw [Ideal.mem_comap, map_natCast]; exact hpQ
  have pmem : (p : Λ) ∈ maximalIdeal Λ := hB.maxl ▸ Ideal.subset_span (Set.mem_insert _ _)
  have hqlt : Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ) < maximalIdeal Λ :=
    lt_of_le_of_ne (le_maximalIdeal Ideal.IsPrime.ne_top') (fun h => hpq (h ▸ pmem))
  have hq : (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)).height ≤ m := by
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hqlt
    have h2 : ((maximalIdeal Λ).height : WithBot ℕ∞) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
      rw [maximalIdeal_height_eq_ringKrullDim, hB.dim]
    have h3 : (maximalIdeal Λ).height = ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast h2
    rw [h3] at h1
    push_cast at h1
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 h1
  have hdisj : Disjoint ((Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)).primeCompl.map
      (C (σ := Fin N)) : Set (MvPolynomial (Fin N) Λ)) (Q : Set _) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ hmem
    exact ha hmem
  have e1 := IsLocalization.height_map_of_disjoint
    (S := MvPolynomial (Fin N) (Localization.AtPrime (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ))))
    ((Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)).primeCompl.map (C (σ := Fin N))) Q hdisj
  have hP := IsLocalization.isPrime_of_isPrime_disjoint
    ((Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)).primeCompl.map (C (σ := Fin N)))
    (MvPolynomial (Fin N) (Localization.AtPrime (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)))) Q inferInstance hdisj
  have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := Q.map (algebraMap (MvPolynomial (Fin N) Λ)
    (MvPolynomial (Fin N) (Localization.AtPrime (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ))))))
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    IsLocalization.AtPrime.ringKrullDim_eq_height (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)), e1,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h3
  have h4 : Q.height ≤ (Q.comap (C : Λ →+* MvPolynomial (Fin N) Λ)).height + N := by exact_mod_cast h3
  refine h4.trans ?_
  push_cast
  gcongr

theorem derivation_mem_of_mem_sq {A : Type*} [CommRing A] (δ : Derivation ℤ A A) (Q : Ideal A) {x : A} (hx : x ∈ Q ^ 2) :
    δ x ∈ Q := by
  let J : Ideal A :=
    { carrier := {z | z ∈ Q ∧ δ z ∈ Q}
      add_mem' := fun ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [map_add]; exact Q.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨Q.zero_mem, by rw [map_zero]; exact Q.zero_mem⟩
      smul_mem' := fun c z hz => ⟨Q.mul_mem_left c hz.1, by
        rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact Q.add_mem (Q.mul_mem_left _ hz.2) (Q.mul_mem_right _ hz.1)⟩ }
  have hle : Q ^ 2 ≤ J := by
    rw [pow_two]
    refine Ideal.mul_le.2 fun r hr s hs => ⟨Q.mul_mem_left _ hs, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Q.add_mem (Q.mul_mem_right _ hr) (Q.mul_mem_right _ hs)
  exact (hle hx).2

theorem forall_mem_of_det_derivation_notMem {A : Type*} [CommRing A] (Q : Ideal A) [Q.IsPrime] {n : ℕ} (x : Fin n → A)
    (hx : ∀ k, x k ∈ Q) (δ : Fin n → Derivation ℤ A A) (hdet : (Matrix.of fun a k => δ a (x k)).det ∉ Q) :
    ∀ (l : Fin n → A) (h : A), h ∉ Q → h * ∑ k, l k * x k ∈ Q ^ 2 → ∀ k, l k ∈ Q := by
  intro l h hh hm
  let π := Ideal.Quotient.mk Q
  let Mb : Matrix (Fin n) (Fin n) (A ⧸ Q) := fun a k => π (δ a (x k))
  have hdetb : Mb.det ≠ 0 := by
    have h0 : π (Matrix.of fun a k => δ a (x k)).det = Mb.det := by rw [RingHom.map_det]; rfl
    rw [← h0]; exact fun h0 => hdet (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  have hv : Mb.mulVec (fun k => π (l k)) = 0 := by
    funext a
    have h1 := derivation_mem_of_mem_sq (δ a) Q hm
    have hS : ∑ k, l k * x k ∈ Q := Q.sum_mem fun k _ => Q.mul_mem_left _ (hx k)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_sum] at h1
    have h2 : h * ∑ k, l k * δ a (x k) ∈ Q := by
      have e2 : h * ∑ k, δ a (l k * x k) = h * ∑ k, l k * δ a (x k) + h * ∑ k, x k * δ a (l k) := by
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have h3 : h * ∑ k, δ a (l k * x k) ∈ Q := by
        have := Q.sub_mem h1 (Q.mul_mem_right (δ a h) hS)
        rwa [add_sub_cancel_right] at this
      rw [e2] at h3
      have h4 : h * ∑ k, x k * δ a (l k) ∈ Q :=
        Q.mul_mem_left _ (Q.sum_mem fun k _ => Q.mul_mem_right _ (hx k))
      simpa using Q.sub_mem h3 h4
    have h5 : π h * ∑ k, π (δ a (x k)) * π (l k) = 0 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem.2 h2, map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_comm]
    have hπh : π h ≠ 0 := fun h0 => hh (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    simpa [Matrix.mulVec, dotProduct, Mb] using (mul_eq_zero.1 h5).resolve_left hπh
  have hz := Matrix.eq_zero_of_mulVec_eq_zero hdetb hv
  intro k
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun hz k)

end CotangentIndependence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
