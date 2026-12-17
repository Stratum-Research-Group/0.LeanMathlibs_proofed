import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.AddVariablesEquiv
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianDerivations

structure IsSubringOfLocalizationAway {B B₂ : Type u} [CommRing B] [CommRing B₂] (β : B →+* B₂) (c : B) : Prop where
  ker : ∀ b, β b = 0 → ∃ n : ℕ, c ^ n * b = 0
  den : ∀ z, ∃ (n : ℕ) (r : B), β c ^ n * z = β r
  nzd : β c ∈ nonZeroDivisors B₂
  ft : β.FiniteType

theorem IsSubringOfLocalizationAway.map_mem_nonZeroDivisors_of_isSubringOfLocalizationAway {B B₂ : Type u} [CommRing B] [CommRing B₂] {β : B →+* B₂} {c : B} (h : IsSubringOfLocalizationAway β c) {π : B}
    (hπ : π ∈ nonZeroDivisors B) : β π ∈ nonZeroDivisors B₂ := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  obtain ⟨n, r, hr⟩ := h.den z
  obtain ⟨j, hj⟩ := h.ker (r * π) (by rw [map_mul, ← hr, mul_assoc, hz, mul_zero])
  have h0 : c ^ j * r = 0 := (mem_nonZeroDivisors_iff_right.1 hπ) _ (by rw [mul_assoc]; exact hj)
  have key : z * β c ^ (j + n) = 0 := by
    rw [pow_add, mul_comm, mul_assoc, hr, ← map_pow, ← map_mul, h0, map_zero]
  exact (mem_nonZeroDivisors_iff_right.1 (pow_mem h.nzd _)) _ key

theorem exists_C_prod_pow_mul_sub_C_mem {R : Type u} [CommRing R] {r : ℕ} (c y : Fin r → R) (I : Ideal (MvPolynomial (Fin r) R))
    (hI : ∀ k, C (c k) * X k - C (y k) ∈ I) (G : MvPolynomial (Fin r) R) :
    ∃ (d : ℕ) (a : R), C (∏ k, c k) ^ d * G - C a ∈ I := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨0, a, by simp⟩
  | add f g hf hg =>
    obtain ⟨d, a, ha⟩ := hf
    obtain ⟨e, b, hb⟩ := hg
    refine ⟨d + e, (∏ k, c k) ^ e * a + (∏ k, c k) ^ d * b, ?_⟩
    have hmem := I.add_mem (I.mul_mem_left (C (∏ k, c k) ^ e) ha) (I.mul_mem_left (C (∏ k, c k) ^ d) hb)
    convert hmem using 1
    simp only [map_add, map_mul, map_pow]; ring
  | mul_X f k hf =>
    obtain ⟨d, a, ha⟩ := hf
    obtain ⟨w, hw⟩ : c k ∣ ∏ k, c k := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    refine ⟨d + 1, a * w * y k, ?_⟩
    have hmem := I.add_mem (I.mul_mem_left (C (∏ k, c k) * X k) ha) (I.mul_mem_left (C (a * w)) (hI k))
    convert hmem using 1
    rw [hw]; simp only [map_mul]; ring

theorem exists_uniform_pow_mul_eq_zero_of_map_eq_zero {E B₂ : Type u} [CommRing E] [IsNoetherianRing E] [CommRing B₂] (ψ : E →+* B₂) (π : E)
    (h : ∀ x, ψ x = 0 → ∃ n : ℕ, π ^ n * x = 0) : ∃ n : ℕ, ∀ x, ψ x = 0 → π ^ n * x = 0 := by
  classical
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian (RingHom.ker ψ) : (RingHom.ker ψ).FG)
  choose! f hf using h
  refine ⟨s.sup f, fun x hx => ?_⟩
  have hx' : x ∈ Submodule.span E (s : Set E) := hs ▸ hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx =>
    have h1 : ψ x = 0 := by
      have hk : x ∈ RingHom.ker ψ := hs ▸ Submodule.subset_span hx
      exact hk
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := f) hx)
    rw [hj, add_comm, pow_add, mul_assoc, hf x h1, mul_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, mul_left_comm, hx, mul_zero]

theorem resolvesBlowupsCenteredOnZeroLocus_of_jacobianDet_dvd (hCompleteIntersectionResolves : CompleteIntersectionResolvesCharZero.{u}) (hI : CenteredResolutionOfRingEquivAssociated.{u}) (hT : CenteredResolutionIffQuotientPowTorsion.{u}) (κ : Type u) [Field κ] [CharZero κ] (m N : ℕ) [IsNoetherianRing (MvPolynomialOverPowerSeries κ m N)] {B₂ : Type u} [CommRing B₂] (ψ₀ : MvPolynomialOverPowerSeries κ m N →+* B₂)
    {l r : ℕ} (F : Fin l → MvPolynomialOverPowerSeries κ m N) (s : Fin l → Fin m ⊕ Fin N) (π : MvPolynomialOverPowerSeries κ m N) (M : ℕ) (c y : Fin r → MvPolynomialOverPowerSeries κ m N)
    (ξ : Fin r → B₂) (hF : ∀ i, ψ₀ (F i) = 0) (hξ : ∀ k, ψ₀ (c k) * ξ k = ψ₀ (y k))
    (hsurj : Function.Surjective (eval₂Hom ψ₀ ξ))
    (hc : ∀ k, ∃ k', c k ∣ c k' ∧ y k' = π ^ M) (hj : ∃ k, jacobianDet (pderivOverPowerSeries κ m N ∘ s) F ∣ c k)
    (ht : ∀ i, ∃ k, c k = π ∧ y k = tVarOverPowerSeries κ N i)
    (hker : ∀ a, ψ₀ a = 0 → ∃ n : ℕ, (∏ k, c k) ^ n * a ∈ Ideal.span (Set.range F)) : ResolvesBlowupsCenteredOnZeroLocus B₂ (ψ₀ π) := by
  classical
  set F' : Fin (l + r) → MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N) := Fin.append (fun i => C (F i)) fun k => C (c k) * X k - C (y k) with hF'
  set I := Ideal.span (Set.range F') with hId
  have hI1 : ∀ k, C (c k) * X k - C (y k) ∈ I := fun k =>
    Ideal.subset_span ⟨Fin.natAdd l k, by simp [hF']⟩
  have hI2 : ∀ a ∈ Ideal.span (Set.range F), C a ∈ I := fun a ha => by
    have hle' : (Ideal.span (Set.range F)).map (C : _ →+* MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) ≤ I := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact Ideal.subset_span ⟨Fin.castAdd r i, by simp [hF']⟩
    exact hle' (Ideal.mem_map_of_mem _ ha)
  let q := Ideal.Quotient.mk I
  have hdv : ∀ k, q (C (c k)) ∣ q (C π) ^ M := fun k => by
    obtain ⟨k', h1, h2⟩ := hc k
    have h3 : q (C (c k')) * q (X k') = q (C π) ^ M := by
      rw [← map_mul, ← map_pow, ← map_pow, ← h2]; exact Ideal.Quotient.eq.2 (hI1 k')
    exact (map_dvd q (map_dvd C h1)).trans ⟨_, h3.symm⟩
  have hP : q (C (∏ k, c k)) ∣ q (C π) ^ (M * r) := by
    rw [map_prod, map_prod, pow_mul]
    refine (Finset.prod_dvd_prod_of_dvd _ _ fun k _ => hdv k).trans ?_
    simp
  have hloc := resolvesBlowupsCenteredOnZeroLocus_quotient_of_ringEquiv hCompleteIntersectionResolves hI κ m (r + N) (mvPolynomialEquivAddVars κ m N r) (fun i => C (tVarOverPowerSeries κ N i)) (mvPolynomialEquivAddVars_C_tVarOverPowerSeries κ m N r) F'
    (Fin.append (fun j => extendDerMvPolynomial (pderivOverPowerSeries κ m N (s j)) 0) fun k => extendDerMvPolynomial zeroDer (Pi.single k 1))
    (Fin.append (fun j => Sum.map id (Fin.natAdd r) (s j)) fun k => Sum.inr (Fin.castAdd N k)) (fun j x => by
      induction j using Fin.addCases with
      | left j => rw [Fin.append_left, Fin.append_left]; exact pderivOverPowerSeries_natAdd_mvPolynomialEquivAddVars κ m N r (s j) x
      | right k => rw [Fin.append_right, Fin.append_right]; exact pderivOverPowerSeries_castAdd_mvPolynomialEquivAddVars κ m N r k x)
    (C π) (M + M * r) (fun i => by
      obtain ⟨k, h1, h2⟩ := ht i
      have h3 := hI1 k
      rw [h1, h2] at h3
      have e : (C (tVarOverPowerSeries κ N i) : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) = C π * X k - (C π * X k - C (tVarOverPowerSeries κ N i)) := by ring
      rw [e]
      exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right h3)) (by
      rw [hF', jacobianDet_append]
      obtain ⟨k, hk⟩ := hj
      have h1 : q (C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k)) ∣ q (C π ^ (M + M * r)) := by
        rw [map_mul, map_mul, map_pow, pow_add]
        exact mul_dvd_mul ((map_dvd q (map_dvd C hk)).trans (hdv k)) hP
      obtain ⟨w, hw⟩ := h1
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul] at hw
      have h2 := Ideal.Quotient.eq.1 hw
      have e : (C π : MvPolynomial (Fin r) (MvPolynomialOverPowerSeries κ m N)) ^ (M + M * r) =
        C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k) * w + (C π ^ (M + M * r) - C (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F * ∏ k, c k) * w) := by ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
        (Ideal.mem_sup_right h2))
  have hle : ∀ G ∈ I, eval₂Hom ψ₀ ξ G = 0 := fun G hG => by
    have hsub : I ≤ RingHom.ker (eval₂Hom ψ₀ ξ) := by
      rw [hId, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun k => ?_) i
      · simp [hF', hF]
      · simp [hF', hξ]
    exact hsub hG
  let ψ := Ideal.Quotient.lift I (eval₂Hom ψ₀ ξ) hle
  obtain ⟨n, hn⟩ := exists_uniform_pow_mul_eq_zero_of_map_eq_zero ψ (q (C π)) fun x hx => by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨d, a, ha⟩ := exists_C_prod_pow_mul_sub_C_mem c y I hI1 G
    have hG : eval₂Hom ψ₀ ξ G = 0 := hx
    have h0 : ψ₀ a = 0 := by
      have h4 := hle _ ha
      rw [map_sub, map_mul, hG, mul_zero, zero_sub, neg_eq_zero] at h4
      simpa using h4
    obtain ⟨e, he⟩ := hker a h0
    have h1 : q (C (∏ k, c k)) ^ (e + d) * q G = 0 := by
      rw [← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      have h5 := I.add_mem (I.mul_mem_left (C (∏ k, c k) ^ e) ha) (hI2 _ he)
      convert h5 using 1
      simp only [map_mul, map_pow]; ring
    obtain ⟨w, hw⟩ := pow_dvd_pow_of_dvd hP (e + d)
    exact ⟨M * r * (e + d), by rw [pow_mul, hw, mul_right_comm, h1, zero_mul]⟩
  have hs : Function.Surjective ψ := fun z => by
    obtain ⟨G, hG⟩ := hsurj z
    exact ⟨q G, hG⟩
  have hres := (hT _ _ ψ (q (C π)) n hs hn).1 hloc
  have e : ψ (q (C π)) = ψ₀ π := by simp [ψ, q]
  rwa [e] at hres

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.JacobianDerivations
