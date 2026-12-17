import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {p : ℕ} [Fact p.Prime]

namespace SquareZeroExtensionUniqueness

lemma add_pow_of_sq_eq_zero {B : Type*} [CommRing B] (x d : B) (hd : d * d = 0) (n : ℕ) :
    (x + d) ^ (n + 1) = x ^ (n + 1) + ((n : B) + 1) * x ^ n * d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    have : (x ^ (n + 1) + ((n : B) + 1) * x ^ n * d) * (x + d) =
        x ^ (n + 1 + 1) + ((n : B) + 1 + 1) * x ^ (n + 1) * d + ((n : B) + 1) * x ^ n * (d * d) := by ring
    rw [this, hd, mul_zero, add_zero]
    push_cast
    ring

lemma pow_eq_pow_of_sub_mem_of_sq_eq_bot {B : Type*} [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥) (hp : (p : B) = 0) (x y : B)
    (h : x - y ∈ I) : x ^ p = y ^ p := by
  have hd : (x - y) * (x - y) = 0 := by
    have : (x - y) * (x - y) ∈ I ^ 2 := by rw [pow_two]; exact Ideal.mul_mem_mul h h
    rw [hI] at this
    exact (Submodule.mem_bot _).mp this
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have e := add_pow_of_sq_eq_zero y (x - y) hd k
  rw [add_sub_cancel, ← hk] at e
  have hk' : ((k : B) + 1) = 0 := by
    have : ((k + 1 : ℕ) : B) = 0 := by rw [← hk]; exact hp
    exact_mod_cast this
  rw [e, hk', zero_mul, zero_mul, add_zero]

lemma eq_of_isPBasis_of_sq_eq_bot {S B : Type*} [CommRing S] [CommRing B] {d : ℕ} (t : Fin d → S)
    (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i)))
    (I : Ideal B) (hI : I ^ 2 = ⊥) (hp : (p : B) = 0) (g₁ g₂ : S →+* B) (hg : ∀ i, g₁ (t i) = g₂ (t i))
    (hq : ∀ s, g₁ s - g₂ s ∈ I) : g₁ = g₂ := by
  have hk : ∀ g : S →+* B, Ideal.span {(p : S)} ≤ RingHom.ker g := fun g => by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_natCast, hp]
  let G₁ := Ideal.Quotient.lift _ g₁ (hk g₁)
  let G₂ := Ideal.Quotient.lift _ g₂ (hk g₂)
  have hG : ∀ g : S →+* B, ∀ s, Ideal.Quotient.lift _ g (hk g) (Ideal.Quotient.mk _ s) = g s :=
    fun g s => Ideal.Quotient.lift_mk _ _ _
  ext s
  obtain ⟨c, hc, -⟩ := ht (Ideal.Quotient.mk _ s)
  rw [← hG g₁, ← hG g₂, hc]
  simp only [map_sum, map_mul, map_pow, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting.monomial, map_prod]
  refine Finset.sum_congr rfl fun α _ => ?_
  congr 1
  · obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (c α)
    rw [← hx, hG g₁, hG g₂]
    exact pow_eq_pow_of_sub_mem_of_sq_eq_bot I hI hp _ _ (hq x)
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [hG g₁, hG g₂, hg]

variable {n : ℕ} {S : Type u} [CommRing S]

noncomputable def baseRingToChartRing (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) : S →+* TorsorAlgebra p C J r' :=
  (algebraMap (MvPolynomial (↥J ⊕ Fin r') (QuotientPMonomial p C)) (TorsorAlgebra p C J r')).comp
    (MvPolynomial.C.comp (Ideal.Quotient.mk (Ideal.span {(p : S), ∏ i, C.coord i ^ C.α i})))

lemma natCast_p_eq_zero (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) : ((p : ℕ) : TorsorAlgebra p C J r') = 0 := by
  rw [← map_natCast (baseRingToChartRing C J r') p]
  simp only [baseRingToChartRing, RingHom.comp_apply]
  rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (Set.mem_insert _ _)), map_zero, map_zero]

lemma isUnit_unitCoord (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) (r' : ℕ) (v : ↥J ⊕ Fin r') :
    IsUnit (torsorVar p C J r' v) := by
  have hd : IsUnit (algebraMap _ (TorsorAlgebra p C J r') (torsorDenominator p C J r')) := IsLocalization.Away.algebraMap_isUnit _
  refine isUnit_of_dvd_unit ?_ hd
  refine map_dvd _ ?_
  rcases v with i | e
  · exact Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  · exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _

variable (kb : Type u)

lemma unitCoord_inl_eq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (i : ↥J) :
    torsorVar p C J r' (Sum.inl i) = polynomialToTorsorAlgebra p kb C J lab (MvPolynomial.X (Sum.inr i.1)) := by
  simp [polynomialToTorsorAlgebra, torsorRadiusCoord, i.2]

lemma unitCoord_inr_eq (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (e : Fin r') :
    torsorVar p C J r' (Sum.inr e) = polynomialToTorsorAlgebra p kb C J lab (MvPolynomial.X (Sum.inl (lab.symm (Sum.inr e)))) := by
  simp [polynomialToTorsorAlgebra, torsorCoord]

lemma ofChartRing_coord_eq_X_of_not_mem (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (l : Fin n)
    (hl : l ∉ J) : ofChartRing p C J r' (C.coord l) = polynomialToTorsorAlgebra p kb C J lab (MvPolynomial.X (Sum.inr l)) := by
  simp [polynomialToTorsorAlgebra, torsorRadiusCoord, hl]

lemma ofChartRing_coord_mul_torsorVar_eq_X (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (i : ↥J) :
    ofChartRing p C J r' (C.coord i.1) * torsorVar p C J r' (Sum.inl i) =
      polynomialToTorsorAlgebra p kb C J lab (MvPolynomial.X (Sum.inl (lab.symm (Sum.inl i)))) := by
  simp [polynomialToTorsorAlgebra, torsorCoord]

lemma ringHom_ext_of_sq_eq_bot (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') {B : Type*}
    [CommRing B] (I : Ideal B) (hI : I ^ 2 = ⊥) (f₁ f₂ : TorsorAlgebra p C J r' →+* B)
    (hc : ∀ x, f₁ (polynomialToTorsorAlgebra p kb C J lab x) = f₂ (polynomialToTorsorAlgebra p kb C J lab x))
    (hq : ∀ x, Ideal.Quotient.mk I (f₁ x) = Ideal.Quotient.mk I (f₂ x)) : f₁ = f₂ := by
  have hlam : ∀ v, f₁ (torsorVar p C J r' v) = f₂ (torsorVar p C J r' v) := by
    rintro (i | e)
    · rw [unitCoord_inl_eq kb C J lab]; exact hc _
    · rw [unitCoord_inr_eq kb C J lab]; exact hc _
  have ht : ∀ l, f₁ (ofChartRing p C J r' (C.coord l)) = f₂ (ofChartRing p C J r' (C.coord l)) := by
    intro l
    by_cases hl : l ∈ J
    · have h := hc (MvPolynomial.X (Sum.inl (lab.symm (Sum.inl ⟨l, hl⟩))))
      rw [← ofChartRing_coord_mul_torsorVar_eq_X kb C J lab ⟨l, hl⟩, map_mul, map_mul, hlam] at h
      have hu : IsUnit (f₂ (torsorVar p C J r' (Sum.inl ⟨l, hl⟩))) := (isUnit_unitCoord C J r' _).map f₂
      exact hu.mul_left_injective h
    · rw [ofChartRing_coord_eq_X_of_not_mem kb C J lab l hl]; exact hc _
  have hpB : ((p : ℕ) : B) = 0 := by rw [← map_natCast f₁, natCast_p_eq_zero, map_zero]
  have hS : f₁.comp (baseRingToChartRing C J r') = f₂.comp (baseRingToChartRing C J r') := by
    refine eq_of_isPBasis_of_sq_eq_bot (fun i => C.τ (MvPolynomial.X i)) C.fpair.2.2 I hI hpB _ _ (fun i => ht i) ?_
    intro s
    exact Ideal.Quotient.eq.mp (hq _)
  apply IsLocalization.ringHom_ext (Submonoid.powers (torsorDenominator p C J r'))
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact RingHom.congr_fun hS s
  · intro v; exact hlam v

end SquareZeroExtensionUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.SquareZeroExtensionUniqueness in
theorem torsorAlgebraFormallyUnramified : TorsorAlgebraFormallyUnramified.{u} p := by
  intro kb n S _ C J r r' lab _
  letI := (polynomialToTorsorAlgebra p kb C J lab).toAlgebra
  show Algebra.FormallyUnramified (IntegralCoordinateRing kb r n) (TorsorAlgebra p C J r')
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI f₁ f₂ h
  have e := ringHom_ext_of_sq_eq_bot kb C J lab I hI f₁.toRingHom f₂.toRingHom
    (fun x => (f₁.commutes x).trans (f₂.commutes x).symm)
    (fun x => AlgHom.congr_fun h x)
  ext x
  exact RingHom.congr_fun e x

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
