import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isDistinguished_natCast (V : PerfectCompleteValuation p O) : IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by simp, isUnit_one, by rw [WittVector.teichmuller_zero, mul_one, zero_add]⟩

theorem constantCoeff_teichmuller (a : O) : WittVector.constantCoeff (WittVector.teichmuller p a) = a :=
  WittVector.teichmuller_coeff_zero p a

theorem sub_teichmuller_constantCoeff_mem_span_p (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (x : WittVector p O) :
    x - WittVector.teichmuller p (WittVector.constantCoeff x) ∈
      Ideal.span {(p : WittVector p O)} := by
  have hpp : untiltNorm V (p : WittVector p O) (p : WittVector p O) ≤ V.v 0 := by
    rw [map_zero, le_zero_iff, ((hN _ (isDistinguished_natCast V)).2.2.2.2.1 _)]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨e, he⟩ := quotSpanEquivUntiltQuot_of_untiltNormIsValuation V hN (p : WittVector p O) 0 (isDistinguished_natCast V) hpp
  have hI : Ideal.span ({WittVector.teichmuller p 0, (p : WittVector p O)} :
      Set (WittVector p O)) = Ideal.span {(p : WittVector p O)} := by
    rw [WittVector.teichmuller_zero, Ideal.span_insert_zero]
  obtain ⟨y, hy⟩ := e.surjective (Ideal.Quotient.mk _ x)
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [he, Ideal.Quotient.eq, hI] at hy
  have hb : WittVector.constantCoeff x = b := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hy
    have := congrArg WittVector.constantCoeff hc
    rw [map_mul, map_sub, map_natCast, CharP.cast_eq_zero, mul_zero, constantCoeff_teichmuller] at this
    exact (sub_eq_zero.mp this.symm).symm
  rw [hb, ← neg_sub, ← Ideal.neg_mem_iff, neg_neg]
  exact hy

theorem norm_p_eq_valuation_constantCoeff (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (x : WittVector p O) :
    untiltNorm V (p : WittVector p O) x = V.v (WittVector.constantCoeff x) := by
  have h := hN _ (isDistinguished_natCast V)
  rw [h.2.2.2.2.2.2.1 x _ (sub_teichmuller_constantCoeff_mem_span_p V hN x), h.1]

section

variable {N : ℕ} {w : MvPolynomial (Fin N) ℤ → ℝ≥0}

theorem apply_eq_zero_of_forall_p_dvd_coeff (hw : IsMulUltrametricSeminorm w) (hwp : w (p : _) = 0) (h : MvPolynomial (Fin N) ℤ)
    (hd : ∀ m, (p : ℤ) ∣ h.coeff m) : w h = 0 := by
  rw [← mem_seminormKer hw, h.as_sum]
  refine Ideal.sum_mem _ fun m _ => ?_
  obtain ⟨k, hk⟩ := hd m
  rw [hk, ← MvPolynomial.C_mul_monomial]
  refine Ideal.mul_mem_right _ _ ?_
  rw [mem_seminormKer, map_natCast]
  exact hwp

theorem apply_eq_of_map_zmod_eq (hw : IsMulUltrametricSeminorm w) (hwp : w (p : _) = 0) {g g' : MvPolynomial (Fin N) ℤ}
    (h : MvPolynomial.map (Int.castRingHom (ZMod p)) g = MvPolynomial.map (Int.castRingHom (ZMod p)) g') :
    w g = w g' := by
  apply seminorm_eq_of_sub_eq_zero hw
  apply apply_eq_zero_of_forall_p_dvd_coeff hw hwp
  intro m
  have := congrArg (MvPolynomial.coeff m) h
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, eq_intCast, eq_intCast,
    ZMod.intCast_eq_intCast_iff_dvd_sub] at this
  rw [MvPolynomial.coeff_sub, ← neg_sub, dvd_neg]
  exact this

end

theorem exists_isDistinguished_norm_eq_of_apply_p_eq_zero (V : PerfectCompleteValuation p O) (hN : UntiltNormIsValuation V) (hF : SeminormEqEvalZMod V) (N : ℕ)
    (w : MvPolynomial (Fin N) ℤ → ℝ≥0) (hw : IsMulUltrametricSeminorm w) (hw1 : ∀ f, w f ≤ 1)
    (hwp : w (p : _) = 0) :
    ∃ (ξ : WittVector p O) (η : MvPolynomial (Fin N) ℤ →+* UntiltRing V ξ), IsDistinguished V ξ ∧
      ∀ r, untiltRingNorm V ξ (η r) = w r := by
  set π : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) (ZMod p) :=
    MvPolynomial.map (Int.castRingHom (ZMod p)) with hπdef
  have hπ : Function.Surjective π := MvPolynomial.map_surjective _ (ZMod.intCast_surjective)
  set w0 : MvPolynomial (Fin N) (ZMod p) → ℝ≥0 := fun f => w (Function.surjInv hπ f) with hw0
  have key : ∀ g, w0 (π g) = w g := fun g =>
    apply_eq_of_map_zmod_eq hw hwp (Function.surjInv_eq hπ (π g))
  have hs0 : IsMulUltrametricSeminorm w0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_zero π, key, hw.1]
    · rw [← map_one π, key, hw.2.1]
    · intro x y
      obtain ⟨g, rfl⟩ := hπ x
      obtain ⟨h, rfl⟩ := hπ y
      rw [← map_mul, key, key, key, hw.2.2.1]
    · intro x y
      obtain ⟨g, rfl⟩ := hπ x
      obtain ⟨h, rfl⟩ := hπ y
      rw [← map_add, key, key, key]
      exact hw.2.2.2 g h
  obtain ⟨τ, hτ⟩ := hF N w0 hs0 (fun f => hw1 _)
  refine ⟨(p : WittVector p O), (Ideal.Quotient.mk _).comp
    (MvPolynomial.eval₂Hom (Int.castRingHom (WittVector p O))
      fun i => WittVector.teichmuller p (τ i)), isDistinguished_natCast V, fun g => ?_⟩
  rw [RingHom.comp_apply, untiltRingNorm_mk V hN (isDistinguished_natCast V), norm_p_eq_valuation_constantCoeff V hN, MvPolynomial.map_eval₂Hom,
    ← key, hτ, hπdef, MvPolynomial.eval₂_map]
  have h1 : WittVector.constantCoeff.comp (Int.castRingHom (WittVector p O)) =
      (ZMod.castHom (dvd_refl p) O).comp (Int.castRingHom (ZMod p)) := RingHom.ext_int _ _
  have h2 : (fun i => WittVector.constantCoeff (WittVector.teichmuller p (τ i))) = τ :=
    funext fun i => constantCoeff_teichmuller _
  rw [h1, h2, MvPolynomial.coe_eval₂Hom]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PointOfMultiplicativeSeminorm
