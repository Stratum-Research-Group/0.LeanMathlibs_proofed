import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.AlgebraicIndependence
section
universe u
open MvPolynomial

variable {k A : Type u} [CommRing k] [IsDomain k] [IsNoetherianRing k] [CommRing A] [IsDomain A]
  [Algebra k A] [FaithfulSMul k A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.exists_eq_C_pow_mul_not_mem_span (p : k) (hp : ¬ IsUnit p) {s : ℕ} (F : MvPolynomial (Fin s) k) (hF : F ≠ 0) :
    ∃ (e : ℕ) (G : MvPolynomial (Fin s) k), F = C p ^ e * G ∧ G ∉ Ideal.span {C p} := by
  classical
  set P : Ideal (MvPolynomial (Fin s) k) := Ideal.span {C p} with hPdef
  have hP : P ≠ ⊤ := by
    rw [hPdef, Ne, Ideal.span_singleton_eq_top]
    intro h
    exact hp (by simpa using h.map (MvPolynomial.constantCoeff (R := k) (σ := Fin s)))
  have hinf := Ideal.iInf_pow_eq_bot_of_isDomain P hP
  have hex : ∃ e, F ∉ P ^ e := by
    by_contra h
    apply hF
    have : F ∈ ⨅ i, P ^ i := Submodule.mem_iInf _ |>.mpr fun e => not_not.mp fun h' => h ⟨e, h'⟩
    rw [hinf] at this
    simpa using this
  have he : F ∉ P ^ Nat.find hex := Nat.find_spec hex
  have e0 : Nat.find hex ≠ 0 := by
    intro h
    apply he
    rw [h, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero e0
  have hmem : F ∈ P ^ e' := by
    have := Nat.find_min hex (show e' < Nat.find hex by omega)
    simpa using this
  rw [hPdef, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
  obtain ⟨G, hG⟩ := hmem
  refine ⟨e', G, hG, fun hGP => he ?_⟩
  rw [he', pow_succ, hG]
  exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) hGP

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.algebraicIndependent_of_algebraicIndependent_quotient (p : k) (hp : ¬ IsUnit p) (hp0 : p ≠ 0) (J : Ideal A) [J.LiesOver (Ideal.span {p})]
    {s : ℕ} (x : Fin s → A)
    (hx : AlgebraicIndependent (k ⧸ Ideal.span {p}) (fun i => Ideal.Quotient.mk J (x i))) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro F hF
  by_contra hF0
  obtain ⟨e, G, rfl, hG⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.exists_eq_C_pow_mul_not_mem_span p hp F hF0
  have hpA : algebraMap k A p ≠ 0 := by
    intro h
    exact hp0 (FaithfulSMul.algebraMap_injective k A (h.trans (map_zero _).symm))
  have hG0 : aeval x G = 0 := by
    rw [map_mul, map_pow, aeval_C] at hF
    exact (mul_eq_zero.mp hF).resolve_left (pow_ne_zero _ hpA)
  have hmap : MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {p})) G ≠ 0 := by
    intro h
    apply hG
    have : G ∈ RingHom.ker (MvPolynomial.map (σ := Fin s) (Ideal.Quotient.mk (Ideal.span {p}))) := h
    rwa [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton] at this
  apply hmap
  apply (algebraicIndependent_iff_injective_aeval.mp hx)
  rw [map_zero]
  have h1 : aeval (fun i => Ideal.Quotient.mk J (x i))
      (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {p})) G)
      = aeval (fun i => Ideal.Quotient.mk J (x i)) G := by
    rw [← Ideal.Quotient.algebraMap_eq]
    exact MvPolynomial.aeval_map_algebraMap (k ⧸ Ideal.span {p}) _ G
  rw [h1]
  have h2 := congrArg (fun f => f G) (MvPolynomial.comp_aeval (R := k) x (Ideal.Quotient.mkₐ k J))
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h2
  rw [← h2, hG0, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.DimensionOverPrime.AlgebraicIndependence
