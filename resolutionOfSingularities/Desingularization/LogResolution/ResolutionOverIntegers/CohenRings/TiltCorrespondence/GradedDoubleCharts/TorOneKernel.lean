import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.LocalFlatnessCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient

universe u

theorem ker_inf_span_le_span_mul_ker_of_torOneVanishes {P Q A : Type*} [CommRing P] [CommRing Q] [CommRing A]
    [Algebra P Q] [Algebra Q A] [Algebra P A] [IsScalarTower P Q A] {r : ℕ} (g : Fin r → P)
    (hsurj : Function.Surjective (algebraMap Q A)) (h : TorOneVanishes P A g) :
    RingHom.ker (algebraMap Q A) ⊓ spanRange (fun i => algebraMap P Q (g i)) ≤
      spanRange (fun i => algebraMap P Q (g i)) * RingHom.ker (algebraMap Q A) := by
  rintro f ⟨hfI, hfJ⟩
  obtain ⟨q, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hfJ
  have ha : ∑ i, g i • algebraMap Q A (q i) = 0 := by
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sum] at hfI
    rw [← hfI]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P Q A, ← map_mul, mul_comm]
  have key : ∀ a ∈ Submodule.span P {v : Fin r → A | ∃ (s : Fin r → P) (m : A),
      ∑ i, s i * g i = 0 ∧ v = fun i => s i • m},
      ∃ q' : Fin r → Q, (∀ i, algebraMap Q A (q' i) = a i) ∧
        ∑ i, q' i * algebraMap P Q (g i) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨s, m, hs, rfl⟩ := hv
      obtain ⟨mt, rfl⟩ := hsurj m
      refine ⟨fun i => algebraMap P Q (s i) * mt, fun i => ?_, ?_⟩
      · dsimp only
        rw [map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def]
      · have e : ∀ i, algebraMap P Q (s i) * mt * algebraMap P Q (g i) =
            algebraMap P Q (s i * g i) * mt := fun i => by rw [map_mul]; ring
        simp only [e, ← Finset.sum_mul, ← map_sum, hs, map_zero, zero_mul]
    | zero => exact ⟨0, fun i => by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨qx, hqx, hx0⟩ := hx
      obtain ⟨qy, hqy, hy0⟩ := hy
      exact ⟨qx + qy, fun i => by simp [hqx, hqy], by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx0, hy0, add_zero]⟩
    | smul c x _ hx =>
      obtain ⟨qx, hqx, hx0⟩ := hx
      refine ⟨fun i => algebraMap P Q c * qx i, fun i => ?_, ?_⟩
      · rw [map_mul, hqx, ← IsScalarTower.algebraMap_apply, Pi.smul_apply, Algebra.smul_def]
      · simp only [mul_assoc, ← Finset.mul_sum, hx0, mul_zero]
  obtain ⟨q', hq', hq'0⟩ := key _ (h _ ha)
  have e : ∑ i, q i * algebraMap P Q (g i) = ∑ i, algebraMap P Q (g i) * (q i - q' i) := by
    rw [← sub_zero (∑ i, q i * algebraMap P Q (g i)), ← hq'0, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  refine Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩) ?_
  simp only [RingHom.mem_ker, map_sub, hq', sub_self]

theorem ker_inf_span_X_le_span_mul_ker_of_isPartRegularSystemOfParameters {O : Type u} [CommRing O] [IsRegularLocalRing O] {r : ℕ} (x : Fin r → O)
    (α : Fin r → ℕ) (hx : IsPartRegularSystemOfParameters x) (hα : ∀ i, 1 ≤ α i) (κ : Type u) [Field κ]
    [Algebra κ (O ⧸ Ideal.span {∏ i, x i ^ α i})] (Q : Type*) [CommRing Q]
    [Algebra (MvPolynomial (Fin r) κ ⧸ Ideal.span {prodXPow κ α}) Q]
    (π : Q →+* O ⧸ Ideal.span {∏ i, x i ^ α i}) (hπ : Function.Surjective π)
    (hcomp : ∀ p, π (algebraMap _ Q p) = monomialQuotientAlgHom κ x α p) :
    RingHom.ker π ⊓ spanRange (fun i => algebraMap _ Q
        (Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X (R := κ) i))) ≤
      spanRange (fun i => algebraMap _ Q
        (Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X (R := κ) i))) *
        RingHom.ker π := by
  cases r with
  | zero =>
    rintro f ⟨_, hf⟩
    have h0 : spanRange (fun i : Fin 0 => algebraMap (MvPolynomial (Fin 0) κ ⧸ Ideal.span {prodXPow κ α}) Q
        (Ideal.Quotient.mk (Ideal.span {prodXPow κ α}) (MvPolynomial.X (R := κ) i))) = ⊥ := by
      simp [spanRange]
    rw [h0, SetLike.mem_coe, Ideal.mem_bot] at hf
    rw [hf]
    exact Ideal.zero_mem _
  | succ n =>
    letI := (monomialQuotientAlgHom κ x α).toRingHom.toAlgebra
    letI : Algebra Q (O ⧸ Ideal.span {∏ i, x i ^ α i}) := π.toAlgebra
    haveI : IsScalarTower (MvPolynomial (Fin (n + 1)) κ ⧸ Ideal.span {prodXPow κ α}) Q
        (O ⧸ Ideal.span {∏ i, x i ^ α i}) :=
      IsScalarTower.of_algebraMap_eq fun p => (hcomp p).symm
    exact ker_inf_span_le_span_mul_ker_of_torOneVanishes (Q := Q) (A := O ⧸ Ideal.span {∏ i, x i ^ α i}) _ hπ
      (torOneVanishes_quotient_prod_pow_of_isPartRegularSystemOfParameters x α hx hα κ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient
