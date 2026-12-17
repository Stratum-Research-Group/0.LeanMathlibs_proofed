import Mathlib
open scoped TensorProduct
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes

section
variable {D B : Type*} [CommRing D] [IsDomain D] [CommRing B] [Algebra D B]

theorem exists_smul_eq_algebraMap_of_isIntegral [Algebra.Smooth D B] (q : Ideal B) [q.IsPrime]
    (hN : ∀ x : FractionRing D, IsIntegral D x → ∃ s : D, algebraMap D B s ∉ q ∧ ∃ d : D,
      algebraMap D (FractionRing D) s * x = algebraMap D (FractionRing D) d)
    (w : B ⊗[D] FractionRing D) (hw : IsIntegral B w) :
    ∃ s : D, algebraMap D B s ∉ q ∧ ∃ b : B, algebraMap D _ s * w = algebraMap B _ b := by
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := D) (S := B)
    (B := FractionRing D)).2 ⟨w, hw⟩
  have key : ∀ z : B ⊗[D] integralClosure D (FractionRing D), ∃ s : D, algebraMap D B s ∉ q ∧ ∃ b : B,
      algebraMap D _ s * ((TensorProduct.toIntegralClosure D B (FractionRing D) z :
        integralClosure B (B ⊗[D] FractionRing D)) : B ⊗[D] FractionRing D) = algebraMap B _ b := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨1, by rw [map_one]; exact (Ideal.ne_top_iff_one q).1 (Ideal.IsPrime.ne_top ‹_›), 0, by simp⟩
    | tmul b c =>
      obtain ⟨s, hs, d, hd⟩ := hN c c.2
      refine ⟨s, hs, algebraMap D B d * b, ?_⟩
      simp only [TensorProduct.toIntegralClosure, AlgHom.coe_codRestrict, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq, Subalgebra.coe_val, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [Algebra.algebraMap_eq_smul_one (A := B) s, Algebra.algebraMap_eq_smul_one (A := B) d,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
        TensorProduct.smul_tmul, TensorProduct.smul_tmul, Algebra.smul_def, hd, Algebra.smul_def, mul_one]
    | add x y hx hy =>
      obtain ⟨s₁, hs₁, b₁, h₁⟩ := hx
      obtain ⟨s₂, hs₂, b₂, h₂⟩ := hy
      refine ⟨s₁ * s₂, fun h => ?_, algebraMap D B s₂ * b₁ + algebraMap D B s₁ * b₂, ?_⟩
      · rw [map_mul] at h
        exact (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs₁ hs₂
      · rw [map_add, Subalgebra.coe_add, mul_add, map_mul, map_add, map_mul, map_mul,
          ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, ← h₁, ← h₂]
        ring
  obtain ⟨s, hs, b, hb⟩ := key z
  exact ⟨s, hs, b, by rw [← hb, hz]⟩
end

section
variable {D B : Type*} [CommRing D] [IsDomain D] [CommRing B] [Algebra D B]

theorem exists_isPrime_tensor_comap_eq (a : Ideal B) [a.IsPrime] (ha : a.comap (algebraMap D B) = ⊥) :
    ∃ P : Ideal (FractionRing D ⊗[D] B), P.IsPrime ∧
      P.comap (Algebra.TensorProduct.includeRight : B →ₐ[D] FractionRing D ⊗[D] B).toRingHom = a := by
  let F := FractionRing (B ⧸ a)
  have hinj : Function.Injective (algebraMap D F) := by
    rw [IsScalarTower.algebraMap_eq D (B ⧸ a) F]
    refine (IsFractionRing.injective (B ⧸ a) F).comp ?_
    show Function.Injective ((Ideal.Quotient.mk a).comp (algebraMap D B))
    refine (injective_iff_map_eq_zero ((Ideal.Quotient.mk a).comp (algebraMap D B))).2 ?_
    intro x hx
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hx
    have : x ∈ a.comap (algebraMap D B) := hx
    rw [ha] at this; exact this
  let φ : FractionRing D →ₐ[D] F := IsFractionRing.liftAlgHom (g := Algebra.ofId D F) hinj
  let g : B →ₐ[D] F := (IsScalarTower.toAlgHom D (B ⧸ a) F).comp (Ideal.Quotient.mkₐ D a)
  let χ := Algebra.TensorProduct.lift φ g (fun _ _ => Commute.all _ _)
  refine ⟨RingHom.ker χ.toRingHom, RingHom.ker_isPrime _, ?_⟩
  ext x
  simp only [Ideal.mem_comap, RingHom.mem_ker]
  show χ (1 ⊗ₜ x) = 0 ↔ x ∈ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  show algebraMap (B ⧸ a) F (Ideal.Quotient.mk a x) = 0 ↔ x ∈ a
  rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

theorem eq_of_le_of_comap_eq_bot [Algebra.Etale D B] (q a b : Ideal B) [q.IsPrime] [a.IsPrime] [b.IsPrime]
    (haq : a ≤ q) (hbq : b ≤ q) (ha : a.comap (algebraMap D B) = ⊥) (hb : b.comap (algebraMap D B) = ⊥)
    (hN : ∀ x : FractionRing D, IsIntegral D x → ∃ s : D, algebraMap D B s ∉ q ∧ ∃ d : D,
      algebraMap D (FractionRing D) s * x = algebraMap D (FractionRing D) d) : a = b := by
  classical
  by_contra hab
  let iR : B →ₐ[D] FractionRing D ⊗[D] B := Algebra.TensorProduct.includeRight
  obtain ⟨Pa, hPa, hPa'⟩ := exists_isPrime_tensor_comap_eq (D := D) a ha
  obtain ⟨Pb, hPb, hPb'⟩ := exists_isPrime_tensor_comap_eq (D := D) b hb
  have : Algebra.Etale (FractionRing D) (FractionRing D ⊗[D] B) := inferInstance
  have : Module.Finite (FractionRing D) (FractionRing D ⊗[D] B) :=
    Algebra.FormallyUnramified.finite_of_free (FractionRing D) (FractionRing D ⊗[D] B)
  have : IsArtinianRing (FractionRing D ⊗[D] B) := isArtinian_of_tower (FractionRing D) inferInstance
  have hmaxa : Pa.IsMaximal := IsArtinianRing.isMaximal_of_isPrime Pa
  have hne : ¬ Pa ≤ Pb := by
    intro h
    have hbmax : Pb.IsMaximal := IsArtinianRing.isMaximal_of_isPrime Pb
    have := hmaxa.eq_of_le hbmax.ne_top h
    apply hab; rw [← hPa', ← hPb', this]
  obtain ⟨t, htA, htB⟩ := Set.not_subset.1 hne
  obtain ⟨n, y, hy⟩ := IsArtinian.exists_pow_succ_smul_dvd t (1 : FractionRing D ⊗[D] B)
  have hy1 : t ^ (n + 1) * y = t ^ n := by simpa [smul_eq_mul] using hy
  have hy' : t ^ (n + 1) = t ^ (n + 1 + 1) * y := by linear_combination (-t) * hy1
  have hpow : ∀ j : ℕ, t ^ (n + 1) = t ^ (n + 1 + j) * y ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih => linear_combination ih + (t ^ j * y ^ j) * hy'
  set m := n + 1 with hm
  set ε := t ^ m * y ^ m with hεdef
  have hεε : ε * ε = ε := by linear_combination (-(y ^ m)) * hpow m
  have hεA : ε ∈ Pa := Pa.mul_mem_right _ (Ideal.pow_mem_of_mem Pa htA m (Nat.succ_pos n))
  have htm : t ^ m ∉ Pb := fun h => htB (hPb.mem_of_pow_mem m h)
  have hεB : 1 - ε ∈ Pb := by
    have h0 : ε * (1 - ε) ∈ Pb := by rw [mul_sub, mul_one, hεε, sub_self]; exact Pb.zero_mem
    refine (hPb.mem_or_mem h0).resolve_left fun h => htm ?_
    have : ε * t ^ m = t ^ m := by linear_combination (-1 : FractionRing D ⊗[D] B) * hpow m
    rw [← this]; exact Pb.mul_mem_right _ h
  let e := Algebra.TensorProduct.comm D (FractionRing D) B
  have : Nontrivial B := ⟨⟨0, 1, fun h => (‹q.IsPrime›).ne_top ((Ideal.eq_top_iff_one q).2 (h ▸ q.zero_mem))⟩⟩
  have hint : IsIntegral B (e ε) := by
    have he : e ε * e ε = e ε := by rw [← map_mul, hεε]
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X]; norm_num), ?_⟩
    simp [Polynomial.eval₂_sub, pow_two, he]
  obtain ⟨s, hs, b0, h0⟩ := exists_smul_eq_algebraMap_of_isIntegral q hN (e ε) hint
  have hsε : algebraMap D _ s * ε = iR b0 := by
    have := congrArg e.symm h0
    rw [map_mul, AlgEquiv.commutes, AlgEquiv.symm_apply_apply] at this
    rw [this]
    simp [e, iR, Algebra.TensorProduct.algebraMap_apply]
  have hb0 : b0 ∈ a := by
    rw [← hPa']
    show iR b0 ∈ Pa
    rw [← hsε]; exact Pa.mul_mem_left _ hεA
  have hb1 : algebraMap D B s - b0 ∈ b := by
    rw [← hPb']
    show iR (algebraMap D B s - b0) ∈ Pb
    rw [map_sub, AlgHom.commutes, ← hsε, ← mul_one (algebraMap D (FractionRing D ⊗[D] B) s), mul_assoc,
      one_mul, ← mul_sub]
    exact Pb.mul_mem_left _ hεB
  apply hs
  have := q.add_mem (hbq hb1) (haq hb0)
  rwa [sub_add_cancel] at this
end
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.FacePrimes
