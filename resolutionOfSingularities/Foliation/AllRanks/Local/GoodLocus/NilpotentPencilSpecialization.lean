import Mathlib

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing

noncomputable def genericPencil {κ : Type*} [Field κ] {s c : ℕ} (γ : Fin s → Fin c → Fin c → κ) :
    Matrix (Fin c) (Fin c) (MvPolynomial (Fin s) κ) :=
  ∑ j, Matrix.of fun i l => MvPolynomial.X j * MvPolynomial.C (γ j i l)

theorem aeval_genericPencil_pow_apply {κ T : Type*} [Field κ] [CommRing T] [Algebra κ T] {s c : ℕ} (γ : Fin s → Fin c → Fin c → κ)
    (z : Fin s → T) (n : ℕ) (i l : Fin c) :
    MvPolynomial.aeval z ((genericPencil γ ^ n) i l) = ((∑ j, z j • Matrix.of fun i l => algebraMap κ T (γ j i l)) ^ n) i l := by
  have key : (MvPolynomial.aeval z : MvPolynomial (Fin s) κ →ₐ[κ] T).toRingHom.mapMatrix (genericPencil γ) =
      ∑ j, z j • Matrix.of fun i l => algebraMap κ T (γ j i l) := by
    ext i l
    simp [genericPencil, Matrix.sum_apply]
  rw [← key, ← map_pow]
  rfl

theorem exists_isNilpotent_pencil_of_extensionField {κ F Ω : Type*} [Field κ] [Field F] [Field Ω] [IsAlgClosed Ω] [Algebra κ F] [Algebra κ Ω]
    {s c : ℕ} (γ : Fin s → Fin c → Fin c → κ) (y : Fin s → F) (k0 : Fin s) (hy : y k0 = 1)
    (hN : IsNilpotent (∑ j, y j • Matrix.of fun i l => algebraMap κ F (γ j i l))) :
    ∃ x : Fin s → Ω, x k0 = 1 ∧ IsNilpotent (∑ j, x j • Matrix.of fun i l => algebraMap κ Ω (γ j i l)) := by
  classical
  obtain ⟨n, hn⟩ := hN
  let S : Set (MvPolynomial (Fin s) κ) :=
    Set.range (fun p : Fin c × Fin c => (genericPencil γ ^ n) p.1 p.2) ∪ {MvPolynomial.X k0 - 1}
  have hz : (MvPolynomial.zeroLocus Ω (Ideal.span S)).Nonempty := by
    by_contra h0
    rw [Set.not_nonempty_iff_eq_empty] at h0
    have h1 : (Ideal.span S).radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := Ω), h0]
      ext p
      simp [MvPolynomial.mem_vanishingIdeal_iff]
    have h3 : Ideal.span S ≤ RingHom.ker (MvPolynomial.aeval y : MvPolynomial (Fin s) κ →ₐ[κ] F) := by
      rw [Ideal.span_le]
      rintro p (⟨⟨i, l⟩, rfl⟩ | hp)
      · show MvPolynomial.aeval y ((genericPencil γ ^ n) i l) = 0
        rw [aeval_genericPencil_pow_apply γ y n i l, hn]
        rfl
      · rw [Set.mem_singleton_iff] at hp
        subst hp
        show MvPolynomial.aeval y (MvPolynomial.X k0 - 1) = 0
        simp [hy]
    have h4 := h3 ((Ideal.radical_eq_top.1 h1).symm ▸ Submodule.mem_top : (1 : MvPolynomial (Fin s) κ) ∈ Ideal.span S)
    rw [RingHom.mem_ker, map_one] at h4
    exact one_ne_zero h4
  obtain ⟨x, hx⟩ := hz
  refine ⟨x, ?_, n, ?_⟩
  · have := hx (MvPolynomial.X k0 - 1) (Ideal.subset_span (Or.inr rfl))
    simpa [sub_eq_zero] using this
  · ext i l
    rw [← aeval_genericPencil_pow_apply γ x n i l]
    exact hx _ (Ideal.subset_span (Or.inl ⟨(i, l), rfl⟩))

theorem exists_isNilpotent_pencil_of_specialization {A L Ω : Type*} [CommRing A] [Field L] [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* L) (hφ : Function.Injective φ) (ψ : A →+* Ω) {s c : ℕ} (Γ : Fin s → Fin c → Fin c → A)
    (ξ : Fin s → L) (hξ : ξ ≠ 0) (hN : IsNilpotent (∑ j, ξ j • Matrix.of fun i l => φ (Γ j i l))) :
    ∃ ξ' : Fin s → Ω, ξ' ≠ 0 ∧ IsNilpotent (∑ j, ξ' j • Matrix.of fun i l => ψ (Γ j i l)) := by
  classical
  haveI : IsDomain A := hφ.isDomain φ
  haveI hQ : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  let R := Localization.AtPrime (RingHom.ker ψ)
  have hu : ∀ b : (RingHom.ker ψ).primeCompl, IsUnit (φ b) := fun b => by
    refine isUnit_iff_ne_zero.2 fun h => b.2 ?_
    have : (b : A) = 0 := hφ (h.trans φ.map_zero.symm)
    rw [this]
    exact (RingHom.ker ψ).zero_mem
  have hu' : ∀ b : (RingHom.ker ψ).primeCompl, IsUnit (ψ b) := fun b =>
    isUnit_iff_ne_zero.2 fun h => b.2 (RingHom.mem_ker.2 h)
  let f : R →+* L := IsLocalization.lift hu
  let g : R →+* Ω := IsLocalization.lift hu'
  have hf : ∀ a : A, f (algebraMap A R a) = φ a := fun a => IsLocalization.lift_eq hu a
  have hg : ∀ a : A, g (algebraMap A R a) = ψ a := fun a => IsLocalization.lift_eq hu' a
  haveI : IsLocalHom g := by
    refine ⟨fun r hr => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker ψ).primeCompl r
    rw [IsLocalization.AtPrime.isUnit_mk'_iff]
    intro ha
    rw [IsLocalization.lift_mk'] at hr
    have h0 : ψ a = 0 := RingHom.mem_ker.1 ha
    rw [h0, zero_mul] at hr
    exact not_isUnit_zero hr
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  haveI : IsLocalRing V.toSubring := inferInstanceAs (IsLocalRing V)

  have hs : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hξ (funext fun j => (h.false j).elim)
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ (fun j => V.valuation (ξ j)) hs
  have hk0ne : ξ k0 ≠ 0 := by
    intro h0
    apply hξ
    funext j
    have := hk0 j (Finset.mem_univ j)
    rw [h0, map_zero] at this
    simpa using this
  have hη : ∀ j, ξ j / ξ k0 ∈ V := fun j => by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hk0 j (Finset.mem_univ j)) zero_le
  let fV : R →+* V.toSubring := f.codRestrict V.toSubring hV
  let ηV : Fin s → V.toSubring := fun j => ⟨ξ j / ξ k0, hη j⟩
  let ΓV : Fin s → Fin c → Fin c → V.toSubring := fun j i l => fV (algebraMap A R (Γ j i l))
  let NV : Matrix (Fin c) (Fin c) V.toSubring := ∑ j, ηV j • Matrix.of (ΓV j)
  obtain ⟨n, hn⟩ := hN
  have hNV : NV ^ n = 0 := by
    have e : (V.toSubring.subtype).mapMatrix NV = (ξ k0)⁻¹ • ∑ j, ξ j • Matrix.of fun i l => φ (Γ j i l) := by
      ext i l
      simp [NV, ηV, ΓV, fV, Matrix.sum_apply, hf, Finset.mul_sum, div_eq_mul_inv]
      exact Finset.sum_congr rfl fun j _ => by ring
    have e2 : (V.toSubring.subtype).mapMatrix (NV ^ n) = 0 := by
      rw [map_pow, e, smul_pow, hn, smul_zero]
    ext i l
    simpa using congrArg (fun M => M i l) e2

  let _ : Algebra (ResidueField R) (ResidueField V.toSubring) := (ResidueField.map fV).toAlgebra
  let _ : Algebra (ResidueField R) Ω := (ResidueField.lift g).toAlgebra
  let γ : Fin s → Fin c → Fin c → ResidueField R := fun j i l => residue R (algebraMap A R (Γ j i l))
  have hk : ηV k0 = 1 := Subtype.ext (div_self hk0ne)
  obtain ⟨x, hx1, hxN⟩ := exists_isNilpotent_pencil_of_extensionField (F := ResidueField V.toSubring) (Ω := Ω) γ
    (fun j => residue V.toSubring (ηV j)) k0 (by simp [hk]) ⟨n, by
      have e : (∑ j, residue V.toSubring (ηV j) • Matrix.of fun i l =>
          algebraMap (ResidueField R) (ResidueField V.toSubring) (γ j i l)) =
          (residue V.toSubring).mapMatrix NV := by
        ext i l
        simp [NV, γ, ΓV, Matrix.sum_apply, RingHom.algebraMap_toAlgebra, ResidueField.map_residue]
      rw [e, ← map_pow, hNV, map_zero]⟩
  refine ⟨x, fun h => by simpa [h] using hx1, ?_⟩
  have e : (∑ j, x j • Matrix.of fun i l => algebraMap (ResidueField R) Ω (γ j i l)) =
      ∑ j, x j • Matrix.of fun i l => ψ (Γ j i l) := by
    ext i l
    simp [γ, Matrix.sum_apply, RingHom.algebraMap_toAlgebra, ResidueField.lift_residue_apply, hg]
  rwa [e] at hxN

example : ∃ ξ' : Fin 1 → ℂ, ξ' ≠ 0 ∧ IsNilpotent (∑ j, ξ' j • Matrix.of fun i l =>
    (RingHom.id ℂ) ((fun (_ : Fin 1) (i l : Fin 2) => if i = 0 ∧ l = 1 then (1 : ℂ) else 0) j i l)) := by
  refine exists_isNilpotent_pencil_of_specialization (RingHom.id ℂ) Function.injective_id (RingHom.id ℂ) _ (fun _ => 1) (fun h => by
    simpa using congrFun h 0) ⟨2, ?_⟩
  ext i l
  fin_cases i <;> fin_cases l <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

end Foliation.AllRanks.Local.GoodLocus
