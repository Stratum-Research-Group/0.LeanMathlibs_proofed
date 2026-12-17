import Desingularization.LogResolution.AdditivePolynomials.UnitriangularStabilizer
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
open Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames

variable {κ : Type u} [Field κ] {M : ℕ}

theorem not_isWound_boundedDegreeRelations (hR : TriangularSubstActsOnEchelonBasis.{u}) (I : Ideal (MvPolynomial (Fin M) κ)) (J : Set (MvPolynomial (Fin M) κ))
    (hJ : Ideal.span J = I) (hW : ¬ IsWound J)
    (hlin : ∀ c : Fin M → κ, ∑ l, C (c l) * X l ∈ I → c = 0)
    (F : WeightEchelonBasis I ⊤) (hN : 1 ≤ F.N) : ¬ IsWound F.boundedDegreeRelations := by
  classical
  intro hStableNonzero
  simp only [IsWound, not_forall] at hW
  obtain ⟨γ, hγ, hγ0, hγ1⟩ := hW
  set φ : κ →+* Polynomial (SeparableClosure κ) := Polynomial.C.comp (algebraMap κ (SeparableClosure κ))
    with hφ
  obtain ⟨l, hl⟩ := hR κ M I ⊤ F (fun _ _ => Algebra.mem_top)
  have hI := linearSubst_map_mem_map_of_memUnitriangularStabilizer φ hJ hγ
  have hSepClosureCase := hl (Polynomial (SeparableClosure κ)) φ φ γ (fun a l h => hγ.1.2 a l h) hI
    (fun i => mem_span_map_top φ _)
  dsimp only at hSepClosureCase
  obtain ⟨hTri, hdiag, hcong, hstab⟩ := hSepClosureCase
  have hmid : (map (RingHom.id κ) : MvPolynomial (Fin M) κ →+* _) = RingHom.id _ :=
    RingHom.ext MvPolynomial.map_id
  have h1 := hl κ (RingHom.id κ) (RingHom.id κ) 1 (fun a l h => Matrix.one_apply_ne (ne_of_lt h))
    (by intro G hG; rw [hmid, Ideal.map_id, RingHom.id_apply, linearSubst_one]; exact hG)
    (fun i => mem_span_map_top _ _)
  dsimp only at h1
  have hpid : ∀ i i', coeffPairing (RingHom.id κ) (l i') (F.y i) = if i = i' then 1 else 0 := by
    intro i
    have hc := h1.2.2.1 i
    simp only [hmid, Ideal.map_id, RingHom.id_apply, linearSubst_one, Matrix.of_apply] at hc
    set q : Fin F.m → κ := fun i' => (if i = i' then 1 else 0) - coeffPairing (RingHom.id κ) (l i') (F.y i) with hq
    have e : ∑ i', C (q i') * F.y i' = F.y i - ∑ i', C (coeffPairing (RingHom.id κ) (l i') (F.y i)) * F.y i' := by
      simp only [hq, map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      simp [apply_ite C]
    rw [← e] at hc
    have h0 := eq_zero_of_sum_C_mul_basis_mem F q hc
    intro i'
    have := congrFun h0 i'
    simp only [hq, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  set Θ : Matrix (Fin F.m) (Fin F.m) (Polynomial (SeparableClosure κ)) :=
    Matrix.of fun i i' => coeffPairing φ (l i') (linearSubst γ (map φ (F.y i))) with hΘ
  have hγc : γ.map (Polynomial.constantCoeff) = 1 := by
    rw [← hγ0]; ext a b; simp [Polynomial.constantCoeff_apply]
  have hcφ : Polynomial.constantCoeff.comp φ = algebraMap κ (SeparableClosure κ) := by
    ext c; simp [hφ]
  have hΘ0 : Θ.map (fun f => f.coeff 0) = 1 := by
    ext i i'
    simp only [Matrix.map_apply, hΘ, Matrix.of_apply]
    rw [← Polynomial.constantCoeff_apply, map_coeffPairing, hcφ, map_linearSubst, hγc, linearSubst_one, map_map, hcφ]
    have := map_coeffPairing (RingHom.id κ) (algebraMap κ (SeparableClosure κ)) (l i') (F.y i)
    rw [RingHom.comp_id] at this
    rw [← this, hpid, Matrix.one_apply]
    split_ifs <;> simp
  have hΘstab : MemUnitriangularStabilizer φ F.boundedDegreeRelations Θ := by
    refine ⟨⟨fun i => ?_, hTri⟩, hstab⟩
    rw [hdiag i]
    exact Finset.prod_eq_one fun a _ => by rw [hγ.1.1 a, one_pow]
  have hΘ1 := hStableNonzero Θ hΘstab hΘ0
  set 𝔞 := I.map (map φ) with h𝔞
  let π := Ideal.Quotient.mk 𝔞
  let Ψ : MvPolynomial (Fin M) κ →+* _ := π.comp ((linearSubst γ).toRingHom.comp (map φ))
  let Ψ' : MvPolynomial (Fin M) κ →+* _ := π.comp (map φ)
  have hy : ∀ i, Ψ (F.y i) = Ψ' (F.y i) := by
    intro i
    have hc := hcong i
    have e : ∑ i', C (Θ i i') * map φ (F.y i') = map φ (F.y i) := by
      rw [hΘ1]; simp [Matrix.one_apply]
    rw [hΘ] at e
    rw [e] at hc
    exact Ideal.Quotient.eq.2 hc
  have hZ : ∀ Z ∈ I, Ψ Z = Ψ' Z := by
    intro Z hZ
    change π (linearSubst γ (map φ Z)) = π (map φ Z)
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (hI Z hZ),
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hZ)]
  have hC : ∀ c, Ψ (C c) = Ψ' (C c) := by
    intro c
    change π (linearSubst γ (map φ (C c))) = π (map φ (C c))
    rw [map_C, linearSubst_C]
  have hX : ∀ a, Ψ (X a) = Ψ' (X a) := by
    intro a
    have hw : WeightLt F.N (monomialWeight F.N (Finsupp.single a 1) + 1) (X a : MvPolynomial (Fin M) κ) := by
      refine ⟨by rw [totalDegree_X]; exact hN, fun α hα => ?_⟩
      rw [support_X, Finset.mem_singleton] at hα
      rw [hα]; exact Nat.lt_succ_self _
    obtain ⟨c, -, hc⟩ := F.span (X a) Algebra.mem_top _ hw
    have e : (X a : MvPolynomial (Fin M) κ) = (X a - ∑ i, C (c i) * F.y i) + ∑ i, C (c i) * F.y i := by ring
    rw [e, map_add, map_add, hZ _ hc, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, hC, hy]
  apply hγ1
  letI : Module κ (Polynomial (SeparableClosure κ)) := inferInstance
  have hs : ∀ (c : κ) (r : Polynomial (SeparableClosure κ)), c • r = φ c * r := by
    intro c r; rw [Algebra.smul_def, Polynomial.algebraMap_apply]; rfl
  let B := Module.Basis.ofVectorSpace κ (Polynomial (SeparableClosure κ))
  refine Matrix.ext fun a l' => ?_
  have e2 : ∑ l, C ((1 : Matrix (Fin M) (Fin M) (Polynomial (SeparableClosure κ))) a l) *
      (X l : MvPolynomial (Fin M) (Polynomial (SeparableClosure κ))) = X a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb; rw [Matrix.one_apply_ne hb.symm, map_zero, zero_mul]
    · simp
  have hmem : ∑ l, C (γ a l - (1 : Matrix (Fin M) (Fin M) _) a l) * map φ (X l) ∈ 𝔞 := by
    have := Ideal.Quotient.eq.1 (hX a)
    change linearSubst γ (map φ (X a)) - map φ (X a) ∈ 𝔞 at this
    convert this using 1
    rw [map_X, linearSubst, aeval_X]
    simp only [map_X, (MvPolynomial.C : Polynomial (SeparableClosure κ) →+* MvPolynomial (Fin M) _).map_sub,
      sub_mul, Finset.sum_sub_distrib, e2]
  have hb : ∀ b, (fun l => B.repr (γ a l - (1 : Matrix (Fin M) (Fin M) _) a l) b) = 0 := by
    intro b
    apply hlin
    have := DiagonalLeadingTerm.basisComponent_mem_of_mem_map φ hs B b I hmem
    rw [map_sum] at this
    simp only [DiagonalLeadingTerm.basisComponent_C_mul_map φ hs, smul_eq_C_mul] at this
    exact this
  have : B.repr (γ a l' - (1 : Matrix (Fin M) (Fin M) _) a l') = 0 := by
    ext b; exact congrFun (hb b) l'
  rw [LinearEquiv.map_eq_zero_iff, sub_eq_zero] at this
  exact this

end Desingularization.LogResolution.AnalyticFrames.ReducedInvariants
