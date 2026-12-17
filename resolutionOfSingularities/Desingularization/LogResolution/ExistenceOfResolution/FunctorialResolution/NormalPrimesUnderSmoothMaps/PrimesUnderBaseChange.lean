import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.EtaleAndSmoothLocalizations
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.PrimesUnderBaseChange
section

open TensorProduct

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.exists_primeCompl_mul_eq_includeRight {R S RP : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (P : Ideal R) [P.IsPrime] [CommRing RP] [Algebra R RP] [IsLocalization.AtPrime RP P]
    (p : Ideal RP) (t : (RP ⧸ p) ⊗[R] S) :
    ∃ s : S, ∃ u ∈ P.primeCompl,
      algebraMap R ((RP ⧸ p) ⊗[R] S) u * t = Algebra.TensorProduct.includeRight s := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, 1, P.primeCompl.one_mem, by simp⟩
  | tmul a s =>
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl r'
    refine ⟨algebraMap R S r * s, u, u.2, ?_⟩
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.includeRight_apply]
    have h1 : algebraMap R (RP ⧸ p) u * Ideal.Quotient.mk p (IsLocalization.mk' RP r u) =
        algebraMap R (RP ⧸ p) r := by
      rw [IsScalarTower.algebraMap_apply R RP (RP ⧸ p), IsScalarTower.algebraMap_apply R RP (RP ⧸ p) r,
        Ideal.Quotient.algebraMap_eq, ← map_mul, mul_comm, IsLocalization.mk'_spec]
    rw [h1, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def]
  | add x y hx hy =>
    obtain ⟨s1, u1, hu1, h1⟩ := hx
    obtain ⟨s2, u2, hu2, h2⟩ := hy
    refine ⟨algebraMap R S u2 * s1 + algebraMap R S u1 * s2, u1 * u2,
      P.primeCompl.mul_mem hu1 hu2, ?_⟩
    have e1 : ∀ u : R, algebraMap R ((RP ⧸ p) ⊗[R] S) u =
        Algebra.TensorProduct.includeRight (algebraMap R S u) := fun u =>
      ((Algebra.TensorProduct.includeRight (R := R) (A := RP ⧸ p) (B := S)).commutes u).symm
    simp only [map_add, map_mul, ← e1, ← h1, ← h2]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isPrime_map_localization_of_smooth {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Smooth R S] (Q : Ideal S) [Q.IsPrime] (P : Ideal R) [P.IsPrime]
    (RP SQ : Type*) [CommRing RP] [CommRing SQ] [Algebra R RP] [IsLocalization.AtPrime RP P]
    [Algebra S SQ] [IsLocalization.AtPrime SQ Q] (φ : RP →+* SQ) [IsLocalHom φ]
    (hφ : φ.comp (algebraMap R RP) = (algebraMap S SQ).comp (algebraMap R S))
    (p : Ideal RP) [p.IsPrime] [IsIntegrallyClosed (RP ⧸ p)] : (p.map φ).IsPrime := by
  have := IsLocalization.AtPrime.isLocalRing RP P
  have := IsLocalization.AtPrime.isLocalRing SQ Q
  have hne : p.map φ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal SQ).ne_top ?_
    refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
    have hx' : x ∈ IsLocalRing.maximalIdeal RP :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hx
    exact (IsLocalRing.mem_maximalIdeal _).mpr fun h => hx' (isUnit_of_map_unit φ x h)
  have : Nontrivial (SQ ⧸ p.map φ) := ⟨⟨0, 1, fun h => hne ((Ideal.eq_top_iff_one _).mpr
    (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one]; exact h.symm)))⟩⟩
  have : IsLocalRing (SQ ⧸ p.map φ) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let α : RP ⧸ p →+* SQ ⧸ p.map φ := Ideal.quotientMap (p.map φ) φ Ideal.le_comap_map
  let β : S →+* SQ ⧸ p.map φ := (Ideal.Quotient.mk _).comp (algebraMap S SQ)
  let : Algebra R (SQ ⧸ p.map φ) := (α.comp (algebraMap R (RP ⧸ p))).toAlgebra
  have hαR : ∀ r : R, α (algebraMap R (RP ⧸ p) r) = Ideal.Quotient.mk _ (φ (algebraMap R RP r)) := by
    intro r
    rw [IsScalarTower.algebraMap_apply R RP (RP ⧸ p), Ideal.Quotient.algebraMap_eq]
    rfl
  have hβ : ∀ r : R, β (algebraMap R S r) = algebraMap R (SQ ⧸ p.map φ) r := by
    intro r
    show Ideal.Quotient.mk _ (algebraMap S SQ (algebraMap R S r)) = α (algebraMap R (RP ⧸ p) r)
    rw [hαR, ← RingHom.comp_apply φ, hφ]
    rfl
  let αA : (RP ⧸ p) →ₐ[R] SQ ⧸ p.map φ := { α with commutes' := fun r => rfl }
  let βA : S →ₐ[R] SQ ⧸ p.map φ := { β with commutes' := hβ }
  let ψA : (RP ⧸ p) ⊗[R] S →ₐ[R] SQ ⧸ p.map φ :=
    Algebra.TensorProduct.lift αA βA (fun _ _ => Commute.all _ _)
  let ψ : (RP ⧸ p) ⊗[R] S →+* SQ ⧸ p.map φ := ψA.toRingHom
  have hψR : ∀ s, ψ (Algebra.TensorProduct.includeRight s) = β s := by
    intro s
    simp only [ψ, ψA, Algebra.TensorProduct.includeRight_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
    rfl
  have hψu : ∀ r : R, ψ (algebraMap R _ r) = Ideal.Quotient.mk _ (φ (algebraMap R RP r)) := by
    intro r
    rw [show ψ (algebraMap R _ r) = algebraMap R (SQ ⧸ p.map φ) r from ψA.commutes r]
    exact hαR r
  let QT : Ideal ((RP ⧸ p) ⊗[R] S) := (IsLocalRing.maximalIdeal (SQ ⧸ p.map φ)).comap ψ
  have : QT.IsPrime := Ideal.IsPrime.comap ψ
  let : Algebra ((RP ⧸ p) ⊗[R] S) (SQ ⧸ p.map φ) := ψ.toAlgebra
  have hunit : ∀ t, IsUnit (ψ t) → t ∈ QT.primeCompl := fun t ht hmem =>
    ((IsLocalRing.mem_maximalIdeal _).mp hmem) ht
  have hLoc : IsLocalization.AtPrime (SQ ⧸ p.map φ) QT := by
    rw [IsLocalization.AtPrime, isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ?_⟩
    · by_contra h
      exact y.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
    · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨s, u⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl w
      refine ⟨(Algebra.TensorProduct.includeRight s,
        ⟨Algebra.TensorProduct.includeRight (u : S), hunit _ ?_⟩), ?_⟩
      · rw [hψR]
        show IsUnit (Ideal.Quotient.mk (p.map φ) (algebraMap S SQ u))
        exact (IsLocalization.map_units SQ u).map _
      · show Ideal.Quotient.mk (p.map φ) (IsLocalization.mk' SQ s u) *
          ψ (Algebra.TensorProduct.includeRight (u : S)) = ψ (Algebra.TensorProduct.includeRight s)
        rw [hψR, hψR]
        simp only [β, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    · have h0 : ψ (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hxy
      obtain ⟨c, hc⟩ : ∃ c : QT.primeCompl, (c : (RP ⧸ p) ⊗[R] S) * (x - y) = 0 := by
        obtain ⟨s, u, hu, hsu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.exists_primeCompl_mul_eq_includeRight P p (x - y)
        have hs : algebraMap S SQ s ∈ p.map φ := by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          have : ψ (Algebra.TensorProduct.includeRight s) = 0 := by
            rw [← hsu, map_mul, h0, mul_zero]
          rwa [hψR] at this
        have hpm : p.map φ =
            ((p.comap (algebraMap R RP)).map (algebraMap R S)).map (algebraMap S SQ) := by
          conv_lhs => rw [← IsLocalization.map_under P.primeCompl RP p]
          rw [Ideal.map_map, Ideal.map_map, hφ]
        rw [hpm, IsLocalization.mem_map_algebraMap_iff Q.primeCompl SQ] at hs
        obtain ⟨⟨⟨j, hj⟩, ⟨v, hv⟩⟩, hjv⟩ := hs
        simp only at hjv
        rw [← map_mul, IsLocalization.eq_iff_exists Q.primeCompl SQ] at hjv
        obtain ⟨⟨c, hc⟩, hcj⟩ := hjv
        simp only at hcj
        have hJ : Algebra.TensorProduct.includeRight (R := R) (A := RP ⧸ p) j = 0 := by
          have : (p.comap (algebraMap R RP)).map (algebraMap R S) ≤ RingHom.ker
              (Algebra.TensorProduct.includeRight (R := R) (A := RP ⧸ p) (B := S)).toRingHom := by
            rw [Ideal.map_le_iff_le_comap]
            intro r hr
            rw [Ideal.mem_comap, RingHom.mem_ker]
            show Algebra.TensorProduct.includeRight (algebraMap R S r) = 0
            rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply,
              IsScalarTower.algebraMap_apply R RP (RP ⧸ p), Ideal.Quotient.algebraMap_eq,
              show Ideal.Quotient.mk p (algebraMap R RP r) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hr,
              TensorProduct.zero_tmul]
          exact this hj
        refine ⟨⟨Algebra.TensorProduct.includeRight (c * v) * algebraMap R _ u, hunit _ ?_⟩, ?_⟩
        · rw [map_mul, hψR, hψu]
          refine IsUnit.mul ?_ ?_
          · show IsUnit (Ideal.Quotient.mk (p.map φ) (algebraMap S SQ (c * v)))
            exact (IsLocalization.map_units SQ
              (⟨c * v, Q.primeCompl.mul_mem hc hv⟩ : Q.primeCompl)).map _
          · exact ((IsLocalization.map_units RP (⟨u, hu⟩ : P.primeCompl)).map φ).map _
        · show Algebra.TensorProduct.includeRight (c * v) * algebraMap R _ u * (x - y) = 0
          have e2 : c * v * s = c * j := by rw [mul_assoc, mul_comm v s, hcj]
          rw [mul_assoc, hsu, ← map_mul, e2, map_mul, hJ, mul_zero]
      exact ⟨c, by rw [← sub_eq_zero, ← mul_sub, hc]⟩
  have := hLoc
  have hD := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.isDomain_localization_of_smooth (RP ⧸ p) ((RP ⧸ p) ⊗[R] S) QT (SQ ⧸ p.map φ)
  exact (Ideal.Quotient.isDomain_iff_prime _).mp hD

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalPrimesUnderSmoothMaps.PrimesUnderBaseChange
