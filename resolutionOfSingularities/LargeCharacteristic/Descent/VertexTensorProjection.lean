import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.GenericRank
import LargeCharacteristic.LocalInvariant.RingEquivTransport
import LargeCharacteristic.CentreIdealFacts

noncomputable section

namespace LargeCharacteristic

open IsLocalRing
open scoped TensorProduct

private theorem completedTensor_mem_maximalIdeal {τ κ D : Type*} [Fintype τ] [Field κ] [CommRing D]
    [IsLocalRing D] (θ : MvPowerSeries τ κ →+* D)
    (hX : ∀ s, θ (MvPowerSeries.X s) ∈ maximalIdeal D) {h : MvPowerSeries τ κ}
    (hh : MvPowerSeries.constantCoeff h = 0) : θ h ∈ maximalIdeal D := by
  classical
  have hU : ∀ b c : τ →₀ ℕ, b ∈ {b : τ →₀ ℕ | b ≠ 0} → b ≤ c → c ∈ {b : τ →₀ ℕ | b ≠ 0} := by
    intro b c hb hbc hc
    rw [hc] at hbc
    exact hb (nonpos_iff_eq_zero.1 hbc)
  have h1 : h ∈ Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ)) ''
      {b : τ →₀ ℕ | b ≠ 0}) := by
    refine (centreIdeal_mem_span_monomial_iff hU h).2 fun b hb hb0 => ?_
    rw [hb0, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hh] at hb
    exact hb rfl
  have h2 : Ideal.span ((fun b => (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ)) ''
      {b : τ →₀ ℕ | b ≠ 0}) ≤ (maximalIdeal D).comap θ := by
    rw [Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hb (Finsupp.ext hcon)
    have hle : Finsupp.single s 1 ≤ b := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hs)
    have hmul : (MvPowerSeries.monomial b (1 : κ) : MvPowerSeries τ κ) =
        MvPowerSeries.X s * MvPowerSeries.monomial (b - Finsupp.single s 1) 1 := by
      rw [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le hle]
    rw [SetLike.mem_coe, Ideal.mem_comap]
    show θ (MvPowerSeries.monomial b (1 : κ)) ∈ _
    rw [hmul, map_mul]
    exact Ideal.mul_mem_right _ _ (hX s)
  exact h2 h1

theorem projection_of_completedTensor {R E D : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [CommRing E] [Algebra R E] [Module.Finite R E]
    (hRE : Function.Injective (algebraMap R E)) (I : Ideal R) (hI : I ≠ ⊤)
    {τ : Type*} [Fintype τ] {κ : Type*} [Field κ]
    (χ : AdicCompletion I R ≃+* MvPowerSeries τ κ) [CommRing D] [IsLocalRing D]
    (Ψ : TensorProduct R (AdicCompletion I R) E ≃+* D)
    {ι : Type*} [Fintype ι] (x : ι → E) (hx : Algebra.adjoin R (Set.range x) = ⊤)
    (hX : ∀ s, Ψ (χ.symm (MvPowerSeries.X s) ⊗ₜ 1) ∈ maximalIdeal D)
    (hxm : ∀ i, Ψ (1 ⊗ₜ x i) ∈ maximalIdeal D) :
    ∃ (j : κ ≃+* ResidueField D) (φ : MvPowerSeries τ (ResidueField D) →+* D),
      (∀ a, φ (MvPowerSeries.map j.toRingHom a) = Ψ (χ.symm a ⊗ₜ 1)) ∧
      IsProjection D φ ∧
      Function.Surjective (MvPolynomial.eval₂Hom φ fun i => Ψ (1 ⊗ₜ x i)) ∧
      projectionRank D φ = genericRank R E ∧
      ∀ Λ : FractionRing R →+* FractionRing (MvPowerSeries τ (ResidueField D)),
        (∀ r : R, Λ (algebraMap R (FractionRing R) r) =
          algebraMap (MvPowerSeries τ (ResidueField D)) (FractionRing (MvPowerSeries τ (ResidueField D)))
            (MvPowerSeries.map j.toRingHom (χ (algebraMap R (AdicCompletion I R) r)))) →
        ∀ i, projectionCharpoly D φ (Ψ (1 ⊗ₜ x i)) = (genericCharpoly R E (x i)).map Λ := by
  classical
  have : IsDomain (MvPowerSeries τ κ) := NoZeroDivisors.to_isDomain _
  have : IsDomain (AdicCompletion I R) := Function.Injective.isDomain χ.toRingHom χ.injective

  have hRh : Function.Injective (algebraMap R (AdicCompletion I R)) := by
    have : IsHausdorff I R := IsHausdorff.of_isDomain I hI
    intro a b hab
    apply AdicCompletion.of_injective I R
    simpa [AdicCompletion.algebraMap_apply] using hab

  have hincl : Function.Injective (algebraMap (AdicCompletion I R) (AdicCompletion I R ⊗[R] E)) := by
    have hflat := Module.Flat.lTensor_preserves_injective_linearMap (M := AdicCompletion I R)
      (Algebra.linearMap R E) hRE
    intro a b hab
    apply (TensorProduct.rid R (AdicCompletion I R)).symm.injective
    apply hflat
    simpa [Algebra.TensorProduct.algebraMap_apply] using hab

  let θ : MvPowerSeries τ κ →+* D :=
    (Ψ.toRingHom.comp (algebraMap (AdicCompletion I R) (AdicCompletion I R ⊗[R] E))).comp
      χ.symm.toRingHom
  have hθ : ∀ a, θ a = Ψ (χ.symm a ⊗ₜ 1) := fun a => by
    simp [θ, Algebra.TensorProduct.algebraMap_apply]
  have hθinj : Function.Injective θ := Ψ.injective.comp (hincl.comp χ.symm.injective)
  have hM : ∀ h, MvPowerSeries.constantCoeff h = 0 → θ h ∈ maximalIdeal D :=
    fun h hh => completedTensor_mem_maximalIdeal θ (fun s => by rw [hθ]; exact hX s) hh
  have hθC : ∀ h, θ h - θ (MvPowerSeries.C (MvPowerSeries.constantCoeff h)) ∈ maximalIdeal D :=
    fun h => by
      rw [← map_sub]
      apply hM
      simp

  have hE : ∀ e : E, ∃ c : κ, Ψ (1 ⊗ₜ e) - θ (MvPowerSeries.C c) ∈ maximalIdeal D := by
    intro e
    have hmem : e ∈ Algebra.adjoin R (Set.range x) := hx ▸ Algebra.mem_top
    induction hmem using Algebra.adjoin_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      exact ⟨0, by simpa using hxm i⟩
    | algebraMap r =>
      refine ⟨MvPowerSeries.constantCoeff (χ (algebraMap R (AdicCompletion I R) r)), ?_⟩
      have h1 : (1 : AdicCompletion I R) ⊗ₜ[R] algebraMap R E r =
          algebraMap R (AdicCompletion I R) r ⊗ₜ 1 := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.algebraMap_eq_smul_one r]
      rw [h1, show Ψ (algebraMap R (AdicCompletion I R) r ⊗ₜ 1) =
        θ (χ (algebraMap R (AdicCompletion I R) r)) by rw [hθ, RingEquiv.symm_apply_apply]]
      exact hθC _
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      refine ⟨c + c', ?_⟩
      have : Ψ (1 ⊗ₜ (a + b)) - θ (MvPowerSeries.C (c + c')) =
          (Ψ (1 ⊗ₜ a) - θ (MvPowerSeries.C c)) + (Ψ (1 ⊗ₜ b) - θ (MvPowerSeries.C c')) := by
        rw [TensorProduct.tmul_add, map_add, map_add, map_add]
        ring
      rw [this]
      exact Ideal.add_mem _ hc hc'
    | mul a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨c', hc'⟩ := hb
      refine ⟨c * c', ?_⟩
      have : Ψ (1 ⊗ₜ (a * b)) - θ (MvPowerSeries.C (c * c')) =
          (Ψ (1 ⊗ₜ a) - θ (MvPowerSeries.C c)) * Ψ (1 ⊗ₜ b) +
            θ (MvPowerSeries.C c) * (Ψ (1 ⊗ₜ b) - θ (MvPowerSeries.C c')) := by
        have h2 : (1 : AdicCompletion I R) ⊗ₜ[R] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h2, map_mul, map_mul, map_mul]
        ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hc) (Ideal.mul_mem_left _ _ hc')
  have happrox : ∀ d : D, ∃ c : κ, d - θ (MvPowerSeries.C c) ∈ maximalIdeal D := by
    intro d
    obtain ⟨s, rfl⟩ := Ψ.surjective d
    induction s using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a e =>
      obtain ⟨c, hc⟩ := hE e
      refine ⟨MvPowerSeries.constantCoeff (χ a) * c, ?_⟩
      have h1 : a ⊗ₜ[R] e = (a ⊗ₜ 1) * (1 ⊗ₜ e) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      have h2 : Ψ (a ⊗ₜ 1) = θ (χ a) := by rw [hθ, RingEquiv.symm_apply_apply]
      have : Ψ (a ⊗ₜ e) - θ (MvPowerSeries.C (MvPowerSeries.constantCoeff (χ a) * c)) =
          (θ (χ a) - θ (MvPowerSeries.C (MvPowerSeries.constantCoeff (χ a)))) * Ψ (1 ⊗ₜ e) +
            θ (MvPowerSeries.C (MvPowerSeries.constantCoeff (χ a))) *
              (Ψ (1 ⊗ₜ e) - θ (MvPowerSeries.C c)) := by
        rw [h1, map_mul, h2, map_mul, map_mul]
        ring
      rw [this]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hθC _)) (Ideal.mul_mem_left _ _ hc)
    | add s t hs ht =>
      obtain ⟨c, hc⟩ := hs
      obtain ⟨c', hc'⟩ := ht
      refine ⟨c + c', ?_⟩
      have : Ψ (s + t) - θ (MvPowerSeries.C (c + c')) =
          (Ψ s - θ (MvPowerSeries.C c)) + (Ψ t - θ (MvPowerSeries.C c')) := by
        rw [map_add, map_add, map_add]
        ring
      rw [this]
      exact Ideal.add_mem _ hc hc'

  let j0 : κ →+* ResidueField D := (residue D).comp (θ.comp MvPowerSeries.C)
  have hj0 : Function.Bijective j0 := by
    refine ⟨j0.injective, fun z => ?_⟩
    obtain ⟨d, rfl⟩ := residue_surjective z
    obtain ⟨c, hc⟩ := happrox d
    exact ⟨c, (Ideal.Quotient.eq.mpr hc).symm⟩
  let j : κ ≃+* ResidueField D := RingEquiv.ofBijective j0 hj0
  have hjapply : ∀ c, j c = residue D (θ (MvPowerSeries.C c)) := fun c => rfl
  have hmm : ∀ a : MvPowerSeries τ κ,
      MvPowerSeries.map j.symm.toRingHom (MvPowerSeries.map j.toRingHom a) = a := fun a => by
    ext n
    simp [MvPowerSeries.coeff_map]
  have hmm' : ∀ a : MvPowerSeries τ (ResidueField D),
      MvPowerSeries.map j.toRingHom (MvPowerSeries.map j.symm.toRingHom a) = a := fun a => by
    ext n
    simp [MvPowerSeries.coeff_map]
  let φ : MvPowerSeries τ (ResidueField D) →+* D := θ.comp (MvPowerSeries.map j.symm.toRingHom)
  have hφmap : ∀ a, φ (MvPowerSeries.map j.toRingHom a) = θ a := fun a => by
    simp only [φ, RingHom.comp_apply, hmm]
  have hφfin : φ.Finite := by
    have h1 : (algebraMap (AdicCompletion I R) (AdicCompletion I R ⊗[R] E)).Finite :=
      RingHom.finite_algebraMap.mpr inferInstance
    have h2 : (Ψ.toRingHom).Finite := RingHom.Finite.of_surjective _ Ψ.surjective
    have h3 : (χ.symm.toRingHom).Finite := RingHom.Finite.of_surjective _ χ.symm.surjective
    have h4 : (MvPowerSeries.map (σ := τ) j.symm.toRingHom).Finite :=
      RingHom.Finite.of_surjective _ fun a => ⟨MvPowerSeries.map j.toRingHom a, hmm a⟩
    exact ((h2.comp h1).comp h3).comp h4

  let α : AdicCompletion I R →+* MvPowerSeries τ (ResidueField D) :=
    (MvPowerSeries.map j.toRingHom).comp χ.toRingHom
  have hαbij : Function.Bijective α := by
    refine ⟨fun a b hab => χ.injective ?_, fun v => ⟨χ.symm (MvPowerSeries.map j.symm.toRingHom v), ?_⟩⟩
    · rw [← hmm (χ a), ← hmm (χ b)]
      exact congrArg _ hab
    · show MvPowerSeries.map j.toRingHom (χ (χ.symm (MvPowerSeries.map j.symm.toRingHom v))) = v
      rw [RingEquiv.apply_symm_apply]
      exact hmm' v
  have hφα : ∀ a, φ (α a) = Ψ (a ⊗ₜ 1) := fun a => by
    show φ (MvPowerSeries.map j.toRingHom (χ a)) = Ψ (a ⊗ₜ 1)
    rw [hφmap, hθ, RingEquiv.symm_apply_apply]
  have : IsDomain (MvPowerSeries τ (ResidueField D)) := NoZeroDivisors.to_isDomain _
  letI alg1 : Algebra (AdicCompletion I R) (MvPowerSeries τ (ResidueField D)) := α.toAlgebra
  letI alg2 : Algebra (MvPowerSeries τ (ResidueField D)) D := φ.toAlgebra
  letI alg3 : Algebra (AdicCompletion I R) D := (φ.comp α).toAlgebra
  have htower : IsScalarTower (AdicCompletion I R) (MvPowerSeries τ (ResidueField D)) D :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let β : (AdicCompletion I R ⊗[R] E) ≃ₐ[AdicCompletion I R] D :=
    AlgEquiv.ofRingEquiv (f := Ψ) fun a => by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      exact (hφα a).symm
  have hfin : Module.Finite (MvPowerSeries τ (ResidueField D)) D := hφfin
  have hrank : projectionRank D φ = genericRank R E :=
    (ClassDDTransport.genericRank_eq_of_bijective hαbij β).trans (genericRank_baseChange hRh)
  have hcp : ∀ Λ : FractionRing R →+* FractionRing (MvPowerSeries τ (ResidueField D)),
      (∀ r : R, Λ (algebraMap R (FractionRing R) r) =
        algebraMap (MvPowerSeries τ (ResidueField D)) (FractionRing (MvPowerSeries τ (ResidueField D)))
          (MvPowerSeries.map j.toRingHom (χ (algebraMap R (AdicCompletion I R) r)))) →
      ∀ i, projectionCharpoly D φ (Ψ (1 ⊗ₜ x i)) = (genericCharpoly R E (x i)).map Λ := by
    intro Λ hΛ i
    have h1 : projectionCharpoly D φ (Ψ (1 ⊗ₜ x i)) =
        genericCharpoly (MvPowerSeries τ (ResidueField D)) D (Ψ (1 ⊗ₜ x i)) := by
      unfold projectionCharpoly
      rw [dif_pos hfin]
    have h2 := ClassDDTransport.genericCharpoly_eq_of_bijective hαbij β (1 ⊗ₜ x i)
    have h3 := genericCharpoly_baseChange hRh (E := E) (x i)
    rw [h1, show Ψ (1 ⊗ₜ x i) = β (1 ⊗ₜ x i) from rfl, h2, h3, Polynomial.map_map]
    congr 1
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext r
    rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap, RingHom.comp_apply,
      ClassDDTransport.fracMap_algebraMap, RingHom.comp_apply, hΛ]
    rfl
  refine ⟨j, φ, fun a => by rw [hφmap, hθ], ?_, ?_, hrank, hcp⟩
  ·
    refine ⟨?_, ⟨fun v hv => ?_⟩, fun c => ?_, hφfin⟩
    · exact hθinj.comp fun a b hab => by rw [← hmm' a, ← hmm' b, hab]
    · by_contra hnu
      have h0 : MvPowerSeries.constantCoeff v = 0 := by
        by_contra hne
        exact hnu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne))
      have h1 : φ v ∈ maximalIdeal D := hM _ (by
        rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
          MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero])
      exact (mem_maximalIdeal _).mp h1 hv
    · show residue D (θ (MvPowerSeries.map j.symm.toRingHom (MvPowerSeries.C c))) = c
      rw [MvPowerSeries.map_C, ← hjapply]
      exact j.apply_symm_apply c
  ·
    intro d
    obtain ⟨s, rfl⟩ := Ψ.surjective d
    have hR : ∀ a : AdicCompletion I R, Ψ (a ⊗ₜ 1) ∈
        (MvPolynomial.eval₂Hom φ fun i => Ψ (1 ⊗ₜ x i)).range := fun a =>
      ⟨MvPolynomial.C (MvPowerSeries.map j.toRingHom (χ a)), by
        rw [MvPolynomial.eval₂Hom_C, hφmap, hθ, RingEquiv.symm_apply_apply]⟩
    have hEr : ∀ e : E, Ψ (1 ⊗ₜ e) ∈ (MvPolynomial.eval₂Hom φ fun i => Ψ (1 ⊗ₜ x i)).range := by
      intro e
      have hmem : e ∈ Algebra.adjoin R (Set.range x) := hx ▸ Algebra.mem_top
      induction hmem using Algebra.adjoin_induction with
      | mem g hg =>
        obtain ⟨i, rfl⟩ := hg
        exact ⟨MvPolynomial.X i, by rw [MvPolynomial.eval₂Hom_X']⟩
      | algebraMap r =>
        have h1 : (1 : AdicCompletion I R) ⊗ₜ[R] algebraMap R E r =
            algebraMap R (AdicCompletion I R) r ⊗ₜ 1 := by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
            Algebra.algebraMap_eq_smul_one r]
        rw [h1]
        exact hR _
      | add a b _ _ ha hb =>
        rw [TensorProduct.tmul_add, map_add]
        exact add_mem ha hb
      | mul a b _ _ ha hb =>
        have h2 : (1 : AdicCompletion I R) ⊗ₜ[R] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [h2, map_mul]
        exact mul_mem ha hb
    show Ψ s ∈ (MvPolynomial.eval₂Hom φ fun i => Ψ (1 ⊗ₜ x i)).range
    induction s using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a e =>
      have h1 : a ⊗ₜ[R] e = (a ⊗ₜ 1) * (1 ⊗ₜ e) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [h1, map_mul]
      exact mul_mem (hR a) (hEr e)
    | add s t hs ht =>
      rw [map_add]
      exact add_mem hs ht

end LargeCharacteristic

end
