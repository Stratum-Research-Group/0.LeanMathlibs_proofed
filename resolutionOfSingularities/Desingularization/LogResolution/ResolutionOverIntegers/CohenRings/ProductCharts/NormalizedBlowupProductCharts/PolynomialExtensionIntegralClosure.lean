import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupLocalizationConditions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace IntegralityOverSubring

theorem isIntegral_of_algebraMap_mem_subring {E B : Type*} [CommRing E] [CommRing B] [Algebra B E] (D : Subring E)
    (h : ∀ b : B, algebraMap B E b ∈ D) {x : E} (hx : IsIntegral B x) : IsIntegral D x := by
  let : Algebra B D := ((algebraMap B E).codRestrict D h).toAlgebra
  have : IsScalarTower B D E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_of_isIntegral_range {T E : Type*} [CommRing T] [CommRing E] (g : T →+* E) {x : E}
    (hx : IsIntegral g.range x) : @IsIntegral T E _ _ g.toAlgebra x := by
  let : Algebra T E := g.toAlgebra
  let : Algebra T g.range := g.rangeRestrict.toAlgebra
  have : IsScalarTower T g.range E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral T g.range := ⟨fun y => by
    obtain ⟨y, t, rfl⟩ := y
    have : (⟨g t, t, rfl⟩ : g.range) = algebraMap T g.range t := rfl
    rw [this]; exact isIntegral_algebraMap⟩
  exact isIntegral_trans x hx

end IntegralityOverSubring

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IntegralityOverSubring in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem integralClosureOfPolynomialExtension : IntegralClosureOfPolynomialExtension.{u} := by
  intro k K K' _ _ _ _ _ ι N z A hz hcl x hx
  classical
  set Θ : MvPolynomial (Fin N) K →+* K' := MvPolynomial.eval₂Hom ι.toRingHom z with hΘ
  have hρ : Function.Injective ι.toRingHom.rangeRestrictField := fun a b h => by
    have := congrArg Subtype.val h
    exact ι.toRingHom.injective this
  have hΘinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : MvPolynomial.aeval z (MvPolynomial.map ι.toRingHom.rangeRestrictField p) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      exact hp
    have h2 := (algebraicIndependent_iff.mp hz) _ h1
    exact (MvPolynomial.map_injective _ hρ) (by rw [h2, map_zero])
  set D : Subring K' := Θ.range with hD
  let eD : MvPolynomial (Fin N) K ≃+* D :=
    RingEquiv.ofBijective Θ.rangeRestrict ⟨fun a b h => hΘinj (congrArg Subtype.val h), Θ.rangeRestrict_surjective⟩
  have : UniqueFactorizationMonoid D := eD.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsIntegrallyClosed D := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hSD : Subring.closure (Set.range ι ∪ Set.range z) ≤ D := by
    rw [Subring.closure_le]
    rintro y (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C c, by simp [hΘ]⟩
    · exact ⟨MvPolynomial.X i, by simp [hΘ]⟩
  have : FaithfulSMul D K' := (faithfulSMul_iff_algebraMap_injective D K').mpr Subtype.val_injective
  have : IsFractionRing D K' := IsFractionRing.of_field _ _ fun y => by
    have hy : y ∈ Subfield.closure (Set.range ι ∪ Set.range z) := by rw [hcl]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hy
    exact ⟨⟨a, hSD ha⟩, ⟨b, hSD hb⟩, rfl⟩
  set B := Algebra.adjoin k (ι '' (A : Set K) ∪ Set.range z) with hB
  let g : MvPolynomial (Fin N) A →+* K' := Θ.comp (MvPolynomial.map (algebraMap A K))
  have hBg : ∀ b : B, algebraMap B K' b ∈ g.range := by
    have hk : ∀ c : k, algebraMap k K' c ∈ g.range.toSubsemiring := fun c =>
      ⟨MvPolynomial.C (algebraMap k A c), by simp [g, hΘ]⟩
    let S' : Subalgebra k K' := ⟨g.range.toSubsemiring, hk⟩
    have hle : B ≤ S' := Algebra.adjoin_le (by
      rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨a, ha⟩, by simp [g, hΘ]⟩
      · exact ⟨MvPolynomial.X i, by simp [g, hΘ]⟩)
    intro b; exact hle b.2
  have hxg : IsIntegral g.range x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IntegralityOverSubring.isIntegral_of_algebraMap_mem_subring _ hBg hx
  have hxD : IsIntegral D x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IntegralityOverSubring.isIntegral_of_algebraMap_mem_subring D (fun y => by
    obtain ⟨y, t, rfl⟩ := y
    exact ⟨MvPolynomial.map (algebraMap A K) t, rfl⟩) hxg
  obtain ⟨⟨_, f, rfl⟩, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxD
  change Θ f = x at hf
  let _ : Algebra (MvPolynomial (Fin N) A) K' := g.toAlgebra
  have hxT : IsIntegral (MvPolynomial (Fin N) A) x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.IntegralityOverSubring.isIntegral_of_isIntegral_range g hxg
  let Θ' : MvPolynomial (Fin N) K →ₐ[MvPolynomial (Fin N) A] K' := { Θ with commutes' := fun _ => rfl }
  have hfT : IsIntegral (MvPolynomial (Fin N) A) f :=
    (isIntegral_algHom_iff Θ' hΘinj).mp (by rw [show Θ' f = x from hf]; exact hxT)
  have hc := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hfT
  rw [← hf, hΘ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  set S₁ := Algebra.adjoin k (ι '' {y : K | IsIntegral A y} ∪ Set.range z)
  have h1 : ∀ d, ι.toRingHom (f.coeff d) ∈ S₁ := fun d =>
    Algebra.subset_adjoin (Set.mem_union_left _ ⟨_, hc d, rfl⟩)
  have h2 : ∀ i, z i ∈ S₁ := fun i => Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  exact Subalgebra.sum_mem S₁ fun d _ => Subalgebra.mul_mem S₁ (h1 d)
    (Subalgebra.prod_mem S₁ fun i _ => Subalgebra.pow_mem S₁ (h2 i) _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
