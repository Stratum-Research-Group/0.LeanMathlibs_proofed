import Mathlib

set_option linter.style.haveILetI false

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open scoped Pointwise

universe u

theorem primesOverConjugateOnFiniteSubfield {R L E : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field L] [Algebra R L]
    [IsFractionRing R L] [Field E] [Algebra L E] [Algebra R E] [IsScalarTower R L E] [CharZero L] [IsAlgClosed E]
    [Algebra.IsAlgebraic L E] (P1 P2 : Ideal (integralClosure R E)) [P1.IsPrime] [P2.IsPrime]
    (h : P1.comap (algebraMap R (integralClosure R E)) = P2.comap (algebraMap R (integralClosure R E)))
    (F : IntermediateField L E) [FiniteDimensional L F] :
    ∃ τ : E ≃ₐ[L] E, ∀ x : integralClosure R E, (x : E) ∈ F → ∀ y : integralClosure R E, (y : E) = τ x →
      (y ∈ P2 ↔ x ∈ P1) := by
  classical
  haveI : IsAlgClosure L E := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois L E := inferInstance
  set Ω : IntermediateField L E := IntermediateField.normalClosure L F E with hΩ
  haveI : IsScalarTower R Ω E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional L Ω := inferInstance
  haveI : IsGalois L Ω := inferInstance
  let S := integralClosure R Ω
  haveI : IsFractionRing S Ω := integralClosure.isFractionRing_of_finite_extension L Ω
  letI := IsIntegralClosure.MulSemiringAction R L Ω S
  haveI : SMulCommClass Gal(Ω/L) R S := ⟨fun g r s => by
    show galRestrict R L Ω S g (r • s) = r • galRestrict R L Ω S g s
    exact map_smul _ r s⟩
  haveI hinv : Algebra.IsInvariant R S Gal(Ω/L) := Algebra.isInvariant_of_isGalois R L Ω S

  let φ : S →ₐ[R] integralClosure R E :=
    { toFun := fun s => ⟨((s : Ω) : E), by
        have h1 : IsIntegral R (s : Ω) := s.2
        exact h1.map (IsScalarTower.toAlgHom R Ω E)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun r => by
        apply Subtype.ext
        change ((algebraMap R S r : Ω) : E) = algebraMap R E r
        rfl }
  have hφ : ∀ s : S, ((φ s : integralClosure R E) : E) = ((s : Ω) : E) := fun _ => rfl
  haveI : (P1.comap φ.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  haveI : (P2.comap φ.toRingHom).IsPrime := Ideal.comap_isPrime _ _
  have hunder : (P1.comap φ.toRingHom).under R = (P2.comap φ.toRingHom).under R := by
    simp only [Ideal.under, Ideal.comap_comap]
    have : φ.toRingHom.comp (algebraMap R S) = algebraMap R (integralClosure R E) :=
      RingHom.ext fun r => φ.commutes r
    rw [this]
    exact h
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S Gal(Ω/L)
    (P1.comap φ.toRingHom) (P2.comap φ.toRingHom) hunder
  refine ⟨σ.liftNormal E, fun x hxF y hy => ?_⟩
  have hxΩ : (x : E) ∈ Ω := IntermediateField.le_normalClosure F hxF
  let s : S := ⟨⟨(x : E), hxΩ⟩, by
    have hx : IsIntegral R (x : E) := x.2
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R Ω E)
      (algebraMap Ω E).injective).mp hx⟩
  have hxs : φ s = x := Subtype.ext rfl
  have hys : φ (σ • s) = y := by
    apply Subtype.ext
    rw [hφ, hy]
    have e1 : ((σ • s : S) : Ω) = σ (s : Ω) := algebraMap_galRestrict_apply R σ s
    rw [e1]
    have e2 := AlgEquiv.liftNormal_commutes σ E (s : Ω)
    exact e2.symm
  rw [← hxs, ← hys]
  change σ • s ∈ P2.comap φ.toRingHom ↔ s ∈ P1.comap φ.toRingHom
  rw [hσ]
  exact Ideal.smul_mem_pointwise_smul_iff

end Foliation.AllRanks.Global.Stages

end
