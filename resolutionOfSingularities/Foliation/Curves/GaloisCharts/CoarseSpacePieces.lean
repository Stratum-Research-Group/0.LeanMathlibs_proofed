import Foliation.Curves.GaloisCharts.CoarseSpaceGaloisInvariants
import Foliation.Algebra.NoetherInvariants

open Foliation.Statement.CompleteModels Foliation.Curves.GaloisCharts

universe u

namespace Foliation.Curves.GaloisCharts

set_option linter.style.haveILetI false in
theorem galoisDescendedPieceProperties : GaloisDescendedPieceProperties.{u} := by
  intro k K L _ _ _ _ _ _ _ _ _ _ B hBfg hBF hB
  classical
  set C := comapBaseField k K B with hC

  letI act : MulSemiringAction (L ≃ₐ[K] L) B :=
  { smul := fun g b => galoisRestrictSubalgebra B hB g b
    one_smul := fun b => Subtype.ext rfl
    mul_smul := fun g h b => Subtype.ext rfl
    smul_zero := fun g => Subtype.ext (map_zero g)
    smul_add := fun g a b => Subtype.ext (map_add g _ _)
    smul_one := fun g => Subtype.ext (map_one g)
    smul_mul := fun g a b => Subtype.ext (map_mul g _ _) }
  have hsmul : ∀ (g : L ≃ₐ[K] L) (b : B), ((g • b : B) : L) = g b := fun _ _ => rfl
  have hfix : ∀ b : B, (∀ g : L ≃ₐ[K] L, g • b = b) → ∃ a : K, algebraMap K L a = b := by
    intro b hb
    have hf : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) := by
      rw [IntermediateField.mem_fixedField_iff]
      intro g _
      exact congrArg (fun t : B => (t : L)) (hb g)
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hf
    exact hf
  refine ⟨?_, hasFractionField_comapBaseField B hB hBF, ?_⟩
  ·
    haveI : SMulCommClass (L ≃ₐ[K] L) k B := ⟨fun g c b => by
      apply Subtype.ext
      rw [hsmul, Subalgebra.coe_smul, Subalgebra.coe_smul, hsmul, Algebra.smul_def, Algebra.smul_def, map_mul,
        IsScalarTower.algebraMap_apply k K L, g.commutes]⟩
    have hN := (Algebra.noetherInvariantsFiniteType.{u, u, u} k B (L ≃ₐ[K] L) ((Subalgebra.fg_iff_finiteType B).1 hBfg)).1
    let φ : C →ₐ[k] B :=
      { toRingHom := comapBaseFieldToSubalgebra B
        commutes' := fun c => Subtype.ext (by
          show algebraMap K L (algebraMap k K c) = algebraMap k L c
          rw [← IsScalarTower.algebraMap_apply]) }
    have hφ : Function.Injective φ := by
      intro a b h
      apply Subtype.ext
      have h1 := congrArg (fun t : B => (t : L)) h
      exact (algebraMap K L).injective h1
    have hrange : φ.range = FixedPoints.subalgebra k B (L ≃ₐ[K] L) := by
      ext b
      constructor
      · rintro ⟨c, rfl⟩
        show ∀ g : L ≃ₐ[K] L, g • φ c = φ c
        intro g
        apply Subtype.ext
        rw [hsmul]
        show g (algebraMap K L (c : K)) = algebraMap K L (c : K)
        exact g.commutes _
      · intro hb
        obtain ⟨a, ha⟩ := hfix b hb
        refine ⟨⟨a, mem_comapBaseField'.2 (ha ▸ b.2)⟩, Subtype.ext ?_⟩
        show algebraMap K L a = b
        exact ha
    let e : C ≃ₐ[k] FixedPoints.subalgebra k B (L ≃ₐ[K] L) :=
      (AlgEquiv.ofInjective φ hφ).trans (Subalgebra.equivOfEq _ _ hrange)
    exact (Subalgebra.fg_iff_finiteType C).2 (Algebra.FiniteType.equiv hN e.symm)
  · intro Rr
    constructor
    · rintro ⟨P, hP, hRr⟩

      letI : Algebra C B := (comapBaseFieldToSubalgebra B).toAlgebra
      have hιL : ∀ c : C, ((algebraMap C B c : B) : L) = algebraMap K L (c : K) := fun _ => rfl
      haveI : SMulCommClass (L ≃ₐ[K] L) C B := ⟨fun g c b => by
        apply Subtype.ext
        rw [hsmul, Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul, hsmul, map_mul, hιL,
          g.commutes]⟩
      haveI : Algebra.IsInvariant C B (L ≃ₐ[K] L) := ⟨fun b hb => by
        obtain ⟨a, ha⟩ := hfix b hb
        exact ⟨⟨a, mem_comapBaseField'.2 (ha ▸ b.2)⟩, Subtype.ext ha⟩⟩
      haveI : Algebra.IsIntegral C B := Algebra.IsInvariant.isIntegral C B (L ≃ₐ[K] L)
      have hker : (⊥ : Ideal B).comap (algebraMap C B) ≤ P := by
        intro c hc
        have h0 : algebraMap C B c = 0 := hc
        have : c = 0 := by
          apply Subtype.ext
          have h1 := congrArg (fun t : B => (t : L)) h0
          simp only [hιL, ZeroMemClass.coe_zero] at h1
          simpa using (map_eq_zero_iff _ (algebraMap K L).injective).1 h1
        rw [this]; exact P.zero_mem
      obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hker
      refine ⟨localizationSubalgebra' B Q hQ, ⟨Q, hQ, rfl⟩, ?_⟩
      apply SetLike.coe_injective
      ext x
      rw [hRr]
      show x ∈ localizationSet k C P ↔ x ∈ comapBaseField k K (localizationSubalgebra' B Q hQ)
      rw [mem_comapBaseField']
      show _ ↔ algebraMap K L x ∈ localizationSet k B Q
      rw [algebraMap_mem_localizationSet_iff_comapBaseField B hB Q hQ x]
      have : Q.comap (comapBaseFieldToSubalgebra B) = P := hQP
      rw [this]
    · rintro ⟨O, ⟨Q, hQ, hO⟩, rfl⟩
      refine ⟨Q.comap (comapBaseFieldToSubalgebra B), Ideal.comap_isPrime _ _, ?_⟩
      ext x
      show x ∈ comapBaseField k K O ↔ _
      rw [mem_comapBaseField', ← SetLike.mem_coe, hO, algebraMap_mem_localizationSet_iff_comapBaseField B hB Q hQ x]

end Foliation.Curves.GaloisCharts
