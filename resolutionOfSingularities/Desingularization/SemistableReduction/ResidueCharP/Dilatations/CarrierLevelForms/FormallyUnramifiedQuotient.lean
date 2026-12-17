import Mathlib

namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
open TensorProduct

theorem formallyUnramified_of_formallyUnramified_quotient {P B : Type*} [CommRing P] [CommRing B] [Algebra P B] [IsLocalRing B] [Algebra.EssFiniteType P B]
    (J : Ideal P) (hJ : J.map (algebraMap P B) ≠ ⊤) [Algebra.FormallyUnramified P (B ⧸ J.map (algebraMap P B))] :
    Algebra.FormallyUnramified P B := by
  set I := J.map (algebraMap P B) with hI
  have hsurj : Function.Surjective (algebraMap B (B ⧸ I)) := Ideal.Quotient.mk_surjective
  have hex := KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange P B (B ⧸ I) hsurj
  have hker : RingHom.ker (algebraMap B (B ⧸ I)) = I := Ideal.mk_ker
  have hsub : Subsingleton (Ω[(B ⧸ I)⁄P]) := inferInstance
  have hzero : ∀ x ∈ I, ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D P B x) = 0 := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => ((1 : B ⧸ I) ⊗ₜ[B] KaehlerDifferential.D P B x) = 0) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, ha, rfl⟩
      simp
    · simp
    · intro x y _ _ h1 h2
      rw [map_add, TensorProduct.tmul_add, h1, h2, add_zero]
    · intro b x hx' h1
      rw [smul_eq_mul, Derivation.leibniz, TensorProduct.tmul_add, TensorProduct.tmul_smul, h1, smul_zero, zero_add,
        ← TensorProduct.smul_tmul]
      have : x • (1 : B ⧸ I) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.2 hx'
      rw [this, TensorProduct.zero_tmul]
  have hT : Subsingleton ((B ⧸ I) ⊗[B] Ω[B⁄P]) := by
    refine ⟨fun a b => ?_⟩
    have key : ∀ a : (B ⧸ I) ⊗[B] Ω[B⁄P], a = 0 := by
      intro a
      obtain ⟨c, rfl⟩ := (hex a).1 (Subsingleton.elim _ _)
      obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ c
      rw [KaehlerDifferential.kerCotangentToTensor_toCotangent]
      exact hzero x (hker.le x.2)
    rw [key a, key b]
  have hQ : Subsingleton (Ω[B⁄P] ⧸ (I • (⊤ : Submodule B Ω[B⁄P]))) :=
    (TensorProduct.quotTensorEquivQuotSMul (Ω[B⁄P]) I).symm.toEquiv.subsingleton
  have htop : I • (⊤ : Submodule B Ω[B⁄P]) = ⊤ :=
    eq_top_iff.2 fun m _ => (Submodule.Quotient.mk_eq_zero _).1 (Subsingleton.elim _ _)
  have hfin : Module.Finite B Ω[B⁄P] := inferInstance
  have hjac : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsLocalRing.le_maximalIdeal hJ
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot I (⊤ : Submodule B Ω[B⁄P]) hfin.fg_top htop.ge hjac
  refine ⟨?_⟩
  exact (Submodule.subsingleton_iff B).1 ⟨fun a b => by
    have ha : ∀ N : Submodule B Ω[B⁄P], N = ⊥ := fun N => le_bot_iff.1 (hbot ▸ le_top)
    rw [ha a, ha b]⟩

theorem formallyUnramified_of_surjective_of_ker_eq_map {P B T : Type*} [CommRing P] [CommRing B] [CommRing T] [Algebra P B] [Algebra P T] [IsLocalRing B] [Nontrivial T]
    [Algebra.EssFiniteType P B] (φ : B →ₐ[P] T) (hφ : Function.Surjective φ) (J : Ideal P)
    (hJ : RingHom.ker φ.toRingHom = J.map (algebraMap P B)) [Algebra.FormallyUnramified P T] : Algebra.FormallyUnramified P B := by
  have hne : J.map (algebraMap P B) ≠ ⊤ := by
    rw [← hJ]; exact RingHom.ker_ne_top _
  let e : (B ⧸ RingHom.ker φ.toRingHom) ≃ₐ[P] T := Ideal.quotientKerAlgEquivOfSurjective hφ
  let e2 : (B ⧸ J.map (algebraMap P B)) ≃ₐ[P] T := (Ideal.quotientEquivAlgOfEq P hJ.symm).trans e
  have : Algebra.FormallyUnramified P (B ⧸ J.map (algebraMap P B)) := Algebra.FormallyUnramified.of_equiv e2.symm
  exact formallyUnramified_of_formallyUnramified_quotient J hne

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts
