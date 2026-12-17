import Desingularization.FunctorialResolution.RelativeIntegralClosure.TensorEquiv
import Desingularization.FunctorialResolution.Ingredients.ColonIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open TensorProduct Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.Ingredients Desingularization.FunctorialResolution.IntegralClosureOfIdeals
open scoped nonZeroDivisors

namespace Desingularization.FunctorialResolution.RelativeIntegralClosure

def PreservesIntegralClosure {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) : Prop :=
  ∀ (I₀ K Lb : Ideal A) (s d : ℕ),
    powMulIntegralClosureColonPowPreimage (I₀.map f) (K.map f) (Lb.map f) s d = ((Ideal.span (f '' powMulIntegralClosureColonPowPreimage I₀ K Lb s d) : Ideal B) : Set B)

theorem PreservesIntegralClosure.comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] {f : A →+* B} {g : B →+* C}
    (hf : PreservesIntegralClosure f) (hg : PreservesIntegralClosure g) : PreservesIntegralClosure (g.comp f) := by
  intro I₀ K Lb s d
  have h1 := hg (I₀.map f) (K.map f) (Lb.map f) s d
  rw [hf I₀ K Lb s d] at h1
  simp only [Ideal.map_map] at h1
  rw [h1]
  congr 1
  change Ideal.map g (Ideal.span (f '' powMulIntegralClosureColonPowPreimage I₀ K Lb s d)) = _
  rw [Ideal.map_span, ← Set.image_comp]
  rfl

theorem algebraMap_tensor_eq_includeLeft {A C B : Type u} [CommRing A] [CommRing C] [CommRing B] [Algebra A C] [Algebra A B] :
    algebraMap C (C ⊗[A] B) = (Algebra.TensorProduct.includeLeft : C →ₐ[A] C ⊗[A] B).toRingHom := by
  rfl

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem preservesIntegralClosure_of_flat [Module.Flat A B] [IsNoetherianRing A]
    (hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e)
    (hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) = {x | x ∈ integralClosureSet (J.map (algebraMap A B))})
    (hIclC : ∀ M : Ideal (integralClosure A (FractionRing A)),
      (Ideal.span (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B) '' integralClosureSet M) : Set _) =
        {x | x ∈ integralClosureSet (M.map (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B)))}) :
    PreservesIntegralClosure (algebraMap A B) := by
  intro I₀ K Lb s d
  obtain ⟨e, hR⟩ : ∃ e : integralClosure A (FractionRing A) ⊗[A] B ≃+* integralClosure B (FractionRing B),
      (e : integralClosure A (FractionRing A) ⊗[A] B →+* integralClosure B (FractionRing B)).comp (Algebra.TensorProduct.includeRight :
        B →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B).toRingHom =
        algebraMap B (integralClosure B (FractionRing B)) :=
    ⟨_, integralClosureTensorEquiv_includeRight hED hIcl⟩
  have hR' : ∀ b : B, (e : integralClosure A (FractionRing A) ⊗[A] B →+* integralClosure B (FractionRing B)) ((Algebra.TensorProduct.includeRight :
      B →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B) b) =
      algebraMap B (integralClosure B (FractionRing B)) b := fun b => by
    rw [← hR]; rfl
  obtain ⟨g, hg⟩ : ∃ g : A →+* integralClosure A (FractionRing A) ⊗[A] B,
      g = (Algebra.TensorProduct.includeLeft :
        integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B).toRingHom.comp (algebraMap A (integralClosure A (FractionRing A))) := ⟨_, rfl⟩
  have halg : (algebraMap B (integralClosure B (FractionRing B))).comp (algebraMap A B) =
      (e : integralClosure A (FractionRing A) ⊗[A] B →+* integralClosure B (FractionRing B)).comp g := by
    subst hg
    ext a
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← hR', AlgHom.commutes]
    rfl
  have hFG : (Lb.map (algebraMap A (integralClosure A (FractionRing A)))).FG :=
    Ideal.FG.map (IsNoetherian.noetherian Lb) _
  have hY := map_colon_of_flat (A := A) (B := B) (K.map (algebraMap A (integralClosure A (FractionRing A))))
    (Lb.map (algebraMap A (integralClosure A (FractionRing A)))) hFG
  have hgI : ∀ J : Ideal A, Ideal.map (Algebra.TensorProduct.includeLeft :
        integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B) (J.map (algebraMap A (integralClosure A (FractionRing A)))) = J.map g := by
    intro J
    rw [hg, ← Ideal.map_map]
    rfl
  have hmid := NormalizedBlowupIdeals.map_pow_mul_integralClosure_colon_pow (A := A) (B := integralClosure A (FractionRing A) ⊗[A] B) (C := integralClosure B (FractionRing B)) g e ((e : integralClosure A (FractionRing A) ⊗[A] B →+* integralClosure B (FractionRing B)).comp g) I₀ K Lb _ rfl s d rfl
  have hN : Ideal.map (Algebra.TensorProduct.includeLeft :
        integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B)
      ((I₀.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s *
        Ideal.span (integralClosureSet (((K.map (algebraMap A (integralClosure A (FractionRing A)))).colon
          ((Lb.map (algebraMap A (integralClosure A (FractionRing A))) : Ideal _) : Set _)) ^ d))) =
      Ideal.map g I₀ ^ s *
      @IntegralClosurePowers.integralClosureIdeal (integralClosure A (FractionRing A) ⊗[A] B) _
        ((Ideal.map g K).colon ((Ideal.map g Lb : Ideal _) : Set _) ^ d) := by
    rw [Ideal.map_mul, Ideal.map_pow, hgI]
    congr 1
    apply SetLike.coe_injective
    rw [Ideal.map_span]
    have hc := hIclC (((K.map (algebraMap A (integralClosure A (FractionRing A)))).colon
        ((Lb.map (algebraMap A (integralClosure A (FractionRing A))) : Ideal _) : Set _)) ^ d)
    refine hc.trans ?_
    have hXY : Ideal.map (algebraMap (integralClosure A (FractionRing A)) (integralClosure A (FractionRing A) ⊗[A] B))
        (((K.map (algebraMap A (integralClosure A (FractionRing A)))).colon
          ((Lb.map (algebraMap A (integralClosure A (FractionRing A))) : Ideal _) : Set _)) ^ d) =
        (Ideal.map g K).colon ((Ideal.map g Lb : Ideal _) : Set _) ^ d := by
      change Ideal.map (Algebra.TensorProduct.includeLeft :
        integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A) ⊗[A] B) _ = _
      rw [Ideal.map_pow, hY, hgI, hgI]
    rw [hXY, IntegralClosurePowers.coe_integralClosureIdeal]
    rfl
  have hkey := hN ▸ hmid
  ext x
  simp only [powMulIntegralClosureColonPowPreimage, Set.mem_ofPred_eq, Ideal.map_map]
  rw [halg, ← hkey, ← hR', Ideal.map_comap_of_equiv, Ideal.mem_comap]
  simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  rw [← Ideal.mem_comap, comap_map_includeLeft_of_flat]
  rfl

end

section

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

theorem preservesIntegralClosure_of_smooth [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : PreservesIntegralClosure (algebraMap A B) := by
  have hED : ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e := by
    intro y hy
    exact exists_nonZeroDivisor_mul_mem_of_isIntegral (K := FractionRing A)
      Desingularization.FunctorialResolution.NormalizationBaseChange.normalization_smooth_base_change
      (fractionRingMap A B) hy
  have hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) =
        {x | x ∈ integralClosureSet (J.map (algebraMap A B))} := fun J =>
    Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.span_map_integralClosureSet_eq J
  have hIclC : ∀ M : Ideal (integralClosure A (FractionRing A)),
      (Ideal.span (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B) '' integralClosureSet M) : Set _) =
        {x | x ∈ integralClosureSet (M.map (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B)))} := by
    intro M
    have h := Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange.span_map_integralClosureSet_eq
      (A := integralClosure A (FractionRing A)) (B := integralClosure A (FractionRing A) ⊗[A] B) M
    exact h
  exact preservesIntegralClosure_of_flat hED hIcl hIclC

theorem exists_denominator_of_localization [IsNoetherianRing A] [IsReduced A] (M : Submonoid A) [IsLocalization M B] :
    ∀ y : FractionRing B, IsIntegral B y → ∃ δ ∈ A⁰, ∃ e : B,
      algebraMap B (FractionRing B) (algebraMap A B δ) * y = algebraMap B (FractionRing B) e := by
  intro y _
  obtain ⟨⟨b, t⟩, hbt⟩ := IsLocalization.surj B⁰ y
  obtain ⟨⟨a₀, m⟩, hm⟩ := IsLocalization.surj M (t : B)
  dsimp only at hbt hm
  have ha₀ : algebraMap A B a₀ ∈ B⁰ := by
    rw [← hm]
    exact mul_mem t.2 (IsLocalization.map_units B m).mem_nonZeroDivisors
  obtain ⟨δ, hδ, b', hb'⟩ := exists_nonZeroDivisor_dvd M a₀ ha₀
  refine ⟨δ, hδ, algebraMap A B m * b' * b, ?_⟩
  rw [← hb', ← hm]
  simp only [map_mul]
  rw [← hbt]
  ring

theorem preservesIntegralClosure_localization [IsNoetherianRing A] [IsReduced A] (M : Submonoid A) [IsLocalization M B] :
    PreservesIntegralClosure (algebraMap A B) := by
  have : Module.Flat A B := IsLocalization.flat B M
  have hIcl : ∀ J : Ideal A,
      (Ideal.span (algebraMap A B '' integralClosureSet J) : Set B) =
        {x | x ∈ integralClosureSet (J.map (algebraMap A B))} := fun J =>
    integralClosureIdeal_localization M J
  have hIclC : ∀ N : Ideal (integralClosure A (FractionRing A)),
      (Ideal.span (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B) '' integralClosureSet N) : Set _) =
        {x | x ∈ integralClosureSet (N.map (algebraMap _ (integralClosure A (FractionRing A) ⊗[A] B)))} :=
    fun N => by
      have h := integralClosureIdeal_localization (A := integralClosure A (FractionRing A)) (B := integralClosure A (FractionRing A) ⊗[A] B)
        (Algebra.algebraMapSubmonoid (integralClosure A (FractionRing A)) M) N
      exact h
  exact preservesIntegralClosure_of_flat (exists_denominator_of_localization M) hIcl hIclC

end

end Desingularization.FunctorialResolution.RelativeIntegralClosure
