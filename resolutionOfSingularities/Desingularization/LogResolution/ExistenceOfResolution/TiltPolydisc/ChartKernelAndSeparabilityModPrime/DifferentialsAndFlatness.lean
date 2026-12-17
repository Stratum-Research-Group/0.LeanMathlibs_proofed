import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.AlgebraicAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.formallyUnramified_fractionRing_of_span_differentials {Λ B : Type*} [CommRing Λ] [CommRing B] [IsDomain B] [Algebra Λ B] {n : ℕ}
    (τ : Fin n → B) (b0 : B) (hb0 : b0 ≠ 0)
    (hspan : Submodule.span (Localization.Away b0) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away b0) (algebraMap B _ (τ i))) = ⊤) :
    letI := (MvPolynomial.aeval (R := Λ) (fun i => algebraMap B (FractionRing B) (τ i))).toRingHom.toAlgebra
    Algebra.FormallyUnramified (MvPolynomial (Fin n) Λ) (FractionRing B) := by
  set K := FractionRing B
  set A := MvPolynomial (Fin n) Λ
  set Bx := Localization.Away b0
  letI : Algebra A K := (MvPolynomial.aeval (R := Λ) (fun i => algebraMap B K (τ i))).toRingHom.toAlgebra
  have hu : IsUnit (algebraMap B K b0) :=
    isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective B K)).2 hb0)
  letI : Algebra Bx K := (IsLocalization.Away.lift b0 hu).toAlgebra
  have hBxK : ∀ b : B, algebraMap Bx K (algebraMap B Bx b) = algebraMap B K b := fun b =>
    IsLocalization.lift_eq _ _
  have : IsScalarTower Λ Bx K := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply Λ B Bx, hBxK, ← IsScalarTower.algebraMap_apply])
  have : IsScalarTower Λ A K := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])
  have : SMulCommClass A Bx K := ⟨fun a b x => by
    simp only [Algebra.smul_def]; ring⟩
  let φ := KaehlerDifferential.map Λ A Bx K
  have hker : ∀ z : Bx, KaehlerDifferential.D A K (algebraMap Bx K z) = 0 := by
    intro z
    have hle : Submodule.span Bx (Set.range fun i =>
        KaehlerDifferential.D Λ Bx (algebraMap B Bx (τ i))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change φ _ = 0
      rw [KaehlerDifferential.map_D, hBxK]
      have hx : algebraMap B K (τ i) = algebraMap A K (MvPolynomial.X i) := by
        change _ = MvPolynomial.aeval _ (MvPolynomial.X i)
        rw [MvPolynomial.aeval_X]
      rw [hx, Derivation.map_algebraMap]
    rw [hspan] at hle
    have hz := hle (Submodule.mem_top : KaehlerDifferential.D Λ Bx z ∈ ⊤)
    rw [LinearMap.mem_ker, KaehlerDifferential.map_D] at hz
    exact hz
  have hB : ∀ b : B, KaehlerDifferential.D A K (algebraMap B K b) = 0 := by
    intro b
    rw [← hBxK]
    exact hker _
  have hall : ∀ y : K, KaehlerDifferential.D A K y = 0 := by
    intro y
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors B) y
    have hs : algebraMap B K (s : B) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective B K)).2 (nonZeroDivisors.ne_zero s.2)
    have e : IsLocalization.mk' K a s * algebraMap B K s = algebraMap B K a :=
      IsLocalization.mk'_spec K a s
    have h := congrArg (KaehlerDifferential.D A K) e
    rw [Derivation.leibniz, hB, hB, smul_zero, zero_add] at h
    show KaehlerDifferential.D A K (IsLocalization.mk' K a s) = 0
    exact (smul_eq_zero.mp h).resolve_left hs
  refine ⟨?_⟩
  rw [← Submodule.subsingleton_iff K, ← subsingleton_iff_bot_eq_top,
    ← KaehlerDifferential.span_range_derivation, eq_comm, Submodule.span_eq_bot]
  rintro _ ⟨y, rfl⟩
  exact hall y

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.flat_of_formallyEtale {A S : Type*} [CommRing A] [IsNoetherianRing A] [CommRing S] [Algebra A S]
    [Algebra.FormallyEtale A S] [Algebra.FiniteType A S] : Module.Flat A S := by
  have : Algebra.FinitePresentation A S := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.Etale A S := {}
  exact Algebra.Smooth.flat A S

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.essFiniteType_fractionRing {Λ S' B : Type*} [CommRing Λ] [CommRing S'] [CommRing B] [IsDomain B] [Algebra Λ S']
    [Algebra Λ B] [Algebra.FiniteType Λ S'] (β : S' →ₐ[Λ] B) (M : Submonoid S')
    (hM : ∀ m ∈ M, IsUnit (β m)) (hsurj : ∀ b : B, ∃ y : S', ∃ m ∈ M, β m * b = β y) :
    Algebra.EssFiniteType Λ (FractionRing B) := by
  set R := β.range
  have : Algebra.FiniteType Λ R :=
    Algebra.FiniteType.of_surjective β.rangeRestrict β.rangeRestrict_surjective
  let M' : Submonoid R := M.map β.rangeRestrict
  have : IsLocalization M' B := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, m, hm, rfl⟩
      exact hM m hm
    · intro b
      obtain ⟨y, m, hm, h⟩ := hsurj b
      refine ⟨(β.rangeRestrict y, ⟨β.rangeRestrict m, m, hm, rfl⟩), ?_⟩
      change b * β m = β y
      rw [mul_comm]
      exact h
    · intro x y hxy
      exact ⟨1, by rw [Subtype.val_injective hxy]⟩
  have : Algebra.EssFiniteType R B := Algebra.EssFiniteType.of_isLocalization B M'
  have : Algebra.EssFiniteType Λ B := Algebra.EssFiniteType.comp Λ R B
  have : Algebra.EssFiniteType B (FractionRing B) :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors B)
  exact Algebra.EssFiniteType.comp Λ B (FractionRing B)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
