import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.AlgebraicAdjoin
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_adjoin_range_of_isAlgebraic_range {Λ K : Type*} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ} (τ : Fin n → K) :
    letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
    Algebra.IsAlgebraic (Algebra.ofId (MvPolynomial (Fin n) Λ) K).range K →
    Algebra.IsAlgebraic (Algebra.adjoin (⊥ : Subalgebra Λ K) (Set.range τ)) K := by
  letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
  intro h
  set D := (Algebra.ofId (MvPolynomial (Fin n) Λ) K).range
  set E := Algebra.adjoin (⊥ : Subalgebra Λ K) (Set.range τ)
  have hpoly : ∀ a : MvPolynomial (Fin n) Λ, MvPolynomial.aeval τ a ∈ E := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C]
      exact E.algebraMap_mem (⟨algebraMap Λ K c, Algebra.mem_bot.2 ⟨c, rfl⟩⟩ : (⊥ : Subalgebra Λ K))
    | add p q hp hq => rw [map_add]; exact E.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact E.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hmem : ∀ d : D, (d : K) ∈ E := by
    rintro ⟨d, a, rfl⟩
    exact hpoly a
  let f : D →+* E := RingHom.codRestrict (algebraMap D K) E.toSubsemiring (fun d => hmem d)
  letI aDE : Algebra D E := f.toAlgebra
  let aEK : Algebra E K := E.toAlgebra
  let aDK : Algebra D K := D.toAlgebra
  letI : @IsScalarTower D E K aDE.toSMul aEK.toSMul aDK.toSMul :=
    @IsScalarTower.of_algebraMap_eq D E K D.toCommSemiring E.toCommSemiring inferInstance
      aDE aEK aDK (fun _ => rfl)
  have hinj : Function.Injective (algebraMap D E) := by
    intro x y hxy
    have h2 := congrArg Subtype.val hxy
    exact Subtype.ext h2
  exact Algebra.IsAlgebraic.extendScalars hinj

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_eq_zero_of_isAlgebraic {Λ K : Type*} [CommRing Λ] [Field K] [Algebra Λ K] {n : ℕ} (τ τ' : Fin n → K)
    (h' : ∀ a : MvPolynomial (Fin n) Λ, MvPolynomial.aeval τ' a = 0 →
      MvPolynomial.map (algebraMap Λ K) a = 0)
    [Algebra.IsAlgebraic (Algebra.adjoin (⊥ : Subalgebra Λ K) (Set.range τ)) K] :
    ∀ a : MvPolynomial (Fin n) Λ, MvPolynomial.aeval τ a = 0 →
      MvPolynomial.map (algebraMap Λ K) a = 0 := by
  set R := (⊥ : Subalgebra Λ K)
  have hsurj : Function.Surjective (algebraMap Λ R) := by
    rintro ⟨r, hr⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hr
    exact ⟨c, rfl⟩
  have hRK : Function.Injective (algebraMap R K) := Subtype.val_injective
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr hRK
  have hmap : ∀ a : MvPolynomial (Fin n) Λ,
      MvPolynomial.map (algebraMap R K) (MvPolynomial.map (algebraMap Λ R) a) =
        MvPolynomial.map (algebraMap Λ K) a := by
    intro a
    rw [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq]
  have hind : AlgebraicIndependent R τ' := by
    rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective _ hsurj q
    rw [MvPolynomial.aeval_map_algebraMap] at hq
    apply MvPolynomial.map_injective _ hRK
    rw [hmap, h' a hq, map_zero]
  have hb : IsTranscendenceBasis R τ :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite R τ
      hind.lift_cardinalMk_le_trdeg
  intro a ha
  have h0 : MvPolynomial.map (algebraMap Λ R) a = 0 := by
    apply hb.1
    rw [map_zero, MvPolynomial.aeval_map_algebraMap]
    exact ha
  rw [← hmap, h0, map_zero]

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.AlgebraicAdjoin
