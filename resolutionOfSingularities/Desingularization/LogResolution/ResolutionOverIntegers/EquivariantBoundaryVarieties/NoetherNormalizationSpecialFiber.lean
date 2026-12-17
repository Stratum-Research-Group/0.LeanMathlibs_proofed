import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UniformizerPowers
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
open MvPolynomial IsLocalRing

theorem injective_of_ker_le_span_uniformizer {k A : Type*} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k]
    [CommRing A] [IsDomain A] [Algebra k A] {ϖ : k} (hϖ : Irreducible ϖ)
    (hϖA : algebraMap k A ϖ ≠ 0) {s : ℕ} (φ : MvPolynomial (Fin s) k →ₐ[k] A)
    (hker : ∀ f, φ f = 0 → f ∈ Ideal.span {C ϖ}) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  have hstep : ∀ f, φ f = 0 → ∃ h, φ h = 0 ∧ f = C ϖ * h := by
    intro f hf
    obtain ⟨h, rfl⟩ := Ideal.mem_span_singleton'.1 (hker f hf)
    refine ⟨h, ?_, mul_comm _ _⟩
    rw [map_mul, MvPolynomial.algHom_C] at hf
    exact (mul_eq_zero.1 hf).resolve_right hϖA
  have hpow : ∀ n : ℕ, ∀ f, φ f = 0 →
      f ∈ (Ideal.span {C ϖ} : Ideal (MvPolynomial (Fin s) k)) ^ n := by
    intro n
    induction n with
    | zero => intro f _; simp
    | succ n ih =>
      intro f hf
      obtain ⟨h, hh, rfl⟩ := hstep f hf
      rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ih h hh)
  have hne : (Ideal.span {C ϖ} : Ideal (MvPolynomial (Fin s) k)) ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    have := hu.map (constantCoeff (R := k) (σ := Fin s))
    rw [constantCoeff_C] at this
    exact hϖ.not_isUnit this
  intro f hf
  have hmem : f ∈ ⨅ i : ℕ, (Ideal.span {C ϖ} : Ideal (MvPolynomial (Fin s) k)) ^ i :=
    Ideal.mem_iInf.2 fun n => hpow n f hf
  have h0 := Ideal.iInf_pow_eq_bot_of_isDomain _ hne
  rw [h0] at hmem
  exact hmem

theorem exists_noetherNormalization_specialFiber {k A : Type*} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k]
    [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {ϖ : k} (hϖ : Irreducible ϖ)
    (hϖA : algebraMap k A ϖ ≠ 0) (hJ : Ideal.span {algebraMap k A ϖ} ≠ ⊤) :
    ∃ s : ℕ, ∃ φ : MvPolynomial (Fin s) k →ₐ[k] A, Function.Injective φ ∧
      ((Ideal.Quotient.mk (Ideal.span {algebraMap k A ϖ})).comp φ.toRingHom).Finite := by
  classical
  set J := Ideal.span {algebraMap k A ϖ}
  let κ := k ⧸ maximalIdeal k
  letI : Field κ := Ideal.Quotient.field _
  have hmax : maximalIdeal k = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  let ψ : κ →+* A ⧸ J := Ideal.Quotient.lift (maximalIdeal k)
    ((Ideal.Quotient.mk J).comp (algebraMap k A)) (by
      intro a ha
      rw [hmax, Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      simp only [RingHom.comp_apply, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul])
  letI : Algebra κ (A ⧸ J) := ψ.toAlgebra
  have : IsScalarTower k κ (A ⧸ J) := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have : Algebra.FiniteType κ (A ⧸ J) := by
    have : Algebra.FiniteType k (A ⧸ J) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J)
        (Ideal.Quotient.mkₐ_surjective k J)
    exact Algebra.FiniteType.of_restrictScalars_finiteType k κ (A ⧸ J)
  have : Nontrivial (A ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  obtain ⟨s, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg κ (A ⧸ J)
  choose y hy using fun i : Fin s => Ideal.Quotient.mk_surjective (I := J) (g (X i))
  let φ : MvPolynomial (Fin s) k →ₐ[k] A := aeval y
  have hcomm : (Ideal.Quotient.mk J).comp φ.toRingHom =
      g.toRingHom.comp (MvPolynomial.map (Ideal.Quotient.mk (maximalIdeal k))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      show Ideal.Quotient.mk J (φ (C c)) = g (MvPolynomial.map _ (C c))
      rw [MvPolynomial.map_C, MvPolynomial.algHom_C]
      have : (C (Ideal.Quotient.mk _ c) : MvPolynomial (Fin s) κ) =
          algebraMap κ _ (Ideal.Quotient.mk (maximalIdeal k) c) := rfl
      rw [this, g.commutes]
      rfl
    · intro i
      show Ideal.Quotient.mk J (φ (X i)) = g (MvPolynomial.map _ (X i))
      rw [MvPolynomial.map_X, ← hy i]
      simp [φ]
  refine ⟨s, φ, injective_of_ker_le_span_uniformizer hϖ hϖA φ ?_, ?_⟩
  · intro f hf
    have h1 : g (MvPolynomial.map (Ideal.Quotient.mk (maximalIdeal k)) f) = 0 := by
      have := RingHom.congr_fun hcomm f
      simp only [RingHom.comp_apply] at this
      show g.toRingHom _ = 0
      rw [← this]
      show Ideal.Quotient.mk J (φ f) = 0
      rw [hf, map_zero]
    have h2 : MvPolynomial.map (Ideal.Quotient.mk (maximalIdeal k)) f = 0 := by
      rw [← map_zero g] at h1
      exact ginj h1
    have h3 : f ∈ RingHom.ker
        (MvPolynomial.map (Ideal.Quotient.mk (maximalIdeal k)) :
          MvPolynomial (Fin s) k →+* _) := h2
    rw [MvPolynomial.ker_map, Ideal.mk_ker, hmax, Ideal.map_span, Set.image_singleton] at h3
    exact h3
  · rw [hcomm]
    exact RingHom.Finite.comp gfin (RingHom.Finite.of_surjective _
      (MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective))

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
