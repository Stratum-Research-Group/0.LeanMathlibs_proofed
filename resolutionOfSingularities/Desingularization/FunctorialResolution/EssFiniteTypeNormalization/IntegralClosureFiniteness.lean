import Mathlib
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.EssFiniteTypeNormalization

open scoped nonZeroDivisors

def EssFiniteType (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Prop :=
  ∃ C : Subalgebra k A, C.FG ∧ ∀ a : A, ∃ c ∈ C, ∃ u ∈ C, IsUnit u ∧ a * u = c

def unitsInSubalgebra {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (C : Subalgebra k A) : Submonoid C :=
  (IsUnit.submonoid A).comap (algebraMap C A)

theorem isLocalization_unitsInSubalgebra {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (C : Subalgebra k A)
    (hC : ∀ a : A, ∃ c ∈ C, ∃ u ∈ C, IsUnit u ∧ a * u = c) : IsLocalization (unitsInSubalgebra C) A := by
  refine ⟨?_, ?_, ?_⟩
  · intro y
    exact y.2
  · intro a
    obtain ⟨c, hc, u, hu, hunit, h⟩ := hC a
    exact ⟨(⟨c, hc⟩, ⟨⟨u, hu⟩, hunit⟩), h⟩
  · intro x y hxy
    exact ⟨1, by rw [Subtype.ext hxy]⟩

theorem isNoetherianRing_of_essFiniteType (k A : Type*) [Field k] [CommRing A] [Algebra k A] (h : EssFiniteType k A) : IsNoetherianRing A := by
  obtain ⟨C, hC, hCA⟩ := h
  have : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).mp hC
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  have := isLocalization_unitsInSubalgebra C hCA
  exact IsLocalization.isNoetherianRing (unitsInSubalgebra C) A inferInstance

theorem essFiniteType_quotient {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (h : EssFiniteType k A) (I : Ideal A) :
    EssFiniteType k (A ⧸ I) := by
  obtain ⟨C, hC, hCA⟩ := h
  refine ⟨C.map (Ideal.Quotient.mkₐ k I), hC.map _, ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc, u, hu, hunit, hac⟩ := hCA a
  refine ⟨Ideal.Quotient.mk I c, Subalgebra.mem_map.mpr ⟨c, hc, rfl⟩,
    Ideal.Quotient.mk I u, Subalgebra.mem_map.mpr ⟨u, hu, rfl⟩, hunit.map _, ?_⟩
  rw [← map_mul, hac]

theorem finite_integralClosure_of_isDomain (k B : Type u) [Field k] [PerfectField k] [CommRing B] [IsDomain B] [Algebra k B]
    (h : EssFiniteType k B) : Module.Finite B (integralClosure B (FractionRing B)) := by
  classical
  obtain ⟨C, hC, hCB⟩ := h
  have := isLocalization_unitsInSubalgebra C hCB
  let K := FractionRing B
  let e : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hinj : Function.Injective e := IsFractionRing.injective B K
  let A' : Subalgebra k K := C.map e
  let ε : C ≃ₐ[k] A' := Subalgebra.equivMapOfInjective C e hinj
  have hε : ∀ c : C, ((ε c : A') : K) = algebraMap B K (c : B) := fun c => rfl
  have hspan : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A' := by
    intro x
    obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    obtain ⟨c₁, hc₁, u₁, hu₁, hun₁, h₁⟩ := hCB b₁
    obtain ⟨c₂, hc₂, u₂, hu₂, hun₂, h₂⟩ := hCB b₂
    have hb₂0 : b₂ ≠ 0 := nonZeroDivisors.ne_zero hb₂
    have hc₂0 : c₂ ≠ 0 := by
      rw [← h₂]; exact mul_ne_zero hb₂0 hun₂.ne_zero
    refine ⟨e (c₁ * u₂), Subalgebra.mem_map.mpr ⟨c₁ * u₂, C.mul_mem hc₁ hu₂, rfl⟩,
      e (c₂ * u₁), Subalgebra.mem_map.mpr ⟨c₂ * u₁, C.mul_mem hc₂ hu₁, rfl⟩, ?_, ?_⟩
    · intro h0
      exact mul_ne_zero hc₂0 hun₁.ne_zero (hinj (h0.trans (map_zero e).symm))
    · have hK2 : algebraMap B K b₂ ≠ 0 := fun h0 => hb₂0 (IsFractionRing.injective B K (h0.trans (map_zero _).symm))
      have hK3 : e (c₂ * u₁) ≠ 0 := fun h0 => mul_ne_zero hc₂0 hun₁.ne_zero (hinj (h0.trans (map_zero e).symm))
      rw [div_eq_div_iff hK2 hK3]
      have hB : b₁ * (c₂ * u₁) = c₁ * u₂ * b₂ := by
        rw [← h₁, ← h₂]; ring
      show algebraMap B K b₁ * algebraMap B K (c₂ * u₁) = algebraMap B K (c₁ * u₂) * algebraMap B K b₂
      rw [← map_mul, ← map_mul, hB]
  obtain ⟨Y, hYint, hYspan⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.exists_finset_span_integralClosure_of_fg
      (hC.map e) hspan
  have hsq : (algebraMap A' K).comp ε.toRingHom = (RingHom.id K).comp (algebraMap C K) := by
    ext c; rfl
  have hsq' : (algebraMap C K).comp ε.symm.toRingHom = (RingHom.id K).comp (algebraMap A' K) := by
    ext a
    have := hε (ε.symm a)
    simp only [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have toA' : ∀ y : K, IsIntegral C y → IsIntegral A' y := fun y hy => by
    simpa using IsIntegral.map_of_comp_eq ε.toRingHom (RingHom.id K) hsq hy
  have toB : ∀ y : K, IsIntegral A' y → IsIntegral B y := fun y hy => by
    have : IsIntegral C y := by simpa using IsIntegral.map_of_comp_eq ε.symm.toRingHom (RingHom.id K) hsq' hy
    exact this.tower_top
  have hle : ∀ z, z ∈ Submodule.span A' (Y : Set K) → z ∈ Submodule.span B (Y : Set K) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul a z _ hz =>
      obtain ⟨c, hc, hca⟩ := Subalgebra.mem_map.mp a.2
      have : a • z = (c : B) • z := by
        rw [Subalgebra.smul_def, smul_eq_mul, Algebra.smul_def, ← hca]
        rfl
      rw [this]; exact Submodule.smul_mem _ _ hz
  have key : Subalgebra.toSubmodule (integralClosure B K) = Submodule.span B (Y : Set K) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (unitsInSubalgebra C) x hx
      have h₁ : m • x ∈ Submodule.span B (Y : Set K) := hle _ (hYspan _ (toA' _ hm))
      obtain ⟨u, hu⟩ : IsUnit ((m : C) : B) := m.2
      have h₂ : ((m : C) : B) • x ∈ Submodule.span B (Y : Set K) := by
        have : m • x = ((m : C) : B) • x := by
          rw [Submonoid.smul_def, Algebra.smul_def, Algebra.smul_def]
          rfl
        rw [← this]; exact h₁
      have h₃ := Submodule.smul_mem _ (↑u⁻¹ : B) h₂
      rwa [← hu, smul_smul, Units.inv_mul, one_smul] at h₃
    · rw [Submodule.span_le]
      intro y hy
      exact toB y (hYint y hy)
  have hfg : (Subalgebra.toSubmodule (integralClosure B K)).FG := by
    rw [key]; exact Submodule.fg_span Y.finite_toSet
  exact Module.Finite.iff_fg.mpr hfg

theorem isPrime_of_mem_minimalPrimes {A : Type*} [CommRing A] (P : minimalPrimes A) : (P : Ideal A).IsPrime := by
  exact Ideal.IsMinimalPrime.isPrime P.2

attribute [local instance] isPrime_of_mem_minimalPrimes

theorem finite_integralClosure_of_essFiniteType (k A : Type u) [Field k] [PerfectField k] [CommRing A] [IsReduced A] [Algebra k A]
    (hA : EssFiniteType k A) : Module.Finite A (integralClosure A (FractionRing A)) := by
  classical
  have := isNoetherianRing_of_essFiniteType k A hA
  haveI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  have hle : ∀ P : minimalPrimes A,
      nonZeroDivisors A ≤ (nonZeroDivisors (A ⧸ (P : Ideal A))).comap (Ideal.Quotient.mk (P : Ideal A)) := by
    intro P s hs
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    intro h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2) h0 hs
  let ψ : ∀ P : minimalPrimes A, FractionRing A →+* FractionRing (A ⧸ (P : Ideal A)) := fun P =>
    IsLocalization.map (FractionRing (A ⧸ (P : Ideal A))) (Ideal.Quotient.mk (P : Ideal A)) (hle P)
  have hψ : ∀ (P : minimalPrimes A) (a : A),
      ψ P (algebraMap A (FractionRing A) a) = algebraMap (A ⧸ (P : Ideal A)) _ (Ideal.Quotient.mk _ a) :=
    fun P a => IsLocalization.map_eq _ _
  have hsq : ∀ P : minimalPrimes A, (algebraMap (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))).comp
      (Ideal.Quotient.mk (P : Ideal A)) = (ψ P).comp (algebraMap A (FractionRing A)) := by
    intro P; ext a; exact (hψ P a).symm
  let F : integralClosure A (FractionRing A) →ₗ[A]
      ((P : minimalPrimes A) → integralClosure (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))) :=
    { toFun := fun x P => ⟨ψ P x, IsIntegral.map_of_comp_eq _ (ψ P) (hsq P) x.2⟩
      map_add' := fun x y => by
        funext P; apply Subtype.ext
        show ψ P ((x : FractionRing A) + y) = ψ P x + ψ P y
        rw [map_add]
      map_smul' := fun a x => by
        funext P; apply Subtype.ext
        show ψ P (a • (x : FractionRing A)) = a • ψ P x
        rw [Algebra.smul_def, map_mul, hψ, Algebra.smul_def,
          IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))]
        rfl }
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (x : FractionRing A)
    have hs' : IsLocalization.mk' (FractionRing A) a s = (x : FractionRing A) := hs
    have ha : a ∈ sInf (minimalPrimes A) := by
      rw [Ideal.mem_sInf]
      intro P hP
      have h0 : ψ ⟨P, hP⟩ x = 0 := congrArg Subtype.val (congrFun hx ⟨P, hP⟩)
      have h1 : ψ ⟨P, hP⟩ (algebraMap A (FractionRing A) a) = 0 := by
        rw [← IsLocalization.mk'_spec (FractionRing A) a s, hs', map_mul, h0, zero_mul]
      rw [hψ] at h1
      have h2 : Ideal.Quotient.mk P a = 0 :=
        IsFractionRing.injective (A ⧸ P) (FractionRing (A ⧸ P)) (h1.trans (map_zero _).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h2
    have ha' : a ∈ (⊥ : Ideal A).radical := by
      rw [← Ideal.sInf_minimalPrimes]; exact ha
    obtain ⟨n, hn⟩ := ha'
    have ha0 : a = 0 := IsNilpotent.eq_zero ⟨n, by simpa using hn⟩
    rw [← hs', ha0, IsLocalization.mk'_zero]
    simp
  haveI : ∀ P : minimalPrimes A,
      Module.Finite A (integralClosure (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))) := fun P => by
    have := finite_integralClosure_of_isDomain k (A ⧸ (P : Ideal A)) (essFiniteType_quotient hA _)
    exact Module.Finite.trans (A ⧸ (P : Ideal A)) _
  exact Module.Finite.of_injective F hF

theorem essFiniteType_of_finiteType_comp_localization {k B O A : Type*} [Field k] [CommRing B] [CommRing O] [CommRing A]
    (α : k →+* B) (β : B →+* O) (φ : O →+* A) (hα : α.FiniteType) (hφ : φ.FiniteType)
    (hβ : ∀ o : O, ∃ b s : B, IsUnit (β s) ∧ o * β s = β b) :
    @EssFiniteType k A _ _ ((φ.comp β).comp α).toAlgebra := by
  obtain ⟨m, gB, hgB, hgBC⟩ : ∃ (m : ℕ) (g : MvPolynomial (Fin m) k →+* B),
      Function.Surjective g ∧ ∀ r, g (MvPolynomial.C r) = α r := by
    letI := α.toAlgebra
    obtain ⟨m, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hα
    exact ⟨m, f.toRingHom, hf, fun r => f.commutes r⟩
  obtain ⟨n, gA, hgA, hgAC⟩ : ∃ (n : ℕ) (g : MvPolynomial (Fin n) O →+* A),
      Function.Surjective g ∧ ∀ o, g (MvPolynomial.C o) = φ o := by
    letI := φ.toAlgebra
    obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hφ
    exact ⟨n, f.toRingHom, hf, fun o => f.commutes o⟩
  letI : Algebra k A := ((φ.comp β).comp α).toAlgebra
  classical
  let t : Finset A := Finset.univ.image (fun i => φ (β (gB (MvPolynomial.X i)))) ∪
    Finset.univ.image (fun j => gA (MvPolynomial.X j))
  let C : Subalgebra k A := Algebra.adjoin k (t : Set A)
  have hB : ∀ b : B, φ (β b) ∈ C := by
    intro b
    obtain ⟨p, rfl⟩ := hgB b
    induction p using MvPolynomial.induction_on with
    | C r =>
      have h₁ : gB (MvPolynomial.C r) = α r := hgBC r
      rw [h₁]
      exact C.algebraMap_mem r
    | add p q hp hq =>
      rw [map_add, map_add, map_add]; exact C.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul]
      exact C.mul_mem hp (Algebra.subset_adjoin (by simp [t]))
  refine ⟨C, ⟨t, rfl⟩, ?_⟩
  intro a
  obtain ⟨p, rfl⟩ := hgA a
  induction p using MvPolynomial.induction_on with
  | C o =>
    obtain ⟨b, s, hs, hos⟩ := hβ o
    have h₁ : gA (MvPolynomial.C o) = φ o := hgAC o
    refine ⟨φ (β b), hB b, φ (β s), hB s, hs.map φ, ?_⟩
    rw [h₁, ← map_mul, hos]
  | add p q hp hq =>
    obtain ⟨c, hc, u, hu, hun, h⟩ := hp
    obtain ⟨c', hc', u', hu', hun', h'⟩ := hq
    refine ⟨c * u' + c' * u, C.add_mem (C.mul_mem hc hu') (C.mul_mem hc' hu), u * u', C.mul_mem hu hu',
      hun.mul hun', ?_⟩
    rw [map_add, ← h, ← h']; ring
  | mul_X p j hp =>
    obtain ⟨c, hc, u, hu, hun, h⟩ := hp
    refine ⟨c * gA (MvPolynomial.X j), C.mul_mem hc (Algebra.subset_adjoin (by simp [t])), u, hu, hun, ?_⟩
    rw [map_mul, ← h]; ring

end Desingularization.FunctorialResolution.EssFiniteTypeNormalization
