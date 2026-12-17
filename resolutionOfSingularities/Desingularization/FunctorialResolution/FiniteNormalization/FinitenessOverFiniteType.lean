import Mathlib
import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.FiniteNormalization

open scoped nonZeroDivisors

theorem finite_integralClosure_of_isDomain (k B : Type u) [Field k] [PerfectField k] [CommRing B] [IsDomain B] [Algebra k B]
    [Algebra.FiniteType k B] : Module.Finite B (integralClosure B (FractionRing B)) := by
  set K := FractionRing B
  let f : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  set A : Subalgebra k K := f.range with hA
  let φ : B →ₐ[k] A := f.rangeRestrict
  let _ : Algebra B A := φ.toRingHom.toAlgebra
  have hφ : Function.Surjective (algebraMap B A) := f.rangeRestrict_surjective
  have : IsScalarTower B A K := IsScalarTower.of_algebraMap_eq (fun b => rfl)
  have : Algebra.IsIntegral B A := ⟨fun a => by
    obtain ⟨b, rfl⟩ := hφ a
    exact isIntegral_algebraMap⟩
  have hfg : A.FG := by
    rw [hA, ← Algebra.map_top]
    exact (Algebra.FiniteType.out).map f
  have hspan : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    refine ⟨algebraMap B K a, ⟨a, rfl⟩, algebraMap B K b, ⟨b, rfl⟩, ?_, rfl⟩
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨Y, hY, hYspan⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.exists_finset_span_integralClosure_of_fg hfg hspan
  have hiff : ∀ x : K, IsIntegral B x ↔ IsIntegral A x := fun x =>
    ⟨fun h => h.tower_top, fun h => isIntegral_trans x h⟩
  have heq : Subalgebra.toSubmodule (integralClosure B K) = Submodule.span B (Y : Set K) := by
    apply le_antisymm
    · intro x hx
      rw [← Submodule.restrictScalars_span B A hφ]
      exact hYspan x ((hiff x).1 hx)
    · rw [Submodule.span_le]
      intro y hy
      exact (hiff y).2 (hY y hy)
  have hfin : (Subalgebra.toSubmodule (integralClosure B K)).FG := by
    rw [heq]
    exact Submodule.fg_span Y.finite_toSet
  exact Module.Finite.iff_fg.mpr hfin

theorem isPrime_of_mem_minimalPrimes {A : Type*} [CommRing A] (P : minimalPrimes A) :
    (P : Ideal A).IsPrime := by
  exact P.2.isPrime

attribute [local instance] isPrime_of_mem_minimalPrimes

theorem finite_integralClosure_of_finiteType : Desingularization.FunctorialResolution.Ingredients.NormalizationFinite.{u} := by
  intro k _ _ A _ _ _ _
  have hnoeth : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hfinP : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  set Q := FractionRing A
  
  have hunit : ∀ P : minimalPrimes A, ∀ s : A⁰,
      IsUnit (algebraMap A (FractionRing (A ⧸ (P : Ideal A))) s) := by
    intro P s
    have hs : (s : A) ∉ (P : Ideal A) := fun h =>
      Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes P.2) h s.2
    rw [IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)), isUnit_iff_ne_zero]
    intro h0
    apply hs
    rw [IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact h0
  let ψ : ∀ P : minimalPrimes A, Q →+* FractionRing (A ⧸ (P : Ideal A)) := fun P =>
    IsLocalization.lift (M := A⁰) (hunit P)
  have hψ : ∀ P : minimalPrimes A, ∀ a : A, ψ P (algebraMap A Q a) =
      algebraMap A (FractionRing (A ⧸ (P : Ideal A))) a := fun P a =>
    IsLocalization.lift_eq (M := A⁰) (hunit P) a
  let N : ∀ P : minimalPrimes A, Submodule A (FractionRing (A ⧸ (P : Ideal A))) := fun P =>
    (Subalgebra.toSubmodule (integralClosure (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A))))).restrictScalars A
  have hNfin : ∀ P : minimalPrimes A, Module.Finite A (N P) := by
    intro P
    have hfin := finite_integralClosure_of_isDomain k (A ⧸ (P : Ideal A))
    have hfg : (Subalgebra.toSubmodule
        (integralClosure (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A))))).FG :=
      Module.Finite.iff_fg.mp hfin
    exact Module.Finite.iff_fg.mpr (Submodule.FG.restrictScalars_of_surjective hfg Ideal.Quotient.mk_surjective)
  have hcomp : ∀ P : minimalPrimes A,
      (algebraMap (A ⧸ (P : Ideal A)) (FractionRing (A ⧸ (P : Ideal A)))).comp (Ideal.Quotient.mk (P : Ideal A)) =
        (ψ P).comp (algebraMap A Q) := by
    intro P
    ext a
    simp only [RingHom.comp_apply, hψ, IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)),
      Ideal.Quotient.algebraMap_eq]
  have hmem : ∀ P : minimalPrimes A, ∀ c : integralClosure A Q, ψ P c ∈ N P := fun P c =>
    IsIntegral.map_of_comp_eq (Ideal.Quotient.mk (P : Ideal A)) (ψ P) (hcomp P) c.2
  let L : integralClosure A Q →ₗ[A] ∀ P : minimalPrimes A, N P :=
    { toFun := fun c P => ⟨ψ P c, hmem P c⟩
      map_add' := fun c d => by
        funext P
        ext
        simp
      map_smul' := fun a c => by
        funext P
        ext
        simp [Algebra.smul_def, hψ] }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hc' : ∀ P : minimalPrimes A, ψ P c = 0 := fun P =>
      congrArg Subtype.val (congrFun hc P)
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective A⁰ (c : Q)
    have hspec : (c : Q) * algebraMap A Q s = algebraMap A Q a := by
      rw [← hs]
      exact IsLocalization.mk'_spec Q a s
    have ha : a ∈ sInf (minimalPrimes A) := by
      rw [Submodule.mem_sInf]
      intro P hP
      have h := congrArg (ψ ⟨P, hP⟩) hspec
      rw [map_mul, hc', zero_mul, hψ, eq_comm, IsScalarTower.algebraMap_apply A (A ⧸ P),
        IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem] at h
      exact h
    have ha0 : a = 0 := by
      rw [minimalPrimes, Ideal.sInf_minimalPrimes] at ha
      obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
      exact IsNilpotent.eq_zero ⟨n, hn⟩
    have hs' : IsLocalization.mk' Q a s = (c : Q) := hs
    apply Subtype.ext
    rw [← hs', ha0, IsLocalization.mk'_zero]
    rfl
  exact Module.Finite.of_injective L hL

end Desingularization.FunctorialResolution.FiniteNormalization
