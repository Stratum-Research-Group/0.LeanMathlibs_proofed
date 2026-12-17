import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizationFinite
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.NoetherianLocalization
universe u

section

open scoped nonZeroDivisors

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] : Prop :=
  ∃ C : Subalgebra k A, C.FG ∧ ∀ a : A, ∃ c ∈ C, ∃ u ∈ C, IsUnit u ∧ a * u = c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.unitPreimage {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (C : Subalgebra k A) : Submonoid C :=
  (IsUnit.submonoid A).comap (algebraMap C A)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isLocalization_unitPreimage {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (C : Subalgebra k A)
    (hC : ∀ a : A, ∃ c ∈ C, ∃ u ∈ C, IsUnit u ∧ a * u = c) : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.unitPreimage C) A := by
  refine (isLocalization_iff (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.unitPreimage C) (S := A)).2 ⟨fun u => u.2, fun a => ?_, ?_⟩
  · obtain ⟨c, hc, u, hu, hu', h⟩ := hC a
    exact ⟨(⟨c, hc⟩, ⟨⟨u, hu⟩, hu'⟩), h⟩
  · intro x y h
    exact ⟨1, by simpa using Subtype.ext h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isNoetherianRing_of_essFiniteType (k A : Type*) [CommRing k] [IsNoetherianRing k] [CommRing A] [Algebra k A] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k A) :
    IsNoetherianRing A := by
  obtain ⟨C, hfg, hC⟩ := h
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isLocalization_unitPreimage C hC
  haveI : Algebra.FiniteType k C := (Subalgebra.fg_iff_finiteType C).1 hfg
  haveI : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  exact IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.unitPreimage C) A inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isEssentiallyFiniteType_quotient {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k A) (I : Ideal A) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k (A ⧸ I) := by
  obtain ⟨C, hfg, hC⟩ := h
  refine ⟨C.map (Ideal.Quotient.mkₐ k I), hfg.map _, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, hc, u, hu, hu', h⟩ := hC a
  subst h
  exact ⟨_, Subalgebra.mem_map.2 ⟨_, hc, rfl⟩, _, Subalgebra.mem_map.2 ⟨u, hu, rfl⟩,
    hu'.map (Ideal.Quotient.mkₐ k I), by simp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.finite_integralClosure_of_isDomain (k B : Type u) [CommRing k] [IsNoetherianRing k] (hNF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) [CommRing B] [IsDomain B]
    [Algebra k B] [FaithfulSMul k (FractionRing B)] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.IsEssentiallyFiniteType k B) :
    Module.Finite B (integralClosure B (FractionRing B)) := by
  classical
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isNoetherianRing_of_essFiniteType k B h
  obtain ⟨C, hfg, hC⟩ := h
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.isLocalization_unitPreimage C hC
  let K := FractionRing B
  let ρa : B →ₐ[k] K := IsScalarTower.toAlgHom k B K
  have hρ : ∀ x, ρa x = algebraMap B K x := fun _ => rfl
  have hρi : Function.Injective ρa := IsFractionRing.injective B K
  let D : Subalgebra k K := C.map ρa
  have hD : ∀ c ∈ C, ρa c ∈ D := fun c hc => Subalgebra.mem_map.2 ⟨c, hc, rfl⟩
  have hfrac : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField D := fun z => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) z
    obtain ⟨c, hc, u, hu, hu1, hau⟩ := hC a
    obtain ⟨c', hc', u', hu', hu'1, hbu⟩ := hC b
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hden : ρa (c' * u) ≠ 0 := by
      rw [map_ne_zero_iff _ hρi, ← hbu]
      exact mul_ne_zero (mul_ne_zero hb0 hu'1.ne_zero) hu1.ne_zero
    refine ⟨ρa (c * u'), hD _ (C.mul_mem hc hu'), ρa (c' * u), hD _ (C.mul_mem hc' hu), hden, ?_⟩
    have hbK : algebraMap B K b ≠ 0 := by rw [← hρ, map_ne_zero_iff _ hρi]; exact hb0
    rw [div_eq_div_iff hbK hden, ← hau, ← hbu]
    simp only [hρ, map_mul]
    ring
  obtain ⟨-, Y, hYf, hYe⟩ := hNF (hfg.map ρa) hfrac
  have hY : ∀ z : K, IsIntegral D z → z ∈ Submodule.span D Y := by
    intro z hz
    have h1 : z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization D : Set K) := Algebra.subset_adjoin hz
    rw [hYe] at h1
    exact h1
  let φ : C →+* D := (ρa.toRingHom.comp (algebraMap C B)).codRestrict D (fun c => hD c c.2)
  have hspan : ∀ x ∈ Submodule.span D Y, x ∈ Submodule.span B Y := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul d x _ hx =>
      obtain ⟨c, -, hcd⟩ := Subalgebra.mem_map.1 d.2
      have : d • x = (c : B) • x := by
        rw [Subalgebra.smul_def, Algebra.smul_def, ← hcd, hρ, Algebra.smul_def, Algebra.algebraMap_self,
          RingHom.id_apply]
      rw [this]
      exact Submodule.smul_mem _ _ hx
  have key : ∀ z : K, IsIntegral B z → z ∈ Submodule.span B Y := by
    intro z hz
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.unitPreimage C) z hz
    have hmD : IsIntegral D (m • z) :=
      IsIntegral.map_of_comp_eq φ (RingHom.id K) (by ext; rfl) hm
    have h1 := hspan _ (hY _ hmD)
    have hu : IsUnit ((m : C) : B) := m.2
    have hmz : m • z = ((m : C) : B) • z := rfl
    rw [hmz] at h1
    have h2 := Submodule.smul_mem _ (↑hu.unit⁻¹ : B) h1
    rwa [smul_smul, IsUnit.val_inv_mul, one_smul] at h2
  have hle : Subalgebra.toSubmodule (integralClosure B K) ≤ Submodule.span B Y :=
    fun z hz => key z hz
  haveI : Module.Finite B (Submodule.span B Y) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span hYf)
  have : Module.Finite B (Subalgebra.toSubmodule (integralClosure B K)) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.EssentiallyFiniteTypeNormalization.NoetherianLocalization
