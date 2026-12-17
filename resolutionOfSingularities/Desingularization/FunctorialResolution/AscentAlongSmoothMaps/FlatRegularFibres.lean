import Desingularization.FunctorialResolution.FlatRegularParameters.RegularSystems
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.IntegralClosureSmoothBaseChange
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.RegularityUnderFlatMaps.ClosedFiberCriterion
import Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.ChartTransport
import Desingularization.FunctorialResolution.SmoothFiberRegularity.RadicalPrimeImages
namespace Desingularization.FunctorialResolution.AscentAlongSmoothMaps.FlatRegularFibres
universe u

section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.exists_flat_local_hom_regular_fiber {R S A₀ B₀ : Type u} [CommRing R] [CommRing S] [CommRing A₀] [CommRing B₀]
    [Algebra R S] [Algebra.Smooth R S] (p : Ideal R) [p.IsPrime] (Q : Ideal S) [Q.IsPrime]
    (hQp : Q.comap (algebraMap R S) = p) [Algebra R A₀] [IsLocalization.AtPrime A₀ p]
    [Algebra S B₀] [IsLocalization.AtPrime B₀ Q] [IsLocalRing A₀] [IsLocalRing B₀] :
    ∃ φ : A₀ →+* B₀, φ.comp (algebraMap R A₀) = (algebraMap S B₀).comp (algebraMap R S) ∧
      (IsNoetherianRing A₀ → IsNoetherianRing B₀) ∧ IsLocalHom φ ∧ φ.Flat ∧
      IsRegularLocalRing (B₀ ⧸ (maximalIdeal A₀).map φ) := by
  have hle : p.primeCompl ≤ Q.primeCompl.comap (algebraMap R S) := by
    intro x hx hxQ
    exact hx (hQp ▸ (show x ∈ Q.comap (algebraMap R S) from hxQ))
  let φ : A₀ →+* B₀ := IsLocalization.map B₀ (algebraMap R S) hle
  have hφ : φ.comp (algebraMap R A₀) = (algebraMap S B₀).comp (algebraMap R S) :=
    IsLocalization.map_comp hle
  letI : Algebra R B₀ := ((algebraMap S B₀).comp (algebraMap R S)).toAlgebra
  haveI : IsScalarTower R S B₀ := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra A₀ B₀ := φ.toAlgebra
  haveI : IsScalarTower R A₀ B₀ := IsScalarTower.of_algebraMap_eq' hφ.symm
  have hfl : Module.Flat A₀ B₀ := by
    haveI : Module.Flat S B₀ := IsLocalization.flat B₀ Q.primeCompl
    haveI : Module.Flat R B₀ := Module.Flat.trans R S B₀
    exact (Module.flat_iff_of_isLocalization A₀ p.primeCompl B₀).2 inferInstance
  refine ⟨φ, hφ, ?_, ?_, hfl, ?_⟩
  · intro hA
    haveI : Algebra.EssFiniteType S B₀ := Algebra.EssFiniteType.of_isLocalization B₀ Q.primeCompl
    haveI : Algebra.EssFiniteType R B₀ := Algebra.EssFiniteType.comp R S B₀
    haveI : Algebra.EssFiniteType A₀ B₀ := Algebra.EssFiniteType.of_comp R A₀ B₀
    exact Algebra.EssFiniteType.isNoetherianRing A₀ B₀
  · refine ⟨fun x hx => ?_⟩
    by_contra hnu
    have hxm : x ∈ maximalIdeal A₀ := (mem_maximalIdeal x).2 hnu
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p A₀] at hxm
    have h1 : Ideal.map φ (p.map (algebraMap R A₀)) ≤ maximalIdeal B₀ := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q B₀, Ideal.map_map, hφ, ← Ideal.map_map]
      exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 (le_of_eq hQp.symm))
    exact (mem_maximalIdeal _).1 (h1 (Ideal.mem_map_of_mem φ hxm)) hx
  · exact _root_.Desingularization.FunctorialResolution.SmoothFiberRegularity.isRegularLocalRing_closed_fiber p Q φ hφ _root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber hQp

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.isMonomialPosition_of_flat_regular_fiber {A B C₀ D₀ : Type u} [CommRing A] [CommRing B] [CommRing C₀] [CommRing D₀]
    [IsLocalRing C₀] [IsLocalRing D₀] [Algebra A C₀] [Algebra B D₀] (f : A →+* B) (φ : C₀ →+* D₀)
    (hφ : φ.comp (algebraMap A C₀) = (algebraMap B D₀).comp f)
    (hN : IsNoetherianRing C₀ → IsNoetherianRing D₀) (hl : IsLocalHom φ) (hfl : φ.Flat)
    (hF : IsRegularLocalRing (D₀ ⧸ (maximalIdeal C₀).map φ))
    {r : ℕ} (𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (hG : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := C₀) 𝔞 𝔡 d) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := D₀) (𝔞.map f) (fun D => (𝔡 D).map f) d := by
  obtain ⟨hreg, a, l, m, z, ha, hl', hz, hdim, σ, hσ, has⟩ := hG
  haveI := hreg
  haveI : IsNoetherianRing D₀ := hN inferInstance
  letI : Algebra C₀ D₀ := φ.toAlgebra
  haveI : IsLocalHom (algebraMap C₀ D₀) := hl
  haveI : Module.Flat C₀ D₀ := hfl
  have hmap : ∀ J : Ideal A, (J.map f).map (algebraMap B D₀) = (J.map (algebraMap A C₀)).map φ := by
    intro J; rw [Ideal.map_map, Ideal.map_map, hφ]
  have hregD : IsRegularLocalRing D₀ := (_root_.Desingularization.FunctorialResolution.RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber C₀ D₀ hF).1 hreg
  obtain ⟨r', t, hspan, hdimD⟩ := _root_.Desingularization.FunctorialResolution.FlatRegularParameters.exists_regular_system_of_flat_regular_fiber hF z hz hdim
  refine ⟨hregD, φ a, fun D => φ (l D), m + r', Fin.append (fun i => φ (z i)) t, ?_, ?_, hspan, hdimD, ?_⟩
  · rw [hmap, ha, Ideal.map_span, Set.image_singleton]
  · intro D
    rw [hmap, hl' D, Ideal.map_span, Set.image_singleton, map_mul, map_pow]
  · refine ⟨fun D => Fin.castAdd r' (σ ⟨D.1, fun hu => D.2 (hu.map φ)⟩), ?_, ?_⟩
    · intro D₁ D₂ h
      have h2 := hσ (Fin.castAdd_injective _ _ h)
      have h3 : D₁.1 = D₂.1 := Subtype.mk.inj h2
      exact Subtype.ext h3
    · intro D
      rw [Fin.append_left]
      exact (has ⟨D.1, fun hu => D.2 (hu.map φ)⟩).map φ

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.principal_map_of_flat {A B C₀ D₀ : Type u} [CommRing A] [CommRing B] [CommRing C₀] [CommRing D₀]
    [Algebra A C₀] [Algebra B D₀] (f : A →+* B) (φ : C₀ →+* D₀)
    (hφ : φ.comp (algebraMap A C₀) = (algebraMap B D₀).comp f) (hfl : φ.Flat) (J : Ideal A)
    (h : ∃ g ∈ nonZeroDivisors C₀, J.map (algebraMap A C₀) = Ideal.span {g}) :
    ∃ g ∈ nonZeroDivisors D₀, (J.map f).map (algebraMap B D₀) = Ideal.span {g} := by
  obtain ⟨g, hg, hJ⟩ := h
  letI : Algebra C₀ D₀ := φ.toAlgebra
  haveI : Module.Flat C₀ D₀ := hfl
  refine ⟨φ g, _root_.Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.algebraMap_mem_nonZeroDivisors_of_flat hg, ?_⟩
  rw [Ideal.map_map, ← hφ, ← Ideal.map_map, hJ, Ideal.map_span, Set.image_singleton]

theorem _root_.Desingularization.FunctorialResolution.AscentAlongSmoothMaps.map_subset_integralClosure_of_smooth {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsNoetherianRing A]
    [Algebra.Smooth A B] (I J : Ideal A) (h : (I : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) :
    ((I.map (algebraMap A B) : Ideal B) : Set B) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (J.map (algebraMap A B)) := by
  intro x hx
  have h1 : x ∈ Ideal.span (algebraMap A B '' _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) :=
    Ideal.span_mono (Set.image_mono h) hx
  have h3 : x ∈ ((Ideal.span (algebraMap A B '' _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet J) : Ideal B) : Set B) := h1
  rw [_root_.Desingularization.FunctorialResolution.integral_closure_ideal_smooth_base_change A B J] at h3
  exact h3

end

end Desingularization.FunctorialResolution.AscentAlongSmoothMaps.FlatRegularFibres
