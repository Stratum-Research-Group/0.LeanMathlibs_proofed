import Desingularization.FunctorialResolution.FlatPullbackGenericPoints.TensorCharts
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FlatPullbackGenericPoints

section

variable {E D : Type u} [CommRing E] [CommRing D] [Algebra E D]

lemma comap_eq_of_mem_minimalPrimes_map [Module.Flat E D] (p : Ideal E) [p.IsPrime] (Q : Ideal D)
    (hQ : Q ∈ (p.map (algebraMap E D)).minimalPrimes) : Q.comap (algebraMap E D) = p := by
  have hQp : Q.IsPrime := hQ.1.1
  have hle : p ≤ Q.comap (algebraMap E D) := Ideal.map_le_iff_le_comap.mp hQ.1.2
  have : Q.LiesOver (Q.comap (algebraMap E D)) := ⟨rfl⟩
  obtain ⟨P, hPQ, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le Q hle
  have hPp : P.comap (algebraMap E D) = p := hPo.over.symm
  have hmap : p.map (algebraMap E D) ≤ P := Ideal.map_le_iff_le_comap.mpr hPp.ge
  have hQP : Q ≤ P := hQ.2 ⟨hP, hmap⟩ hPQ
  rw [le_antisymm hPQ hQP] at hPp
  exact hPp

end

variable {X X' : Scheme.{u}} (f : X' ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) {ξ : X} (hξU : ξ ∈ U)
  {V : X'.Opens} (hV : IsAffineOpen V) (hVU : V ≤ f ⁻¹ᵁ U)

include hVU in
lemma map_fromSpec (P : Spec Γ(X', V)) :
    f (hV.fromSpec P) = hU.fromSpec (Spec.map (f.appLE U V hVU) P) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, IsAffineOpen.SpecMap_appLE_fromSpec]

lemma fromSpec_eq_iff (A : Spec Γ(X, U)) :
    hU.fromSpec A = ξ ↔ A.asIdeal = (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal := by
  have e : hU.fromSpec A = ξ ↔ A = hU.primeIdealOf ⟨ξ, hξU⟩ := by
    constructor
    · intro h
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [h, hU.fromSpec_primeIdealOf]
    · rintro rfl
      exact hU.fromSpec_primeIdealOf ⟨ξ, hξU⟩
  rw [e]
  exact PrimeSpectrum.ext_iff

lemma generic_of_mem_minimalPrimes [Flat f] (Q : Ideal Γ(X', V)) [Q.IsPrime]
    (hQ : Q ∈ ((hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal.map (f.appLE U V hVU).hom).minimalPrimes) :
    f (hV.fromSpec (PrimeSpectrum.mk Q inferInstance)) = ξ ∧
      ∀ y : X', f y = ξ → y ⤳ hV.fromSpec (PrimeSpectrum.mk Q inferInstance) →
        y = hV.fromSpec (PrimeSpectrum.mk Q inferInstance) := by
  have hfl : (f.appLE U V hVU).hom.Flat := HasRingHomProperty.appLE @Flat f ‹_› ⟨U, hU⟩ ⟨V, hV⟩ hVU
  algebraize [(f.appLE U V hVU).hom]
  set p := (hU.primeIdealOf ⟨ξ, hξU⟩).asIdeal
  have hc : Q.comap (f.appLE U V hVU).hom = p := comap_eq_of_mem_minimalPrimes_map p Q hQ
  refine ⟨(map_fromSpec f hU hV hVU _).trans ((fromSpec_eq_iff hU hξU _).mpr hc), fun y hy hsp => ?_⟩
  have hyV : y ∈ Set.range hV.fromSpec := by
    rw [hV.range_fromSpec]
    refine hsp.mem_open V.isOpen ?_
    rw [← hV.range_fromSpec]; exact ⟨_, rfl⟩
  obtain ⟨Q0, rfl⟩ := hyV
  let Q' : PrimeSpectrum Γ(X', V) := Q0
  have hle : Q'.asIdeal ≤ Q :=
    (PrimeSpectrum.le_iff_specializes Q' ⟨Q, inferInstance⟩).mpr
      ((hV.fromSpec.isOpenEmbedding.toIsInducing.specializes_iff).mp hsp)
  have hc' : Q'.asIdeal.comap (f.appLE U V hVU).hom = p :=
    (fromSpec_eq_iff hU hξU _).mp ((map_fromSpec f hU hV hVU Q0).symm.trans hy)
  have hmap : p.map (f.appLE U V hVU).hom ≤ Q'.asIdeal := Ideal.map_le_iff_le_comap.mpr hc'.ge
  have hQQ' : Q ≤ Q'.asIdeal := hQ.2 ⟨Q'.2, hmap⟩ hle
  have : Q' = ⟨Q, inferInstance⟩ := PrimeSpectrum.ext (le_antisymm hle hQQ')
  exact congrArg hV.fromSpec this

end Desingularization.FunctorialResolution.FlatPullbackGenericPoints
