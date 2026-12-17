import Desingularization.FunctorialResolution.Ingredients.LocalTowerProperties
import Desingularization.FunctorialResolution.ConductorPowers.PulledBackIdeals
import Desingularization.FunctorialResolution.NormalizationExistence.SectionsOfNormalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.NormalizationConductor

open Desingularization.FunctorialResolution.ConductorPowers

theorem exists_sections_equiv_integralClosure {S N : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (ν : N ⟶ S)
    (hν : Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (U : S.affineOpens) :
    ∃ φ : Γ(N, ν ⁻¹ᵁ U.1) ≃+* integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)),
      (∀ x, φ ((ν.app U.1).hom x) = algebraMap _ _ x) ∧
      Module.Finite Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  obtain ⟨hfin, hnorm, U₀, hdense, hiso, hdense'⟩ := hν
  obtain ⟨e⟩ := Desingularization.FunctorialResolution.NormalizationExistence.normalization_sections_of_isFinite
    ν hnorm U₀ hdense hdense' U
  letI : Algebra Γ(S, U.1) Γ(N, ν ⁻¹ᵁ U.1) := (ν.app U.1).hom.toAlgebra
  refine ⟨e.toRingEquiv, fun x => e.commutes x, ?_⟩
  haveI : Module.Finite Γ(S, U.1) Γ(N, ν ⁻¹ᵁ U.1) := ν.finite_app U.1 U.2
  exact Module.Finite.equiv e.toLinearEquiv

theorem exists_pow_isPulledBackOver_of_isNormalization {S N : Scheme.{u}} [IsNoetherian S] [IsReduced S] (ν : N ⟶ S)
    [IsAffineHom ν] (hν : Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (I₀ : S.IdealSheafData)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support)
    (U : S.affineOpens) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, IsPulledBackOver ν ((I₀.comap ν) ^ s) U := by
  obtain ⟨φ, hφ, hfin⟩ := exists_sections_equiv_integralClosure ν hν U
  have hloc : ∀ p : Ideal Γ(S, U.1), p.IsPrime → ¬ I₀.ideal U ≤ p →
      ∀ b : integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1)), ∃ t ∉ p, ∃ a : Γ(S, U.1),
        t • b = algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) a := by
    intro p hp hIp b
    let y : PrimeSpectrum Γ(S, U.1) := ⟨p, hp⟩
    have hyU : U.2.fromSpec y ∈ U.1 := by
      have hr := Set.mem_range_self (f := U.2.fromSpec) y
      rwa [U.2.range_fromSpec] at hr
    have hx : U.2.fromSpec y ∉ I₀.support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem hyU]
      intro h
      have hz : y ∈ PrimeSpectrum.zeroLocus (I₀.ideal U : Set Γ(S, U.1)) := by
        rw [← U.2.fromSpec_preimage_zeroLocus]
        exact h
      exact hIp ((PrimeSpectrum.mem_zeroLocus _ _).1 hz)
    have hn : IsDomain (S.presheaf.stalk (U.2.fromSpec y)) ∧
        IsIntegrallyClosed (S.presheaf.stalk (U.2.fromSpec y)) := by
      by_contra h
      exact hx (hnn _ h)
    obtain ⟨h1, h2⟩ := hn
    letI := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨U.2.fromSpec y, hyU⟩
    haveI : IsLocalization.AtPrime (S.presheaf.stalk (U.2.fromSpec y)) p :=
      U.2.isLocalization_stalk' y hyU
    exact ConductorPowers.exists_smul_mem_of_isIntegrallyClosed
      (L := S.presheaf.stalk (U.2.fromSpec y)) p b
  haveI : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨s₀, hs₀⟩ := ConductorPowers.exists_pow_le_conductor (I₀.ideal U) hloc
  refine ⟨s₀, fun s hs => ?_⟩
  intro y hy
  have hy0 : y ∈ ((I₀.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩) ^ s₀ :=
    Ideal.pow_le_pow_right hs hy
  rw [ConductorPowers.comap_ideal_preimage_eq_map] at hy0
  have hmap : ((I₀.ideal U).map (ν.app U.1).hom ^ s₀).map (φ : Γ(N, ν ⁻¹ᵁ U.1) →+*
      integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) =
      ((I₀.ideal U).map (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))))) ^ s₀ := by
    rw [Ideal.map_pow, Ideal.map_map]
    congr 2
    exact RingHom.ext hφ
  have hφy : φ y ∈ ((I₀.ideal U).map
      (algebraMap Γ(S, U.1) (integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))))) ^ s₀ := by
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ hy0
  obtain ⟨x, hx⟩ := hs₀ _ hφy
  exact ⟨x, φ.injective (by rw [hφ, hx])⟩

theorem exists_pow_isPulledBackOver_all {S N : Scheme.{u}} [IsNoetherian S] [IsReduced S] (ν : N ⟶ S)
    [IsAffineHom ν] (hν : Desingularization.FunctorialResolution.Ingredients.IsNormalization ν) (I₀ : S.IdealSheafData)
    (hnn : ∀ x : S, ¬ (IsDomain (S.presheaf.stalk x) ∧ IsIntegrallyClosed (S.presheaf.stalk x)) →
      x ∈ I₀.support) :
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∀ U : S.affineOpens, IsPulledBackOver ν ((I₀.comap ν) ^ s) U := by
  choose f hf using fun U : S.affineOpens =>
    exists_pow_isPulledBackOver_of_isNormalization ν hν I₀ hnn U
  have hcov : (Set.univ : Set S) ⊆ ⋃ U : S.affineOpens, ((U.1 : S.Opens) : Set S) := by
    intro x _
    have hx : x ∈ (⨆ i : S.affineOpens, (i : S.Opens)) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : S.affineOpens => ((U.1 : S.Opens) : Set S)) (fun U => U.1.isOpen) hcov
  refine ⟨t.sup f, fun s hs U => ConductorPowers.isPulledBackOver_of_local ν _ U fun x _ => ?_⟩
  obtain ⟨V, hVt, hxV⟩ : ∃ V ∈ t, x ∈ V.1 := by
    simpa using ht (Set.mem_univ x)
  exact ⟨V, hxV, hf V s ((Finset.le_sup hVt).trans hs)⟩

theorem isPulledBackOver_mono {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] {P Q : N.IdealSheafData}
    (h : P ≤ Q) (U : S.affineOpens) (hQ : IsPulledBackOver ν Q U) : IsPulledBackOver ν P U := by
  intro y hy
  exact hQ y (h _ hy)

theorem comap_map_of_isPulledBackOver {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (P : N.IdealSheafData)
    (H : ∀ U : S.affineOpens, IsPulledBackOver ν P U) : (P.map ν).comap ν = P := by
  refine le_antisymm ((Scheme.IdealSheafData.map_gc ν).l_u_le P) ?_
  refine Scheme.IdealSheafData.le_of_iSup_eq_top
    (fun U : S.affineOpens => (⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ : N.affineOpens)) ?_ fun U => ?_
  · refine eq_top_iff.2 fun x _ => ?_
    have hx : ν x ∈ (⨆ i : S.affineOpens, (i : S.Opens)) := by
      rw [iSup_affineOpens_eq_top]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
  · intro y hy
    rw [ConductorPowers.comap_ideal_preimage_eq_map, Scheme.IdealSheafData.ideal_map_of_isAffineHom]
    obtain ⟨x, rfl⟩ := H U y hy
    exact Ideal.mem_map_of_mem _ hy

end Desingularization.FunctorialResolution.NormalizationConductor

namespace Desingularization.FunctorialResolution

open Desingularization.FunctorialResolution.NormalizationConductor

theorem conductor_of_normalization : Desingularization.FunctorialResolution.Ingredients.NormalizationPushPullPowMul.{u} := by
  intro S N _ _ ν I₀ hν hnn
  haveI : IsFinite ν := hν.1
  obtain ⟨s₀, hs₀⟩ := NormalizationConductor.exists_pow_isPulledBackOver_all ν hν I₀ hnn
  exact ⟨s₀, fun s hs M => NormalizationConductor.comap_map_of_isPulledBackOver ν _ fun U =>
    NormalizationConductor.isPulledBackOver_mono ν
      (Scheme.IdealSheafData.le_def.2 fun V => by
        rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
        exact Ideal.mul_le.2 fun a ha b _ => Ideal.mul_mem_right b _ ha) U (hs₀ s hs U)⟩

end Desingularization.FunctorialResolution
