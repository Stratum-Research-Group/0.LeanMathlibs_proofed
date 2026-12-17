import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.RegularSystemMvPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorSurjectivity
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.PrincipalSncIffRegularMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

theorem isRegularLocalRing_and_isPartOfRegularSystemOfParameters {T : Type u} [CommRing T] [IsLocalRing T] [IsNoetherianRing T] {s : ℕ} (x : Fin s → T)
    (hx : ExtendsToRegularSystem x) : IsRegularLocalRing T ∧ IsPartOfRegularSystemOfParameters x := by
  obtain ⟨c, y, hspan, hdim⟩ := hx
  have hreg : IsRegularLocalRing T := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hdim, ← hspan]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := T) (Set.finite_range (Fin.append x y))
    have h2 : (Set.range (Fin.append x y)).ncard ≤ s + c := by
      rw [← Set.image_univ]
      refine (Set.ncard_image_le Set.finite_univ).trans ?_
      simp [Set.ncard_univ]
    exact_mod_cast h1.trans h2
  refine ⟨hreg, ?_⟩
  have hz : ∀ i, Fin.append x y i ∈ maximalIdeal T := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hlin := Desingularization.LogResolution.ExistenceOfResolution.StrictNormalCrossings.RegularSystemOfParameters.linearIndependent_toCotangent_of_span_eq_maximalIdeal (Fin.append x y) hspan hdim hz
  have hxm : ∀ i, x i ∈ maximalIdeal T := fun i => by
    have := hz (Fin.castAdd c i); rwa [Fin.append_left] at this
  refine ⟨hxm, ?_⟩
  convert hlin.comp (Fin.castAdd c) (Fin.castAdd_injective _ _) using 1
  funext i
  exact congrArg _ (Subtype.ext (Fin.append_left x y i).symm)

section
variable {Λ K K₁ : Type u} [CommRing Λ] [Field K] [Field K₁] [Algebra Λ K] [Algebra K K₁] [Algebra Λ K₁]
  [IsScalarTower Λ K K₁] [FaithfulSMul Λ K₁] {M : ℕ}

theorem algebraMap_mem_adjoinCoords (R : Subalgebra Λ K) (w : Fin M → K₁) {a : K} (ha : a ∈ R) :
    algebraMap K K₁ a ∈ JouanolouTrick.adjoinCoords R w :=
  Algebra.subset_adjoin (Or.inl (JouanolouTrick.mem_mapToExtensionField.2 ⟨a, ha, rfl⟩))

theorem algebraMap_mem_localizationAt_adjoinCoords (R : Subalgebra Λ K) (w : Fin M → K₁) (P : Ideal (JouanolouTrick.adjoinCoords R w)) {a : K} (ha : a ∈ R) :
    algebraMap K K₁ a ∈ localizationAt (JouanolouTrick.adjoinCoords R w) P :=
  Algebra.subset_adjoin (Or.inl (algebraMap_mem_adjoinCoords R w ha))

theorem isNoetherianRing_and_extendsToRegularSystem_localizationAt (R : Subalgebra Λ K) [IsLocalRing R] [IsNoetherianRing R] (w : Fin M → K₁)
    (hw : AlgebraicIndependent K w) (P : Ideal (JouanolouTrick.adjoinCoords R w)) [hP : P.IsPrime]
    (hPm : ∀ (a : K) (ha : a ∈ R), (⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w ha⟩ : JouanolouTrick.adjoinCoords R w) ∈ P ↔
      (⟨a, ha⟩ : R) ∈ maximalIdeal R)
    [IsLocalRing (localizationAt (JouanolouTrick.adjoinCoords R w) P)] {s : ℕ} (x : Fin s → R) (hx : ExtendsToRegularSystem x) :
    IsNoetherianRing (localizationAt (JouanolouTrick.adjoinCoords R w) P) ∧
      ExtendsToRegularSystem (fun i => (⟨algebraMap K K₁ (x i), algebraMap_mem_localizationAt_adjoinCoords R w P (x i).2⟩ : localizationAt (JouanolouTrick.adjoinCoords R w) P)) := by
  let B := JouanolouTrick.adjoinCoords R w
  have hBR : B ≤ localizationAt B P := fun _ hb => Algebra.subset_adjoin (Or.inl hb)
  let _ : Algebra B (localizationAt B P) := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  have : IsLocalization.AtPrime (localizationAt B P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP hBR
  let E := JouanolouTrick.mvPolynomialEquivAdjoin R w hw
  let Q : Ideal (MvPolynomial (Fin M) R) := P.comap E
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  have hEC : ∀ a : R, E (MvPolynomial.C a) = ⟨algebraMap K K₁ a, algebraMap_mem_adjoinCoords R w a.2⟩ := fun a =>
    Subtype.ext (JouanolouTrick.evalCoords_C R w a)
  have hQ : Q.comap MvPolynomial.C = maximalIdeal R := by
    ext a
    show E (MvPolynomial.C a) ∈ P ↔ _
    rw [hEC]; exact hPm a a.2
  have hmv := extendsToRegularSystem_mvPolynomial_localization M (Localization.AtPrime Q) Q hQ x hx
  let φ := IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (localizationAt B P) E (E.map_primeCompl_comap_eq P)
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv _ E
  have : IsNoetherianRing (localizationAt B P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  refine ⟨inferInstance, ?_⟩
  have h2 := extendsToRegularSystem_map_of_bijective φ.toRingHom φ.bijective _ hmv
  convert h2 using 2 with i
  have h4 := IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.AtPrime Q) (Q := localizationAt B P)
    (j := E) (E.map_primeCompl_comap_eq P) (MvPolynomial.C (x i))
  refine Subtype.ext ?_
  show _ = ((φ (algebraMap _ (Localization.AtPrime Q) (MvPolynomial.C (x i))) : localizationAt B P) : K₁)
  rw [h4]
  show _ = ((E (MvPolynomial.C (x i)) : B) : K₁)
  rw [hEC]

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularSystemExtension
