import Desingularization.FunctorialResolution.SmoothLocus.FormallyEtale
universe u

namespace Desingularization.FunctorialResolution.SmoothLocus

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.SetupOverBase

theorem smoothNeighborhoodOfPrime : SmoothNeighborhoodOfPrime.{u} := by
  intro k _ _ A _ _ _ IS hIS
  classical
  have : IS.IsPrime := hIS
  let R := A ⧸ IS
  let K := FractionRing R
  have hFT : Algebra.FiniteType k R := inferInstance
  obtain ⟨S, hS⟩ := hFT.out
  let G : Set K := algebraMap R K '' (S : Set R)
  have hR : ∀ a : R, algebraMap R K a ∈ IntermediateField.adjoin k G := by
    intro a
    have ha : a ∈ Algebra.adjoin k (S : Set R) := by rw [hS]; exact Algebra.mem_top
    have hmap : algebraMap R K a ∈ (Algebra.adjoin k (S : Set R)).map (IsScalarTower.toAlgHom k R K) :=
      ⟨a, ha, rfl⟩
    rw [AlgHom.map_adjoin] at hmap
    exact IntermediateField.algebra_adjoin_le_adjoin k _ hmap
  have hG : IntermediateField.adjoin k G = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    exact div_mem (hR a) (hR b)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  obtain ⟨s, hsG, hsB, hsSep⟩ := exists_separatingTranscendenceBasis_subset (k := k) (K := K) G hG
  let d := s.card
  let v : Fin d → K := fun i => (s.equivFin.symm i : K)
  have hind : AlgebraicIndependent k v := hsB.1.comp _ s.equivFin.symm.injective
  have hrange : Set.range v = (s : Set K) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (s.equivFin.symm i).2
    · intro hx
      exact ⟨s.equivFin ⟨x, hx⟩, by simp [v]⟩
  have hv : ∀ i, ∃ a : A, algebraMap R K (Ideal.Quotient.mk IS a) = v i := by
    intro i
    obtain ⟨r, -, hr⟩ := hsG (s.equivFin.symm i).2
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact ⟨a, hr⟩
  choose t ht using hv
  let φ : MvPolynomial (Fin d) k →ₐ[k] R := MvPolynomial.aeval fun i => Ideal.Quotient.mk IS (t i)
  letI : Algebra (MvPolynomial (Fin d) k) R := φ.toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) R :=
    IsScalarTower.of_algebraMap_eq fun a => by
      simp [RingHom.algebraMap_toAlgebra, φ]
  have : Algebra.IsSeparable (IntermediateField.adjoin k (Set.range v)) K := by
    rw [hrange]; exact hsSep
  have hFE : Algebra.FormallyEtale (MvPolynomial (Fin d) k) K := by
    refine formallyEtale_of_separable v hind ?_
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) k) R K]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [RingHom.algebraMap_toAlgebra, φ, ← IsScalarTower.algebraMap_apply]
    · intro i
      simp [RingHom.algebraMap_toAlgebra, φ, ht]
  have : Algebra.FiniteType (MvPolynomial (Fin d) k) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType k (MvPolynomial (Fin d) k) R
  have : Algebra.FinitePresentation (MvPolynomial (Fin d) k) R :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let pt : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt : pt ∈ Algebra.etaleLocus (MvPolynomial (Fin d) k) R := by
    rw [Algebra.mem_etaleLocus_iff]
    show Algebra.FormallyEtale _ (Localization (⊥ : Ideal R).primeCompl)
    rw [Ideal.primeCompl_bot]
    exact hFE
  obtain ⟨_, ⟨f, rfl⟩, hfpt, hfsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpt Algebra.isOpen_etaleLocus
  have hEt : Algebra.Etale (MvPolynomial (Fin d) k) (Localization.Away f) :=
    Algebra.basicOpen_subset_etaleLocus_iff_etale.mp hfsub
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  have hg : g ∉ IS := by
    intro hgI
    apply (PrimeSpectrum.mem_basicOpen _ _).mp hfpt
    show Ideal.Quotient.mk IS g ∈ (⊥ : Ideal R)
    rw [Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hgI
  refine ⟨g, hg, d, t, ?_⟩
  intro B _ _ _ _ _
  let C := B ⧸ Ideal.map (algebraMap A B) IS
  letI : Algebra R C := (quotientBaseChangeMap (B := B) IS).toAlgebra
  have : IsLocalization.Away (Ideal.Quotient.mk IS g) C := quotient_isLocalization_away (B := B) g IS hIS hg
  let e : Localization.Away (Ideal.Quotient.mk IS g) ≃ₐ[R] C :=
    IsLocalization.algEquiv (Submonoid.powers (Ideal.Quotient.mk IS g)) _ _
  let ψ : MvPolynomial (Fin d) k →ₐ[k] C :=
    MvPolynomial.aeval fun i => Ideal.Quotient.mk (Ideal.map (algebraMap A B) IS) (algebraMap A B (t i))
  have hψ : (ψ : MvPolynomial (Fin d) k →+* C) =
      (e : Localization.Away (Ideal.Quotient.mk IS g) →+* C).comp
        (algebraMap (MvPolynomial (Fin d) k) (Localization.Away (Ideal.Quotient.mk IS g))) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin d) k) R]
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.commutes]
      show ψ (MvPolynomial.C a) = quotientBaseChangeMap (B := B) IS (φ (MvPolynomial.C a))
      simp only [ψ, φ, MvPolynomial.aeval_C]
      rw [← Ideal.Quotient.mk_algebraMap, ← Ideal.Quotient.mk_algebraMap, quotientBaseChangeMap_mk,
        ← IsScalarTower.algebraMap_apply]
    · intro i
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, AlgEquiv.commutes]
      show ψ (MvPolynomial.X i) = quotientBaseChangeMap (B := B) IS (φ (MvPolynomial.X i))
      simp only [ψ, φ, MvPolynomial.aeval_X, quotientBaseChangeMap_mk]
  have hψEt : (ψ : MvPolynomial (Fin d) k →+* C).Etale := by
    rw [hψ]
    exact RingHom.Etale.stableUnderComposition _ _ (RingHom.etale_algebraMap.mpr hEt)
      (RingHom.Etale.of_bijective e.bijective)
  refine ⟨?_, hψEt⟩
  rw [← RingHom.smooth_algebraMap]
  have hcomp : algebraMap k C = (ψ : MvPolynomial (Fin d) k →+* C).comp (algebraMap k (MvPolynomial (Fin d) k)) :=
    ψ.comp_algebraMap.symm
  rw [hcomp]
  rw [RingHom.Etale.eq_formallyUnramified_and_smooth] at hψEt
  exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr (by constructor <;> infer_instance)) hψEt.2

end Desingularization.FunctorialResolution.SmoothLocus
