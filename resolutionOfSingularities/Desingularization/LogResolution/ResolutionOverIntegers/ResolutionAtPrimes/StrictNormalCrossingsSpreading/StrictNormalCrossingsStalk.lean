import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.CotangentIndependenceNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.SmoothLocusRegularStalk
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

theorem exists_localizationAtPrime_ringEquiv_stalk {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    ∃ e : Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal ≃+* X.presheaf.stalk y,
      ∀ a : Γ(X, U), e (algebraMap _ _ a) = X.presheaf.germ U y hy a := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  refine ⟨(IsLocalization.algEquiv (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)).toRingEquiv,
    fun a => ?_⟩
  exact (IsLocalization.algEquiv (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
    (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (X.presheaf.stalk y)).commutes a

theorem germ_mem_maximalIdeal_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (a : Γ(X, U)) :
    X.presheaf.germ U y hy a ∈ maximalIdeal (X.presheaf.stalk y) ↔
      a ∈ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  rw [← he]
  have hs : Function.Surjective (e : Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal →+*
    X.presheaf.stalk y) := e.surjective
  exact (mem_maximalIdeal_iff_of_surjective _ hs _).symm.trans
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ _ _)

theorem isUnit_germ_iff_notMem_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    (a : Γ(X, U)) :
    IsUnit (X.presheaf.germ U y hy a) ↔ a ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← germ_mem_maximalIdeal_iff hU y hy, mem_maximalIdeal, mem_nonunits_iff, not_not]

theorem isRegularLocalRing_stalk_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U) :
    IsRegularLocalRing (X.presheaf.stalk y) ↔
      IsRegularLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) := by
  obtain ⟨e, -⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e.symm, fun _ => IsRegularLocalRing.of_ringEquiv e⟩

theorem linearIndependentCotangent_germ_iff {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (y : X) (hy : y ∈ U)
    {k : ℕ} (g : Fin k → Γ(X, U)) :
    LinearIndependentCotangent (fun i => X.presheaf.germ U y hy (g i)) ↔
      LinearIndependentCotangent (fun i => algebraMap _ (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) (g i)) := by
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk hU y hy
  constructor
  · intro h
    have := linearIndependentCotangent_map_ringEquiv e.symm _ h
    simpa [← he] using this
  · intro h
    have := linearIndependentCotangent_map_ringEquiv e _ h
    simpa [he] using this

theorem linearIndependentCotangent_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (x : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n x) : LinearIndependentCotangent x := by
  have hx : ∀ i, x i ∈ maximalIdeal R := fun i => h.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  refine (linearIndependent_toCotangent_iff x hx).mp ?_
  have hspan : Submodule.span R (Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact h.1
  have hspan' : Submodule.span (ResidueField R)
      ((maximalIdeal R).toCotangent '' Set.range fun i => (⟨x i, hx i⟩ : maximalIdeal R)) = ⊤ :=
    (CotangentSpace.span_image_eq_top_iff).mpr hspan
  rw [← Set.range_comp] at hspan'
  refine linearIndependent_of_top_le_span_of_card_eq_finrank hspan'.ge ?_
  have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
  rw [← h.2] at h1
  simp only [Fintype.card_fin]
  exact_mod_cast h1.symm

theorem linearIndependentCotangent_comp_injective {R : Type*} [CommRing R] [IsLocalRing R] {n k : ℕ} (x : Fin n → R)
    (h : LinearIndependentCotangent x) (ι : Fin k → Fin n) (hι : Function.Injective ι) : LinearIndependentCotangent (fun j => x (ι j)) := by
  have hx := h.1
  have := ((linearIndependent_toCotangent_iff x hx).mpr h).comp ι hι
  exact (linearIndependent_toCotangent_iff _ (fun j => hx (ι j))).mp this

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification

theorem isStrictNormalCrossingsDivisorAt_of_germ {X : Scheme.{u}} (D : X.IdealSheafData) (U : X.affineOpens) {n : ℕ}
    (f : Fin n → Γ(X, U.1)) (J : Finset (Fin n)) (hD : D.ideal U = Ideal.span {∏ i ∈ J, f i})
    (y : X) (hy : y ∈ U.1) (T : Finset (Fin n)) (hTJ : T ⊆ J)
    (hunits : ∀ i ∈ J, i ∉ T → f i ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal)
    (hreg : IsRegularLocalRing (X.presheaf.stalk y))
    (hind : LinearIndependentCotangent (fun j : Fin T.card => X.presheaf.germ U.1 y hy (f (T.equivFin.symm j)))) :
    IsStrictNormalCrossingsDivisorAt D y := by
  classical
  set P := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  obtain ⟨l, yv, hrs⟩ := exists_isRegularParameterSystem_append _ hind
  obtain ⟨e, he⟩ := exists_localizationAtPrime_ringEquiv_stalk U.2 y hy
  choose bt hbt using fun j => IsLocalization.mk'_surjective P.primeCompl (e.symm (yv j))
  have hgb : ∀ j, X.presheaf.germ U.1 y hy (bt j).1 =
      yv j * X.presheaf.germ U.1 y hy ((bt j).2 : Γ(X, U.1)) := by
    intro j
    rw [← he, ← he, ← e.apply_symm_apply (yv j), ← hbt j, ← map_mul, IsLocalization.mk'_spec]
  set u := ∏ i ∈ J.filter (· ∉ T), f i
  set σ : Γ(X, U.1) := (∏ j, ((bt j).2 : Γ(X, U.1))) * u
  have hσP : σ ∈ P.primeCompl := by
    refine Submonoid.mul_mem _ (Submonoid.prod_mem _ fun j _ => (bt j).2.2)
      (Submonoid.prod_mem _ fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    exact hunits i hi.1 hi.2
  have hyV : y ∈ X.basicOpen σ := by
    rw [Scheme.mem_basicOpen _ _ _ hy, isUnit_germ_iff_notMem_primeIdealOf U.2 y hy]
    exact hσP
  set ρ := (X.presheaf.map (homOfLE (X.basicOpen_le σ)).op).hom
  have hσu : IsUnit (ρ σ) := X.toRingedSpace.isUnit_res_basicOpen σ
  have htu : ∀ j, IsUnit (ρ ((bt j).2 : Γ(X, U.1))) := fun j =>
    isUnit_of_dvd_unit (map_dvd ρ (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) u)) hσu
  have huu : IsUnit (ρ u) := isUnit_of_dvd_unit (map_dvd ρ (dvd_mul_left u _)) hσu
  have hgerm : ∀ a : Γ(X, U.1), X.presheaf.germ (X.basicOpen σ) y hyV (ρ a) = X.presheaf.germ U.1 y hy a :=
    fun a => X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le σ)) y hyV a
  let hsec : Fin (T.card + l) → Γ(X, X.basicOpen σ) := Fin.append (fun j => ρ (f (T.equivFin.symm j)))
    (fun j => ρ (bt j).1 * (((htu j).unit⁻¹ : Γ(X, X.basicOpen σ)ˣ) : Γ(X, X.basicOpen σ)))
  have hrsop : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk y) (T.card + l)
      (fun i => X.presheaf.germ (X.basicOpen σ) y hyV (hsec i)) := by
    convert hrs using 1
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [hsec, Fin.append_left, hgerm]
    · simp only [hsec, Fin.append_right, map_mul, hgerm, hgb]
      have h1 : X.presheaf.germ (X.basicOpen σ) y hyV (ρ ((bt j).2 : Γ(X, U.1))) *
          X.presheaf.germ (X.basicOpen σ) y hyV
            (((htu j).unit⁻¹ : Γ(X, X.basicOpen σ)ˣ) : Γ(X, X.basicOpen σ)) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      rw [← hgerm, mul_assoc, h1, mul_one]
  have hV : (D.ideal (X.affineBasicOpen σ) : Ideal Γ(X, X.basicOpen σ)) = (D.ideal U).map ρ :=
    (D.map_ideal_basicOpen U σ).symm
  have hsplit : ∏ i ∈ J, f i = (∏ i ∈ T, f i) * u := by
    rw [← Finset.prod_filter_mul_prod_filter_not J (· ∈ T)]
    congr 2
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hTJ h, h⟩⟩
  have hprod : ∏ i ∈ Finset.univ.map (Fin.castAddEmb l), hsec i = ρ (∏ i ∈ T, f i) := by
    rw [Finset.prod_map]
    simp only [hsec, Fin.coe_castAddEmb, Fin.append_left, map_prod]
    rw [← Finset.prod_coe_sort T]
    exact Equiv.prod_comp T.equivFin.symm (fun i : T => ρ (f i))
  have hid : (D.ideal (X.affineBasicOpen σ) : Ideal Γ(X, X.basicOpen σ)) =
      Ideal.span {∏ i ∈ Finset.univ.map (Fin.castAddEmb l), hsec i} := by
    rw [hV, hD, Ideal.map_span, Set.image_singleton, hprod, hsplit, map_mul,
      Ideal.span_singleton_mul_right_unit huu]
  exact ⟨hreg, X.affineBasicOpen σ, hyV, T.card + l, hsec, Finset.univ.map (Fin.castAddEmb l), hrsop, hid⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus
