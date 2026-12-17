import Mathlib
import Desingularization.Statements
import Together.FFinite.Statement
import Together.FFinite.Bridge
import Together.FFinite.Resolution

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.FFinite

open Desingularization

theorem resolutionOver_exists_regularSystemOfParameters (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : ∃ (n : ℕ) (x : Fin n → R), IsRegularSystemOfParameters R n x := by
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (IsLocalRing.maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨s.card, fun i => (s.equivFin.symm i : R), ?_, ?_⟩
  · have hr : Set.range (fun i => (s.equivFin.symm i : R)) = (s : Set R) := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩
        exact (s.equivFin.symm i).2
      · intro hy
        exact ⟨s.equivFin ⟨y, hy⟩, by simp⟩
    rw [hr]
    exact hspan
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal, hcard]

theorem resolutionOver_span_range_mul_units {R : Type u} [CommRing R] {n : ℕ} (x : Fin n → R)
    (v : Fin n → R) (hv : ∀ i, IsUnit (v i)) :
    Ideal.span (Set.range fun i => x i * v i) = Ideal.span (Set.range x) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨w, hw⟩ := hv i
    have : x i = x i * v i * ↑w⁻¹ := by
      rw [← hw, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem resolutionOver_idealAt_eq_top {X : Scheme.{u}} (J : X.IdealSheafData) (x : X)
    (hx : x ∉ J.support) : idealAt J x = ⊤ := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV, Scheme.mem_zeroLocus_iff]
    at hx
  push Not at hx
  obtain ⟨f, hf, hxf⟩ := hx
  have hu : IsUnit ((X.presheaf.germ V x hxV).hom f) := (X.mem_basicOpen f x hxV).1 hxf
  rw [eq_top_iff]
  calc (⊤ : Ideal (X.presheaf.stalk x))
      = Ideal.map (X.presheaf.germ V x hxV).hom (J.ideal ⟨V, hV⟩) :=
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hf) hu).symm
    _ ≤ idealAt J x := by
        unfold idealAt
        exact le_iSup₂_of_le (f := fun (U : X.affineOpens) (h : x ∈ U.1) =>
          Ideal.map (X.presheaf.germ U.1 x h).hom (J.ideal U)) ⟨V, hV⟩ hxV le_rfl

theorem resolutionOver_vanishingIdeal_ideal_eq_top {X : Scheme.{u}}
    (Z : TopologicalSpace.Closeds X) (V : X.affineOpens) (hV : (V.1 : Set X) ⊆ (Z : Set X)ᶜ) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal V = ⊤ := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  convert PrimeSpectrum.vanishingIdeal_empty (R := Γ(X, V.1))
  refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
  have hyV : V.2.fromSpec y ∈ (V.1 : Set X) := by
    rw [← V.2.range_fromSpec]
    exact ⟨y, rfl⟩
  exact hV hyV hy

theorem resolutionOver_isStrictNormalCrossingsAt_vanishingIdeal {X : Scheme.{u}}
    (Z : TopologicalSpace.Closeds X) (x : X) (hx : x ∉ (Z : Set X))
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) :
    IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal Z) x := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVZ⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx Z.2.isOpen_compl
  obtain ⟨n, z, hz⟩ := resolutionOver_exists_regularSystemOfParameters (X.presheaf.stalk x)
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hxV).hom.toAlgebra
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have hsurj := fun i => IsLocalization.surj (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (z i)
  choose a ha using hsurj
  have hunit : ∀ i, IsUnit (algebraMap Γ(X, V) (X.presheaf.stalk x) (a i).2) := fun i =>
    IsLocalization.map_units (X.presheaf.stalk x) (a i).2
  refine ⟨hreg, ⟨V, hV⟩, hxV, n, fun i => (a i).1, ∅, ⟨?_, hz.2⟩, ?_⟩
  · have hg : (fun i => (X.presheaf.germ V x hxV).hom (a i).1) =
        fun i => z i * algebraMap Γ(X, V) (X.presheaf.stalk x) (a i).2 := by
      funext i
      rw [ha i]
      rfl
    rw [hg, resolutionOver_span_range_mul_units z _ hunit]
    exact hz.1
  · rw [resolutionOver_vanishingIdeal_ideal_eq_top Z ⟨V, hV⟩ hVZ, Finset.prod_empty,
      Ideal.span_singleton_one]

theorem resolutionOver_isRegularLocalRing_of_isStrictNormalCrossingsAt {X : Scheme.{u}}
    (D : X.IdealSheafData) (x : X) (h : IsStrictNormalCrossingsAt D x) :
    IsRegularLocalRing (X.presheaf.stalk x) :=
  h.1

theorem resolutionOver_strictLogResolution_of_resolution {X : Scheme.{u}} (U : X.Opens)
    (hU : (U : Set X) = (singularLocus X)ᶜ) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X)
    (hJ : (J.support : Set X) ⊆ singularLocus X) (hb : IsBlowup π J) (hp : IsProper π)
    (hr : IsRegular W) (hi : IsIso (π ∣_ U))
    (hs : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
      ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩)) :
    ∃ (S : TopologicalSpace.Closeds X) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
      (S : Set X) = singularLocus X ∧ IsStrictLogResolution S J π := by
  have hcl : IsClosed (singularLocus X) := by
    rw [← compl_compl (singularLocus X), ← hU]
    exact U.isOpen.isClosed_compl
  have hUc : (U : Set X)ᶜ = singularLocus X := by rw [hU, compl_compl]
  let S : TopologicalSpace.Closeds X := ⟨singularLocus X, hcl⟩
  have hset : {x : X | IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal S) x} =
      (U : Set X) := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      rw [hU]
      exact fun hx => hx h.1
    · intro hx
      have hx' : x ∉ singularLocus X := by
        rw [hU] at hx
        exact hx
      refine resolutionOver_isStrictNormalCrossingsAt_vanishingIdeal S x hx' ?_
      by_contra hn
      exact hx' hn
  refine ⟨S, J, W, π, rfl, hJ, hb, hp, hr, ?_, ?_, U, hset.symm, hi⟩
  · have hS : (⟨π.base ⁻¹' (S : Set X), IsClosed.preimage π.base.hom.continuous S.2⟩ :
        TopologicalSpace.Closeds W) =
        ⟨π.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π.base.hom.continuous U.isOpen.isClosed_compl⟩ := by
      ext w
      simp only [TopologicalSpace.Closeds.coe_mk, Set.mem_preimage]
      rw [hUc]
      rfl
    rw [hS]
    exact hs
  · intro x hx
    have hxU : x ∈ (U : Set X) := by
      rw [← hset]
      exact hx
    have hxJ : x ∉ J.support := by
      intro h
      have h' := hJ h
      rw [hU] at hxU
      exact hxU h'
    exact ⟨1, one_mem _, by rw [resolutionOver_idealAt_eq_top J x hxJ, Ideal.span_singleton_one]⟩

theorem resolutionOver_isNoetherian {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType f] [QuasiCompact f] :
    IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem resolutionOverFFiniteRing_of_resolutionOfFFinite (h : ResolutionOfFFinite.{u}) :
    ResolutionOverFFiniteRing.{u} := by
  intro hRes R _ _ p _ _ hF X f _ _ _ _
  have : IsNoetherian X := resolutionOver_isNoetherian f
  obtain ⟨U, hU, -, J, W, π, hJ, hb, hp, hr, hi, hs⟩ :=
    h hRes X (fFiniteNoetherianOfLocallyOfFiniteType R p hF X f) ‹_›
  exact resolutionOver_strictLogResolution_of_resolution U hU J W π hJ hb hp hr hi hs

theorem resolutionOverFFiniteRing : ResolutionOverFFiniteRing.{u} :=
  resolutionOverFFiniteRing_of_resolutionOfFFinite resolutionOfFFinite

end Together.FFinite
