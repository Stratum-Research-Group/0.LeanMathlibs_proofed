import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionCondition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotientSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KrullDimensionUnderBirationalMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.comap_bot_le_of_le_atPrime {S L : Type*} [CommRing S] [CommRing L] [IsDomain L] [Algebra S L]
    (q : Ideal S) [q.IsPrime] [IsLocalization.AtPrime L q] (P : Ideal S) [hP : P.IsPrime]
    (hPq : P ≤ q) : (⊥ : Ideal L).comap (algebraMap S L) ≤ P := by
  intro x hx
  rw [Ideal.mem_comap, Ideal.mem_bot] at hx
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl L x).mp hx
  have hm0 : (m : S) * x ∈ P := by rw [hm]; exact P.zero_mem
  rcases hP.mem_or_mem hm0 with h | h
  · exact absurd (hPq h) m.2
  · exact h

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.krull_dim_le_of_birational : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionNonincreasingUnderBirationalMaps.{u} := by
  intro V W _ ν hν hdom D hD hiso w
  obtain ⟨U, hUa, hwU, -⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp V.isBasis_affineOpens)
    (show ν w ∈ (⊤ : V.Opens) from trivial)
  obtain ⟨U0, hU0a, hwU0, hU0le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp W.isBasis_affineOpens)
    (show w ∈ ν ⁻¹ᵁ U from hwU)
  have hUa' : IsAffineOpen U := hUa
  have hU0a' : IsAffineOpen U0 := hU0a
  have : IsNoetherianRing Γ(V, U) := IsLocallyNoetherian.component_noetherian ⟨U, hUa⟩
  set φ : Γ(V, U) →+* Γ(W, U0) := (ν.appLE U U0 hU0le).hom with hφ
  have hft : φ.FiniteType := Scheme.Hom.finiteType_appLE ν hUa' hU0a' hU0le
  have : IsNoetherianRing Γ(W, U0) := by
    let _ := φ.toAlgebra
    have : Algebra.FiniteType Γ(V, U) Γ(W, U0) := hft
    exact Algebra.FiniteType.isNoetherianRing Γ(V, U) Γ(W, U0)
  let algW : Algebra Γ(W, U0) (W.presheaf.stalk w) :=
    TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨w, hwU0⟩ : U0)
  set q := hU0a'.primeIdealOf ⟨w, hwU0⟩ with hq
  have hlocw : IsLocalization.AtPrime (W.presheaf.stalk w) q.asIdeal :=
    hU0a'.isLocalization_stalk ⟨w, hwU0⟩
  have : IsDomain (W.presheaf.stalk w) := hdom w
  set q0 : Ideal Γ(W, U0) := (⊥ : Ideal (W.presheaf.stalk w)).comap (algebraMap Γ(W, U0) _) with hq0
  have hq0p : q0.IsPrime := Ideal.comap_isPrime _ _
  have hall : ∀ P : Ideal Γ(W, U0), P.IsPrime → P ≤ q.asIdeal → q0 ≤ P :=
    fun P hP hPq => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.comap_bot_le_of_le_atPrime (L := W.presheaf.stalk w) q.asIdeal P hPq
  have hq0q : q0 ≤ q.asIdeal := hall _ q.2 le_rfl
  have hmin : q0 ∈ minimalPrimes Γ(W, U0) :=
    ⟨⟨hq0p, bot_le⟩, fun P hP hle => hall P hP.1 (hle.trans hq0q)⟩
  set η := hU0a'.fromSpec (⟨q0, hq0p⟩ : PrimeSpectrum Γ(W, U0)) with hη
  have hηU0 : η ∈ U0 := by
    have h : η ∈ Set.range hU0a'.fromSpec := ⟨_, rfl⟩
    rwa [hU0a'.range_fromSpec] at h
  have hηD : η ∈ D := by
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.mem_of_isOpen_of_dense_of_mem_minimalPrimes (hU0a'.fromSpec ⁻¹' (D : Set W))
      (D.isOpen.preimage hU0a'.fromSpec.continuous)
      (hD.preimage hU0a'.fromSpec.isOpenEmbedding.isOpenMap) ⟨q0, hq0p⟩ hmin
    exact this
  have hνη : ν η ∈ U := hU0le hηU0
  have hgerm : ∀ (x : W) (hx : x ∈ U0) (r : Γ(V, U)),
      ν.stalkMap x (V.presheaf.germ U (ν x) (show ν x ∈ U from hU0le hx) r) = W.presheaf.germ U0 x hx (φ r) := by
    intro x hx r
    rw [Scheme.Hom.germ_stalkMap_apply, hφ, Scheme.Hom.appLE, CommRingCat.comp_apply,
      TopCat.Presheaf.germ_res_apply]
  have hb : ∀ s : Γ(W, U0), ∃ a b : Γ(V, U), φ b ∉ q0 ∧ φ b * s - φ a ∈ q0 := by
    intro s
    let algη : Algebra Γ(W, U0) (W.presheaf.stalk η) :=
      TopCat.Presheaf.algebra_section_stalk W.presheaf (⟨η, hηU0⟩ : U0)
    have hlocη : IsLocalization.AtPrime (W.presheaf.stalk η) q0 :=
      hU0a'.isLocalization_stalk' ⟨q0, hq0p⟩ hηU0
    let algV : Algebra Γ(V, U) (V.presheaf.stalk (ν η)) :=
      TopCat.Presheaf.algebra_section_stalk V.presheaf (⟨ν η, hνη⟩ : U)
    have hlocV := hUa'.isLocalization_stalk ⟨ν η, hνη⟩
    have := hiso η hηD
    have hsurj : Function.Surjective (ν.stalkMap η) :=
      (ConcreteCategory.bijective_of_isIso (ν.stalkMap η)).2
    obtain ⟨y, hy⟩ := hsurj (W.presheaf.germ U0 η hηU0 s)
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (hUa'.primeIdealOf ⟨ν η, hνη⟩).asIdeal.primeCompl y
    refine ⟨a, b, ?_, ?_⟩
    · have hu : IsUnit (V.presheaf.germ U (ν η) hνη (b : Γ(V, U))) :=
        IsLocalization.map_units (M := (hUa'.primeIdealOf ⟨ν η, hνη⟩).asIdeal.primeCompl)
          (V.presheaf.stalk (ν η)) b
      have hu' := hu.map (ν.stalkMap η).hom
      rw [hgerm η hηU0] at hu'
      exact (IsLocalization.AtPrime.isUnit_to_map_iff (W.presheaf.stalk η) q0 (φ b)).mp hu'
    · have hspec := IsLocalization.mk'_spec (V.presheaf.stalk (ν η)) a b
      have h2 := congrArg (ν.stalkMap η).hom hspec
      rw [map_mul] at h2
      change ν.stalkMap η _ * ν.stalkMap η (V.presheaf.germ U (ν η) hνη b) =
        ν.stalkMap η (V.presheaf.germ U (ν η) hνη a) at h2
      rw [hy, hgerm η hηU0, hgerm η hηU0] at h2
      have h3 : algebraMap Γ(W, U0) (W.presheaf.stalk η) (φ b * s - φ a) = 0 := by
        change W.presheaf.germ U0 η hηU0 (φ b * s - φ a) = 0
        rw [map_sub, map_mul, mul_comm, h2, sub_self]
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q0.primeCompl _ _).mp h3
      have hm0 : (m : Γ(W, U0)) * (φ b * s - φ a) ∈ q0 := by rw [hm]; exact q0.zero_mem
      exact (hq0p.mem_or_mem hm0).resolve_left m.2
  have hmain := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.height_le_height_comap_of_birational_mod_prime φ hft q0 q.asIdeal hall hb
  have hcomap : q.asIdeal.comap φ = (hUa'.primeIdealOf ⟨ν w, hU0le hwU0⟩).asIdeal :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE (f := ν) U hUa' U0 hU0a' hU0le hwU0)
  let algVw : Algebra Γ(V, U) (V.presheaf.stalk (ν w)) :=
    TopCat.Presheaf.algebra_section_stalk V.presheaf (⟨ν w, hU0le hwU0⟩ : U)
  have hlocVw := hUa'.isLocalization_stalk ⟨ν w, hU0le hwU0⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height q.asIdeal (W.presheaf.stalk w),
    IsLocalization.AtPrime.ringKrullDim_eq_height (hUa'.primeIdealOf ⟨ν w, hU0le hwU0⟩).asIdeal
      (V.presheaf.stalk (ν w)), ← hcomap]
  exact_mod_cast hmain

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KrullDimensionUnderBirationalMaps
