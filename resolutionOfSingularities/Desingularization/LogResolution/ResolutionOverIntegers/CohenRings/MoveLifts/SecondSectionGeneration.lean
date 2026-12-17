import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

namespace SecondSectionGeneratesOfFirst

open MvPolynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r M E nB : ℕ} {X : Fin r → K} {T : K}

noncomputable def evalZero (Y : TranslatedCoordinateChart (k := k) r M E nB X T) : Localization.Away Y.h →+* Y.Esh :=
  IsLocalization.Away.lift Y.h (g := (MvPolynomial.constantCoeff : MvPolynomial (Fin nB) Y.Esh →+* Y.Esh))
    (by rw [Y.h0]; exact isUnit_one)

theorem evalZero_algebraMap (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (p : MvPolynomial (Fin nB) Y.Esh) :
    evalZero Y (algebraMap _ _ p) = MvPolynomial.constantCoeff p := by
  unfold evalZero; exact IsLocalization.Away.lift_eq _ _ _

theorem comp_translation_eq_firstSection (Y : TranslatedCoordinateChart (k := k) r M E nB X T) (hT0 : Y.TranslationAtZeroEqId) (hADD : Y.TranslationAdditive)
    (sb' : Localization.Away Y.h →+* Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)})
    (h1 : sb'.comp Y.baseMap = Y.secondSection)
    (h2 : ∀ c, sb' (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) =
      -Y.sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh))) :
    sb'.comp Y.tau = (Y.s : Y.Esh →+* _) := by
  have key := hADD (Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)}) Y.sb ((Y.s : Y.Esh →+* _).comp (evalZero Y)) sb'
    (by ext e; simp [evalZero_algebraMap, Y.sb_C]) h1 (by intro c; simp [evalZero_algebraMap, h2])
  have e0 : (evalZero Y).comp Y.tau = RingHom.id _ :=
    hT0 (evalZero Y) (by ext e; simp [evalZero_algebraMap]) (by intro c; simp [evalZero_algebraMap])
  rw [key, RingHom.comp_assoc, e0, RingHom.comp_id]

theorem map_algebraMap_mem_adjoin (Y : TranslatedCoordinateChart (k := k) r M E nB X T)
    (sb' : Localization.Away Y.h →+* Y.A ⧸ Ideal.span {(⟨T, Y.T_mem⟩ : Y.A)})
    (h1 : sb'.comp Y.baseMap = Y.secondSection)
    (h2 : ∀ c, sb' (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)) =
      -Y.sb (algebraMap _ _ (MvPolynomial.X c : MvPolynomial (Fin nB) Y.Esh)))
    (p : MvPolynomial (Fin nB) Y.Esh) :
    sb' (algebraMap _ _ p) ∈ Algebra.adjoin k (Set.range Y.secondSection ∪ Y.extraGeneratorClasses) := by
  induction p using MvPolynomial.induction_on with
  | C e =>
    have : sb' (algebraMap _ _ (C e : MvPolynomial (Fin nB) Y.Esh)) = Y.secondSection e := by rw [← h1]; rfl
    rw [this]; exact Algebra.subset_adjoin (Or.inl ⟨e, rfl⟩)
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p c hp =>
    rw [map_mul, map_mul, h2]
    refine mul_mem hp (neg_mem (Algebra.subset_adjoin (Or.inr ?_)))
    obtain ⟨a, ha, he⟩ := Y.sb_b c
    exact ⟨Y.bix c, a, ha, he⟩

theorem exists_isUnit_mul_mem_of_mem_adjoin {Q : Type u} [CommRing Q] [Algebra k Q] (B : Subalgebra k Q) (S : Set Q)
    (hS : ∀ y ∈ S, ∃ u ∈ B, IsUnit u ∧ u * y ∈ B) :
    ∀ y ∈ Algebra.adjoin k S, ∃ u ∈ B, IsUnit u ∧ u * y ∈ B := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c => exact ⟨1, one_mem _, isUnit_one, by rw [one_mul]; exact B.algebraMap_mem c⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hu', hux⟩ := hx
    obtain ⟨w, hw, hw', hwy⟩ := hy
    refine ⟨u * w, mul_mem hu hw, hu'.mul hw', ?_⟩
    rw [show u * w * (x + y) = w * (u * x) + u * (w * y) by ring]
    exact add_mem (mul_mem hw hux) (mul_mem hu hwy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hu', hux⟩ := hx
    obtain ⟨w, hw, hw', hwy⟩ := hy
    refine ⟨u * w, mul_mem hu hw, hu'.mul hw', ?_⟩
    rw [show u * w * (x * y) = (u * x) * (w * y) by ring]
    exact mul_mem hux hwy

end SecondSectionGeneratesOfFirst

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.SecondSectionGeneratesOfFirst in
theorem secondSectionGeneratesOfFirst (k : Type u) [Field k] : SecondSectionGeneratesOfFirst k := by
  intro K _ _ r M E nB X T Y hT0 hADD hinv hLC
  obtain ⟨sb', h1, h2⟩ := hinv
  have hτ := comp_translation_eq_firstSection Y hT0 hADD sb' h1 h2
  have hgood : ∀ y ∈ Algebra.adjoin k (Set.range Y.s ∪ Y.extraGeneratorClasses), ∃ u ∈ Algebra.adjoin k (Set.range Y.secondSection ∪ Y.extraGeneratorClasses),
      IsUnit u ∧ u * y ∈ Algebra.adjoin k (Set.range Y.secondSection ∪ Y.extraGeneratorClasses) := by
    refine exists_isUnit_mul_mem_of_mem_adjoin _ _ ?_
    rintro y (⟨e, rfl⟩ | hy)
    · obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj Y.h (Y.tau e)
      refine ⟨sb' (algebraMap _ _ Y.h) ^ n, pow_mem (map_algebraMap_mem_adjoin Y sb' h1 h2 Y.h) n,
        ((IsLocalization.Away.algebraMap_isUnit Y.h).map sb').pow n, ?_⟩
      have hs : sb' (Y.tau e) = Y.s e := by
        rw [← RingHom.comp_apply, hτ]; rfl
      have := congrArg sb' hp
      rw [map_mul, map_pow, hs] at this
      rw [mul_comm, this]
      exact map_algebraMap_mem_adjoin Y sb' h1 h2 p
    · exact ⟨1, one_mem _, isUnit_one, by rw [one_mul]; exact Algebra.subset_adjoin (Or.inr hy)⟩
  intro f
  obtain ⟨v, w, hw, hfw, hv, hw'⟩ := hLC f
  obtain ⟨u₁, hu₁, hu₁', hvu⟩ := hgood _ hv
  obtain ⟨u₂, hu₂, hu₂', hwu⟩ := hgood _ hw'
  refine ⟨u₂ * (u₁ * v), u₁ * (u₂ * w), hu₁'.mul (hu₂'.mul hw), by rw [← hfw]; ring, mul_mem hu₂ hvu, mul_mem hu₁ hwu⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
