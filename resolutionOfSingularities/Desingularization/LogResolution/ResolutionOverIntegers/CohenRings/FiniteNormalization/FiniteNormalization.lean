import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FinitenessOfNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization

namespace FiniteNormalization

section

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem exists_finset_isIntegral_span_of_finiteNormalization (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {A : Subalgebra Λ K} (hA : A.FG)
    (hF : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    ∃ Y : Finset K, (∀ y ∈ Y, IsIntegral A y) ∧
      ∀ x : K, IsIntegral A x → x ∈ Submodule.span A (Y : Set K) := by
  classical
  haveI : Algebra.FiniteType Λ A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective
  haveI : IsFractionRing A K := IsFractionRing.of_field A K (fun z => by
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have hfin : Module.Finite A (integralClosure A (FractionRing A)) := hFN A
  let e : FractionRing A ≃ₐ[A] K := IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing A) K
  obtain ⟨S, hS⟩ := hfin.fg_top
  let f : integralClosure A (FractionRing A) →ₗ[A] K :=
    (e.toAlgHom.comp (integralClosure A (FractionRing A)).val).toLinearMap
  refine ⟨S.image f, ?_, ?_⟩
  · intro y hy
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hy
    exact s.2.map e.toAlgHom
  · intro x hx
    have hx' : IsIntegral A (e.symm x) := hx.map e.symm.toAlgHom
    have h1 : (⟨e.symm x, hx'⟩ : integralClosure A (FractionRing A)) ∈ Submodule.span A (S : Set _) := by
      rw [hS]; trivial
    have h2 := Submodule.mem_map_of_mem (f := f) h1
    rw [Submodule.map_span] at h2
    have hfx : f ⟨e.symm x, hx'⟩ = x := by simp [f]
    rw [hfx] at h2
    simpa [Finset.coe_image] using h2

end

section

variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_normalization_iff_isIntegral {A : Subalgebra Λ K} {x : K} : x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap Λ A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

end

end FiniteNormalization

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization.FiniteNormalization in
theorem normalization_isNormalAffineChart_and_finite_of_finiteNormalization (Λ : Type u) [CommRing Λ] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) {K : Type u} [Field K]
    [Algebra Λ K] {A : Subalgebra Λ K} (hA : A.FG) (hF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) ∧
      ∃ T : Set K, T.Finite ∧ (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A T := by
  classical
  obtain ⟨Y, hYi, hY⟩ := exists_finset_isIntegral_span_of_finiteNormalization hFN hA hF
  have hAN : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A := fun a ha => mem_normalization_iff_isIntegral.2 (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have hset : (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A : Set K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A (Y : Set K) := by
    ext x
    show x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A ↔ x ∈ Submodule.span A (Y : Set K)
    rw [mem_normalization_iff_isIntegral]
    refine ⟨hY x, fun hx => ?_⟩
    have hle : Submodule.span A (Y : Set K) ≤ (integralClosure A K).toSubmodule :=
      Submodule.span_le.2 (fun y hy => hYi y hy)
    exact hle hx
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨⟨T ∪ Y, ?_⟩, ?_, ?_⟩, Y, Y.finite_toSet, hset⟩
  · apply le_antisymm
    · rw [Finset.coe_union, Algebra.adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAN (hT ▸ Algebra.subset_adjoin hz)
      · exact mem_normalization_iff_isIntegral.2 (hYi z hz)
    · intro x hx
      have hx' : x ∈ Submodule.span A (Y : Set K) := (show x ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn A (Y : Set K) from hset ▸ hx)
      clear hx
      induction hx' using Submodule.span_induction with
      | mem z hz => exact Algebra.subset_adjoin (by simp [hz])
      | zero => exact Subalgebra.zero_mem _
      | add z z' _ _ h h' => exact Subalgebra.add_mem _ h h'
      | smul a z _ h =>
        have ha : (a : K) ∈ Algebra.adjoin Λ ((T ∪ Y : Finset K) : Set K) := by
          have : (a : K) ∈ Algebra.adjoin Λ (T : Set K) := hT.symm ▸ a.2
          exact Algebra.adjoin_mono (by simp) this
        rw [Algebra.smul_def]
        exact Subalgebra.mul_mem _ ha h
  · intro x
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hF x
    exact ⟨a, hAN ha, b, hAN hb, hb0, rfl⟩
  · intro x hx
    let _ : Algebra A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := (Subalgebra.inclusion hAN).toAlgebra
    have : IsScalarTower A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K := IsScalarTower.of_algebraMap_eq fun a => rfl
    have : Algebra.IsIntegral A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) := ⟨fun y => by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom A (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A) K) Subtype.val_injective]
      exact mem_normalization_iff_isIntegral.1 y.2⟩
    exact mem_normalization_iff_isIntegral.2 (isIntegral_trans x hx)

theorem normalizationFinite_of_finiteNormalization (Λ : Type u) [CommRing Λ] (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite Λ :=
  fun hA hF => normalization_isNormalAffineChart_and_finite_of_finiteNormalization Λ hFN hA hF

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization
