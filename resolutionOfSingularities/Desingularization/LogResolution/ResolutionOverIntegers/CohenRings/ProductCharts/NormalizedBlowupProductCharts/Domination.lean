import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.SubringLocalizationAt
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace PullbackDomination

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem dominates_trans {R1 R2 R3 : Subalgebra Λ K} (h12 : Dominates R1 R2) (h23 : Dominates R2 R3) :
    Dominates R1 R3 := ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

theorem dominates_refl (R : Subalgebra Λ K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem span_subset_span_of_le {R R' : Subalgebra Λ K} (h : R ≤ R') {A B : Set K}
    (hAB : A ⊆ (Submodule.span R' B : Set K)) : (Submodule.span R A : Set K) ⊆ Submodule.span R' B := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hAB hy
  | zero => exact zero_mem _
  | add y w _ _ h1 h2 => exact add_mem h1 h2
  | smul r y _ hy =>
    show (r : K) * y ∈ Submodule.span R' B
    exact Submodule.smul_mem _ (⟨r, h r.2⟩ : R') hy

theorem pullback_subset_pullback_of_dominates {W : PointSpace Λ K} {J : IdealSheaf Λ K} {R R' : Subalgebra Λ K} (d : Dominates R' R) :
    pullback W J R ⊆ pullback W J R' := by
  unfold pullback spanIn
  refine span_subset_span_of_le d.1 fun g ⟨S, hS, hd, hg⟩ => Submodule.subset_span ⟨S, hS, dominates_trans d hd, hg⟩

theorem pullback_pullback_subset (V X : PointSpace Λ K) (π : IdealSheaf Λ K) (R : Subalgebra Λ K) :
    pullback V (pullback X π) R ⊆ pullback X π R := by
  unfold pullback spanIn
  refine span_subset_span_of_le le_rfl ?_
  rintro g ⟨S, -, hd, hg⟩
  refine span_subset_span_of_le hd.1 ?_ hg
  rintro f ⟨S', hS', hd', hf⟩
  exact Submodule.subset_span ⟨S', hS', dominates_trans hd hd', hf⟩

theorem subset_pullback_pullback_of_mem {V X : PointSpace Λ K} {π : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ V) :
    pullback X π R ⊆ pullback V (pullback X π) R := fun _ hf => Submodule.subset_span ⟨R, hR, dominates_refl R, hf⟩

theorem isUnitIn_iff_isUnit {R : Subalgebra Λ K} (x : R) : IsUnitIn R (x : K) ↔ IsUnit x := by
  constructor
  · intro h
    exact IsUnit.of_mul_eq_one ⟨_, h.2.2⟩ (Subtype.ext (mul_inv_cancel₀ h.2.1))
  · rintro ⟨u, rfl⟩
    have e : ((u : R) : K) * ((u⁻¹ : Rˣ) : R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    have hne : ((u : R) : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨(u : R).2, hne, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right e]; exact ((u⁻¹ : Rˣ) : R).2

theorem isLocalRing_of_mem_normalizedBlowup {W : PointSpace Λ K} {J : IdealSheaf Λ K} {R : Subalgebra Λ K} (hR : R ∈ normalizedBlowup W J) : IsLocalRing R := by
  obtain ⟨_, _, _, _, _, _, _, ⟨p, hp, hRp⟩, _⟩ := hR
  subst hRp
  exact isLocalRing_localizationAt hp

theorem eq_of_dominates_of_isLocalRing {X : PointSpace Λ K} (hX : IsNormalVariety X) {R R1 R2 : Subalgebra Λ K} [IsLocalRing R]
    (hR1 : R1 ∈ X) (hR2 : R2 ∈ X) (hd1 : Dominates R R1) (hd2 : Dominates R R2) : R1 = R2 := by
  let LS : LocalSubring K := LocalSubring.mk R.toSubring (isLocalRing := inferInstanceAs (IsLocalRing R))
  obtain ⟨B, hle, hlh⟩ := LS.exists_le_valuationSubring
  let O : Subalgebra Λ K := ⟨B.toSubring.toSubsemiring, fun c => hle (R.algebraMap_mem c)⟩
  have hval : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O := fun x => B.mem_or_inv_mem x
  have hdom : Dominates O R := by
    refine ⟨fun x hx => hle hx, fun x hx => ⟨hle hx.1, fun hu => hx.2 ?_⟩⟩
    have hu' : IsUnit (Subring.inclusion hle ⟨x, hx.1⟩) := by
      obtain ⟨-, hne, hinv⟩ := hu
      exact isUnit_iff_exists_inv.2 ⟨⟨x⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩
    exact (isUnitIn_iff_isUnit (R := R) ⟨x, hx.1⟩).2 (hlh.map_nonunit _ hu')
  exact hX.2 R1 hR1 R2 hR2 O hval (dominates_trans hdom hd1) (dominates_trans hdom hd2)

theorem ideal_subset_of_isCoherentIdeal {X : PointSpace Λ K} {π₀ : IdealSheaf Λ K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) {R₀ : Subalgebra Λ K}
    (hR₀ : R₀ ∈ X) : π₀ R₀ ⊆ R₀ := by
  obtain ⟨s, -, -, hs, hXs⟩ := hX.1
  have hR₀' := hR₀
  rw [hXs] at hR₀'
  simp only [Set.mem_iUnion] at hR₀'
  obtain ⟨A, hA, hRA⟩ := hR₀'
  have hsub : spec A ⊆ X := by
    rw [hXs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A (hs A hA) hsub
  rw [hS R₀ hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  unfold spanIn
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact le_localizationAt A p (hSA hy)
  | zero => exact zero_mem _
  | add y w _ _ h1 h2 => exact add_mem h1 h2
  | smul r y _ hy => exact mul_mem r.2 hy

theorem pullback_subset_of_isCoherentIdeal {X : PointSpace Λ K} {π₀ : IdealSheaf Λ K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra Λ K) :
    pullback X π₀ R ⊆ R := by
  unfold pullback spanIn
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨R₀, hR₀, hd, hy⟩ := hy; exact hd.1 (ideal_subset_of_isCoherentIdeal hX hπ hR₀ hy)
  | zero => exact zero_mem _
  | add y w _ _ h1 h2 => exact add_mem h1 h2
  | smul r y _ hy => exact mul_mem r.2 hy

end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem dominates_of_comap_eq (ι : K →ₐ[Λ] K') {R : Subalgebra Λ K} {R' S : Subalgebra Λ K'} (hcom : R'.comap ι = R)
    (hS : Dominates R' S) {R₀ : Subalgebra Λ K} (h1 : ∀ x ∈ R₀, ι x ∈ S) (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn S) :
    Dominates R R₀ := by
  subst hcom
  refine ⟨fun x hx => hS.1 (h1 x hx), fun x hx => ⟨hS.1 (h1 x hx.1), fun hu => ?_⟩⟩
  have hn := hS.2 (h2 x hx)
  apply hn.2
  obtain ⟨hm, hne, hinv⟩ := hu
  refine ⟨hm, fun h => hne ((map_eq_zero_iff ι ι.toRingHom.injective).1 h), ?_⟩
  have : ι x⁻¹ ∈ R' := hinv
  rwa [map_inv₀] at this

theorem map_mem_and_map_mem_nonUnitsIn_comap (ι : K →ₐ[Λ] K') (S : Subalgebra Λ K') :
    (∀ x ∈ S.comap ι, ι x ∈ S) ∧ ∀ x ∈ nonUnitsIn (S.comap ι), ι x ∈ nonUnitsIn S := by
  refine ⟨fun x hx => hx, fun x hx => ⟨hx.1, fun hu => hx.2 ?_⟩⟩
  obtain ⟨hm, hne, hinv⟩ := hu
  refine ⟨hm, fun h => hne (by rw [h, map_zero]), ?_⟩
  show ι x⁻¹ ∈ S
  rwa [map_inv₀]

theorem dominates_comap_of_map (ι : K →ₐ[Λ] K') {S : Subalgebra Λ K'} {R₀ : Subalgebra Λ K}
    (h1 : ∀ x ∈ R₀, ι x ∈ S) (h2 : ∀ x ∈ nonUnitsIn R₀, ι x ∈ nonUnitsIn S) : Dominates (S.comap ι) R₀ :=
  dominates_of_comap_eq ι rfl (dominates_refl S) h1 h2

end

end PullbackDomination
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
