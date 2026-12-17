import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryIdealOfToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.DominationComap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalSubalgebras
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.StableBlowupLiftConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MonomialPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianConstancyConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.LogLiftEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.EmbeddingFromBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F)

theorem emb_succ_apply (l : ℕ) (x : T.Kf 0) :
    baseEmbedding T (l+1) x = algebraMap (T.Kf l) (T.Kf (l+1)) (baseEmbedding T l x) := rfl

theorem emb_algebraMap (l : ℕ) (g : K) : baseEmbedding T l (algebraMap K (T.Kf 0) g) = algebraMap K (T.Kf l) g := by
  induction l with
  | zero => rfl
  | succ l ih => rw [emb_succ_apply, ih, ← IsScalarTower.algebraMap_apply]

theorem comap_emb_succ (l : ℕ) (R : Subalgebra k (T.Kf (l+1))) :
    R.comap (baseEmbedding T (l+1)) = (comapBase (K := T.Kf l) R).comap (baseEmbedding T l) := by
  ext x; rfl

theorem comap_emb_zero (R : Subalgebra k (T.Kf 0)) : R.comap (baseEmbedding T 0) = R := by
  ext x; rfl

theorem faithfulSMul_field [FaithfulSMul k K] (l : ℕ) : FaithfulSMul k (T.Kf l) := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K (T.Kf l)]
  exact (algebraMap K (T.Kf l)).injective.comp ((faithfulSMul_iff_algebraMap_injective k K).1 inferInstance)

theorem exists_dominated_image_subset_pullback [FaithfulSMul k K] (hCO : ToricExtensionDominatesUnique k) (Ψ : IdealSheaf k (T.Kf 0)) : ∀ l, ∀ R3 ∈ (T.X' l).F.X,
    ∃ R0 ∈ (T.X' 0).F.X, Dominates (R3.comap (baseEmbedding T l)) R0 ∧ baseEmbedding T l '' Ψ R0 ⊆ StablePrincipalization.pullbackAlongTower T l Ψ R3 := by
  intro l
  induction l with
  | zero =>
    intro R3 hCentreMem
    refine ⟨R3, hCentreMem, by rw [comap_emb_zero]; exact dominates_refl R3, ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact hy
  | succ l ih =>
    intro R3 hCentreMem
    have := faithfulSMul_field T l
    have hcube := T.isCubeOf l
    rw [T.isCube l] at hCentreMem
    obtain ⟨-, R, hR, hd, -⟩ := hCO (T.Kf l) l (T.X' l).F 1 one_pos (T.Kf (l+1)) (T.μ l) hcube.1 hcube.2.1 R3 hCentreMem
    obtain ⟨R0, hR0, hd0, himg⟩ := ih R hR
    refine ⟨R0, hR0, ?_, ?_⟩
    · rw [comap_emb_succ]; exact dominates_trans (dominates_comap (baseEmbedding T l) hd) hd0
    · rintro _ ⟨y, hy, rfl⟩
      show baseEmbedding T (l+1) y ∈ spanIn R3 _
      rw [emb_succ_apply]
      exact Submodule.subset_span ⟨baseEmbedding T l y, ⟨R, hR, hd, himg ⟨y, hy, rfl⟩⟩, rfl⟩

theorem pullback_subset_spanIn_image_emb (Ψ : IdealSheaf k (T.Kf 0)) : ∀ l (O : Subalgebra k (T.Kf l)), (∀ x, x ∈ O ∨ x⁻¹ ∈ O) →
    ∀ R0 ∈ (T.X' 0).F.X, Dominates (O.comap (baseEmbedding T l)) R0 → ∀ R ∈ (T.X' l).F.X, Dominates O R →
      StablePrincipalization.pullbackAlongTower T l Ψ R ⊆ spanIn R (baseEmbedding T l '' Ψ R0) := by
  intro l
  induction l with
  | zero =>
    intro O hO R0 hR0 hOR0 R hR hOR
    rw [comap_emb_zero] at hOR0
    have e : R = R0 := (T.X' 0).F.var.2 R hR R0 hR0 O hO hOR hOR0
    subst e
    intro x hx; exact Submodule.subset_span ⟨x, hx, rfl⟩
  | succ l ih =>
    intro O hO R0 hR0 hOR0 R hR hOR
    have hOl := mem_or_inv_mem_comap (IsScalarTower.toAlgHom k (T.Kf l) (T.Kf (l+1))) hO
    rw [comap_emb_succ] at hOR0
    show spanIn R _ ⊆ _
    refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨f, ⟨Rs, hRs, hdRs, hf⟩, rfl⟩
    have hdO : Dominates (comapBase (K := T.Kf l) O) Rs :=
      dominates_trans (dominates_comap (IsScalarTower.toAlgHom k (T.Kf l) (T.Kf (l+1))) hOR) hdRs
    have h1 := ih (comapBase (K := T.Kf l) O) hOl R0 hR0 hOR0 Rs hRs hdO hf
    have h2 := image_spanIn_subset_spanIn_image (IsScalarTower.toAlgHom k (T.Kf l) (T.Kf (l+1))) (R := Rs) (R' := R)
      (fun x hx => hdRs.1 hx) _ ⟨f, h1, rfl⟩
    rw [Set.image_image] at h2
    exact h2

theorem comap_comap_emb_eq_comapBase (l : ℕ) (R' : Subalgebra k (T.Kf l)) :
    (R'.comap (baseEmbedding T l)).comap (IsScalarTower.toAlgHom k K (T.Kf 0)) = comapBase (K := K) (K' := T.Kf l) R' := by
  ext x
  show baseEmbedding T l (algebraMap K (T.Kf 0) x) ∈ R' ↔ algebraMap K (T.Kf l) x ∈ R'
  rw [emb_algebraMap]

theorem boundaryIdeal_succ_eq_spanIn_image_emb (i : ℕ) (R' R3 : Subalgebra k (T.Kf (i+1))) (R0 : Subalgebra k (T.Kf 0))
    (hCentreMem : R3 ∈ (T.X' (i+1)).F.X) (hR0 : R0 ∈ (T.X' 0).F.X) (hdR'R3 : Dominates R' R3)
    (hd30 : Dominates (R3.comap (baseEmbedding T (i+1))) R0) (Ov : Subalgebra k (T.Kf (i+1))) (hOv : ∀ x, x ∈ Ov ∨ x⁻¹ ∈ Ov)
    (hOvR' : Dominates Ov R') (R : Subalgebra k (T.Kf 0)) (hdCR : Dominates (R'.comap (baseEmbedding T (i+1))) R)
    (hdR0 : Dominates R R0) :
    StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R' = spanIn R' (baseEmbedding T (i+1) '' StablePrincipalization.pulledBoundaryIdeal (T.X' 0) R) := by
  have hπl : ∀ l, ∀ Rs ∈ (T.X' l).F.X, (T.X' l).F.π Rs = spanIn Rs (algebraMap K (T.Kf l) ''
      {f | ∃ Rb ∈ B.F.X, Dominates (comapBase (K := K) Rs) Rb ∧ f ∈ B.F.π Rb}) := fun l Rs h => (T.X' l).piEq Rs h
  have hR0' : R0 ∈ (fun A => mapToExtensionField (K' := T.Kf 0) A) '' B.F.X := T.base_X ▸ hR0
  obtain ⟨Rb, hRb, hR0eq⟩ := hR0'
  have hd0b : comapBase (K := K) (K' := T.Kf 0) R0 = Rb := by rw [← hR0eq]; exact comapBase_mapToExtensionField Rb
  have hd3b : Dominates (comapBase (K := K) (K' := T.Kf (i+1)) R3) Rb := by
    rw [← comap_comap_emb_eq_comapBase T, ← hd0b]; exact dominates_comap _ hd30
  have hdR'b : Dominates (comapBase (K := K) (K' := T.Kf (i+1)) R') Rb :=
    dominates_trans (dominates_comap _ hdR'R3) hd3b
  have U : ∀ Rb1 ∈ B.F.X, Dominates (comapBase (K := K) (K' := T.Kf (i+1)) R') Rb1 → Rb1 = Rb := by
    intro Rb1 hRb1 hd1
    have hOb := mem_or_inv_mem_comap (IsScalarTower.toAlgHom k K (T.Kf (i+1))) hOv
    have hOR' := dominates_comap (IsScalarTower.toAlgHom k K (T.Kf (i+1))) hOvR'
    exact B.F.var.2 Rb1 hRb1 Rb hRb _ hOb (dominates_trans hOR' hd1) (dominates_trans hOR' hdR'b)
  apply Set.Subset.antisymm
  · show spanIn R' _ ⊆ _
    refine spanIn_subset_of_subset_spanIn ?_
    rintro f ⟨Rs, hRs, hdRs, hf⟩
    rw [hπl _ Rs hRs] at hf
    refine spanIn_subset_of_subset_spanIn ?_ (spanIn_mono hdRs.1 _ hf)
    rintro _ ⟨g, ⟨Rb1, hRb1, hd1, hg⟩, rfl⟩
    have e1 : Rb1 = Rb := U Rb1 hRb1 (dominates_trans (dominates_comap _ hdRs) hd1)
    subst e1
    rw [← emb_algebraMap]
    refine Submodule.subset_span ⟨algebraMap K (T.Kf 0) g, ?_, rfl⟩
    refine Submodule.subset_span ⟨R0, hR0, hdR0, ?_⟩
    rw [hπl 0 R0 hR0]
    exact Submodule.subset_span ⟨g, ⟨Rb1, hRb1, by rw [hd0b]; exact dominates_refl _, hg⟩, rfl⟩
  · refine spanIn_subset_of_subset_spanIn ?_
    rintro _ ⟨x, hx, rfl⟩
    have h2 := image_spanIn_subset_spanIn_image (baseEmbedding T (i+1)) (R := R) (R' := R') (fun y hy => hdCR.1 hy) _ ⟨x, hx, rfl⟩
    refine spanIn_subset_of_subset_spanIn ?_ h2
    rintro _ ⟨f, ⟨Rs, hRs, hdRs, hf⟩, rfl⟩
    rw [hπl 0 Rs hRs] at hf
    have h3 := image_spanIn_subset_spanIn_image (baseEmbedding T (i+1)) (R := Rs) (R' := R') (fun y hy => hdCR.1 (hdRs.1 hy)) _ ⟨f, hf, rfl⟩
    refine spanIn_subset_of_subset_spanIn ?_ h3
    rintro _ ⟨_, ⟨g, ⟨Rb1, hRb1, hd1, hg⟩, rfl⟩, rfl⟩
    have hd2 : Dominates (comapBase (K := K) (K' := T.Kf (i+1)) R') Rb1 := by
      rw [← comap_comap_emb_eq_comapBase T]; exact dominates_trans (dominates_comap _ (dominates_trans hdCR hdRs)) hd1
    have e1 := U Rb1 hRb1 hd2
    subst e1
    rw [emb_algebraMap]
    refine Submodule.subset_span ⟨R3, hCentreMem, hdR'R3, ?_⟩
    rw [hπl (i+1) R3 hCentreMem]
    exact Submodule.subset_span ⟨g, ⟨Rb1, hRb1, hd3b, hg⟩, rfl⟩

theorem belowConditionAtLevel_of_toricExtensionDominatesUnique {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    [FaithfulSMul k K] (hCO : ToricExtensionDominatesUnique k) (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → k) (i : ℕ) :
    LiesOverStableBlowupAtLevel V t T i := by
  intro Ψ mm Vt _ _ _ _ _ hVt _ R' hR' _
  have := faithfulSMul_field T (i+1)
  have := faithfulSMul_field T 0
  obtain ⟨A, hA, ⟨q, hq, hR'eq⟩, -⟩ := hVt.2 R' hR'
  have hloc : IsLocalRing R' := by subst hR'eq; exact isLocalRing_localizationAt hq
  have hnorm : ∀ y, IsIntegral R' y → y ∈ R' := by subst hR'eq; exact mem_localizationAt_of_isIntegral hq hA.2.2
  have hisloc : IsLocalSubalgebra R' := by subst hR'eq; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_localizationAt hq
  obtain ⟨R2, hR2, j2, -, -, A2, -, hR'A2, hdR'R2⟩ := hVt.1 hR'
  obtain ⟨⟨R3, hCentreMem, j3, hj3, hj30, A3, hA3, hR2A3, hdR2R3⟩, -⟩ := hR2
  have hdR'R3 : Dominates R' R3 := dominates_trans hdR'R2 hdR2R3
  have hA3R' : A3 ≤ R' := (le_of_mem_spec hR2A3).trans hdR'R2.1
  have hpullj : StablePrincipalization.pullbackAlongTower T (i+1) Ψ R3 ⊆ spanIn R' {j3} := by
    intro f hf
    have hfA : f / j3 ∈ A3 := by rw [hA3]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
    exact mem_spanIn_singleton_iff.2 ⟨f / j3, hA3R' hfA, by rw [div_mul_cancel₀ _ hj30]⟩
  obtain ⟨R0, hR0, hd30, himg⟩ := exists_dominated_image_subset_pullback T hCO Ψ (i+1) R3 hCentreMem
  have hd'0 : Dominates (R'.comap (baseEmbedding T (i+1))) R0 := dominates_trans (dominates_comap _ hdR'R3) hd30
  obtain ⟨Ov, hOv, hOvR'⟩ := exists_valuation_subalgebra_dominates (R := R')
  have hOv3 : Dominates Ov R3 := dominates_trans hOvR' hdR'R3
  have hOv0 : Dominates (Ov.comap (baseEmbedding T (i+1))) R0 := dominates_trans (dominates_comap _ hOvR') hd'0
  have hdown := pullback_subset_spanIn_image_emb T Ψ (i+1) Ov hOv R0 hR0 hOv0 R3 hCentreMem hOv3
  have hjS : j3 ∈ spanIn R' (baseEmbedding T (i+1) '' Ψ R0) := spanIn_mono hdR'R3.1 _ (hdown hj3)
  have hS : baseEmbedding T (i+1) '' Ψ R0 ⊆ spanIn R' {j3} := himg.trans hpullj
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, hs0, hspan⟩ := exists_generator_mem_of_subset_spanIn_singleton hj30 hjS hS
  have hψ0 : ψ ≠ 0 := fun h => hs0 (by rw [h, map_zero])
  have hΨψ : ∀ f ∈ Ψ R0, baseEmbedding T (i+1) f ∈ spanIn R' {baseEmbedding T (i+1) ψ} := fun f hf => by
    rw [hspan]; exact hS ⟨f, hf, rfl⟩
  set C := R'.comap (baseEmbedding T (i+1)) with hC
  set B0' := Algebra.adjoin k ((R0 : Set (T.Kf 0)) ∪ (fun f => f / ψ) '' Ψ R0) with hB0'
  have hBC : B0' ≤ C := Algebra.adjoin_le (by
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hd'0.1 hx
    · obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (hΨψ f hf)
      show baseEmbedding T (i+1) (f / ψ) ∈ R'
      rw [map_div₀, e, mul_div_cancel_right₀ _ hs0]; exact hr)
  have hNormalizationLE : normalization B0' ≤ C := fun x hx => map_mem_of_mem_normalization (baseEmbedding T (i+1)) B0' R' hnorm (fun b hb => hBC hb) x hx
  have hCloc : IsLocalSubalgebra C := fun x hx => by
    rcases hisloc _ hx with h | h
    · exact Or.inl ((isUnitIn_comap_iff _ _ x).2 h)
    · right; rw [isUnitIn_comap_iff, map_sub, map_one]; exact h
  have : IsLocalRing C := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isLocalRing_of_isLocalSubalgebra hCloc
  obtain ⟨q0, hq0, hdCR⟩ := exists_isPrime_dominates_localizationAt hNormalizationLE
  have hR0B : R0 ≤ localizationAt (normalization B0') q0 := fun x hx =>
    AdjoinInverseChart.le_localizationAt _ q0 (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  have hdR0 : Dominates (localizationAt (normalization B0') q0) R0 := ⟨hR0B, fun x hx => ⟨hR0B hx.1, fun hu =>
    (hd'0.2 hx).2 ⟨hdCR.1 hu.1, hu.2.1, hdCR.1 hu.2.2⟩⟩⟩
  have hRnbl : localizationAt (normalization B0') q0 ∈ normalizedBlowup (T.X' 0).F.X Ψ :=
    ⟨R0, hR0, ψ, hψ, hψ0, normalization B0', rfl, ⟨q0, hq0, rfl⟩, hdR0⟩
  refine ⟨_, hRnbl, hdCR, ?_⟩
  exact boundaryIdeal_succ_eq_spanIn_image_emb T i R' R3 R0 hCentreMem hR0 hdR'R3 hd30 Ov hOv hOvR' _ hdCR hdR0

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem belowCondition_of_frobeniusLiftBase : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.LiesOverStableBlowupAtAllLevels Λ p κ red s t φ := by
  intro hB K _ _ _ O _ _ _ V B T _ _ _ i
  exact belowConditionAtLevel_of_toricExtensionDominatesUnique T (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique Λ hB) V t i

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.LogLiftEmbedding
