import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformSupport
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace SeparatingBlowupCenter

noncomputable def separationIdeal {X : Scheme.{u}} {m s : ℕ} (D : Fin m → Closeds X) (pr : Fin s → Fin m × Fin m) (j : Fin s) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (D (pr j).1) ⊔ Scheme.IdealSheafData.vanishingIdeal (D (pr j).2)

noncomputable def blowupCenter {X : Scheme.{u}} (P : X.IdealSheafData) {l : ℕ} (I : Fin l → X.IdealSheafData) {m s : ℕ} (D : Fin m → Closeds X)
    (pr : Fin s → Fin m × Fin m) : X.IdealSheafData :=
  P * ((∏ i, I i) * ∏ j, separationIdeal D pr j)

theorem support_blowupCenter_subset {X : Scheme.{u}} (P : X.IdealSheafData) {l : ℕ} (I : Fin l → X.IdealSheafData) {m s : ℕ} (D : Fin m → Closeds X)
    (pr : Fin s → Fin m × Fin m) (hIs : ∀ i, ((I i).support : Set X) ⊆ P.support)
    (hpr : ∀ j, (D (pr j).1 : Set X) ∩ D (pr j).2 ⊆ (P.support : Set X)) :
    ((blowupCenter P I D pr).support : Set X) ⊆ P.support := by
  unfold blowupCenter
  rw [Scheme.IdealSheafData.support_mul, Scheme.IdealSheafData.support_mul]
  rintro x (hx | hx | hx)
  · exact hx
  · exact support_prod_subset _ _ _ hIs hx
  · refine support_prod_subset _ _ _ (fun j => ?_) hx
    unfold separationIdeal
    rw [support_vanishingIdeal_sup]
    exact hpr j

theorem stalkIdeal_blowupCenter_isPrincipal {X : Scheme.{u}} (P : X.IdealSheafData) {l : ℕ} (I : Fin l → X.IdealSheafData) {m s : ℕ} (D : Fin m → Closeds X)
    (pr : Fin s → Fin m × Fin m) (x : X) (hP : (stalkIdeal P x).IsPrincipal) (hI : ∀ i, (stalkIdeal (I i) x).IsPrincipal)
    (hpr : ∀ j, x ∉ (D (pr j).1 : Set X) ∩ D (pr j).2) : (stalkIdeal (blowupCenter P I D pr) x).IsPrincipal := by
  unfold blowupCenter
  rw [stalkIdeal_mul, stalkIdeal_mul, stalkIdeal_prod, stalkIdeal_prod]
  refine isPrincipal_mul hP (isPrincipal_mul (isPrincipal_prod _ _ hI) (isPrincipal_prod _ _ fun j => ?_))
  rw [stalkIdeal_eq_top_of_not_mem_support]
  · exact isPrincipal_top
  · intro hx
    apply hpr j
    rw [← support_vanishingIdeal_sup]
    exact hx

theorem blowupCenter_eq_ideal_mul {X : Scheme.{u}} (P : X.IdealSheafData) {l : ℕ} (I : Fin l → X.IdealSheafData) {m s : ℕ} (D : Fin m → Closeds X)
    (pr : Fin s → Fin m × Fin m) (i : Fin l) :
    blowupCenter P I D pr = I i * (P * ((∏ k ∈ Finset.univ.erase i, I k) * ∏ j, separationIdeal D pr j)) := by
  unfold blowupCenter
  rw [← Finset.mul_prod_erase Finset.univ I (Finset.mem_univ i)]
  ring

theorem blowupCenter_eq_mul_separationIdeal {X : Scheme.{u}} (P : X.IdealSheafData) {l : ℕ} (I : Fin l → X.IdealSheafData) {m s : ℕ} (D : Fin m → Closeds X)
    (pr : Fin s → Fin m × Fin m) (j : Fin s) :
    blowupCenter P I D pr = (P * ((∏ i, I i) * ∏ k ∈ Finset.univ.erase j, separationIdeal D pr k)) * separationIdeal D pr j := by
  unfold blowupCenter
  rw [← Finset.mul_prod_erase Finset.univ (separationIdeal D pr) (Finset.mem_univ j)]
  ring

theorem coe_support_comap {W X : Scheme.{u}} (b : W ⟶ X) (P : X.IdealSheafData) :
    ((P.comap b).support : Set W) = b.base ⁻¹' (P.support : Set X) := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

theorem isLocallySncUnionAt_strictTransforms_of_isIso (hL : IsStrictNormalCrossingsFamilyAtIffOfIsIsoOver.{u}) {W X : Scheme.{u}} (b : W ⟶ X) (U : X.Opens) (h : IsIso (b ∣_ U)) (Z : Set X) {m : ℕ}
    (D : Fin m → Closeds X) (hD : ∀ i, closure ((D i : Set X) \ Z) = D i) (w : W) (hw : b.base w ∈ U)
    (hs : IsLocallySncUnionAt X Z D (b.base w)) : IsLocallySncUnionAt W (b.base ⁻¹' Z) (strictTransforms b Z D) w := by
  obtain ⟨q, V, U', hxU', hZU', hsnc⟩ := hs
  refine ⟨q, fun j => ⟨b.base ⁻¹' (V j : Set X), (V j).2.preimage b.continuous⟩, b ⁻¹ᵁ U', hxU', ?_, ?_⟩
  · have h1 : b.base ⁻¹' (Z ∩ U') = b.base ⁻¹' ((⋃ j, (V j : Set X)) ∩ U') := by rw [hZU']
    rw [Set.preimage_inter, Set.preimage_inter, Set.preimage_iUnion] at h1
    exact h1
  · refine (hL W X b U h (q + m) (Fin.append V D) _ ?_ w hw).1 hsnc
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, Set.preimage_inter]
      rfl
    · rw [Fin.append_right, Fin.append_right]
      exact strictTransform_inter_preimage_of_isIso_restrict b U h Z (D j) (hD j)

end SeparatingBlowupCenter

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SeparatingBlowupCenter in
theorem existsSeparatingLogSncBlowup_of_existsLogResolution (hS : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ExistsLogResolutionOverCompleteLocal.{u}) (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.{u}) (hB : ExistsBlowupIsEffectiveCartier.{u}) (hF : IsEffectiveCartierOfMul.{u})
    (hCo : IsEffectiveCartierComap.{u}) (hL : IsStrictNormalCrossingsFamilyAtIffOfIsIsoOver.{u}) (hT : StrictTransformCompOfIsIsoOver.{u}) (hSep : StrictTransformsDisjointOfBlowup.{u}) (hSub : StrictTransformCompSubsetPreimage.{u}) :
    ExistsSeparatingLogSncBlowup.{u} := by
  intro p _ A _ _ _ hcomp _ hFF X f _ _ hX hp P hP hmP m D hDcl hDsnc l I hI hIs U hU hUp s pr hpr
  have hXn : IsNoetherian X := isNoetherian_of_locallyOfFiniteType f
  have hprZ : ∀ j, (D (pr j).1 : Set X) ∩ D (pr j).2 ⊆ (P.support : Set X) := fun j x hx => (hpr j hx).1
  have hPne : (P.support : Set X) ≠ Set.univ := support_ne_univ_of_ne_bot P hP
  have hQs : ((blowupCenter P I D pr).support : Set X) ⊆ P.support := support_blowupCenter_subset P I D pr hIs hprZ
  have hQne : blowupCenter P I D pr ≠ ⊥ := ne_bot_of_support_ne_univ _ fun h => hPne (Set.univ_subset_iff.1 (h ▸ hQs))
  obtain ⟨X₁, b, hX₁, hbQ, hbft, hbqc, -, hQc, hbiso⟩ := hB X (blowupCenter P I D pr) hQne
  have hisoU : IsIso (b ∣_ U) := by
    apply hbiso
    intro x hx
    exact stalkIdeal_blowupCenter_isPrincipal P I D pr x (hUp x hx).1 (hUp x hx).2 fun j hj => (hpr j hj).2 hx
  have hiso0 : IsIso (b ∣_ supportCompl P) := by
    apply hbiso
    intro x hx
    rw [stalkIdeal_eq_top_of_not_mem_support _ x fun h => hx (hQs h)]
    exact isPrincipal_top
  have hne0 : (supportCompl P : Set X).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    exact hPne (Set.compl_empty_iff.1 hc)
  have hX₁n : IsNoetherian X₁ := isNoetherian_of_locallyOfFiniteType b
  have hE : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (P.comap b) := by
    apply hF X₁ (P.comap b) (((∏ i, I i) * ∏ j, separationIdeal D pr j).comap b)
    rw [← Scheme.IdealSheafData.comap_mul]
    exact hQc
  have hIE : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor ((I i).comap b) := by
    intro i
    apply hF X₁ ((I i).comap b) ((P * ((∏ k ∈ Finset.univ.erase i, I k) * ∏ j, separationIdeal D pr j)).comap b)
    rw [← Scheme.IdealSheafData.comap_mul, ← blowupCenter_eq_ideal_mul]
    exact hQc
  have hEs : ((P.comap b).support : Set X₁) = b.base ⁻¹' (P.support : Set X) := coe_support_comap b P
  have hp₁ : (p : Γ(X₁, ⊤)) = 0 := by
    have h1 := congrArg b.appTop.hom hp
    rwa [map_natCast, map_zero] at h1
  have hmE : (Desingularization.Blowup.specIdealSheaf (maximalIdeal A)).comap (b ≫ f) ≤ P.comap b := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact Scheme.IdealSheafData.comap_mono b hmP
  obtain ⟨J₂, W, ν₂, hJ₂s, hν₂, hν₂iso, hconcl⟩ := hS p A hcomp hFF X₁ (b ≫ f) hX₁ hp₁ (P.comap b) hE hmE m
    (strictTransforms b (P.support : Set X) D)
    (fun i => by rw [hEs]; exact closure_strictTransform_diff_preimage b _ _)
    (fun x hx => by
      have hx' : b.base x ∈ supportCompl P := fun h => hx (by
        have : x ∈ ((P.comap b).support : Set X₁) := by rw [hEs]; exact h
        exact this)
      exact (hL X₁ X b (supportCompl P) hiso0 m D (strictTransforms b (P.support : Set X) D)
        (fun i => strictTransform_inter_preimage_compl b (P.support : Set X) (D i)) x hx').1 (hDsnc _ hx'))
    (b ⁻¹ᵁ U)
    (fun x hx => by rw [hEs]; exact isLocallySncUnionAt_strictTransforms_of_isIso hL b U hisoU _ D hDcl x hx (hU _ hx))
  have hJ₂ne : J₂ ≠ ⊥ := by
    apply ne_bot_of_support_ne_univ
    intro h
    obtain ⟨w, hw⟩ := exists_mem_preimage_of_isIso_restrict b (supportCompl P) hiso0 hne0
    have h1 : w ∈ (J₂.support : Set X₁) := by rw [h]; trivial
    have h2 := hJ₂s h1
    rw [hEs] at h2
    exact hw h2
  obtain ⟨hW, hgen⟩ := isIntegral_and_dominant_of_isBlowupAlongIdealSheaf hB J₂ hJ₂ne ν₂ hν₂
  obtain ⟨J, hJ, hJs⟩ := hC X X₁ W b ν₂ (blowupCenter P I D pr) J₂ hbQ hν₂
  have hJsupp : (J.support : Set X) ⊆ P.support := by
    intro x hx
    rcases hJs hx with h | ⟨w, hw, rfl⟩
    · exact hQs h
    · have h2 := hJ₂s hw
      rw [hEs] at h2
      exact h2
  refine ⟨J, W, ν₂ ≫ b, ne_bot_of_support_ne_univ _ fun h => hPne (Set.univ_subset_iff.1 (h ▸ hJsupp)), hW, hJsupp, hJ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' hν₂iso hisoU
  · obtain ⟨q, V, hirr, hun, hsnc⟩ := hconcl
    refine ⟨q, V, hirr, ?_, ?_⟩
    · rw [hun, hEs]
      rfl
    · rw [hEs, hT X X₁ W b ν₂ P.support hiso0 m D] at hsnc
      exact hsnc
  · rw [Scheme.IdealSheafData.comap_comp]
    exact hCo X₁ W ν₂ hgen _ hE
  · intro i
    rw [Scheme.IdealSheafData.comap_comp]
    exact hCo X₁ W ν₂ hgen _ (hIE i)
  · intro j
    have h0 : (strictTransform b (P.support : Set X) (D (pr j).1 : Set X) : Set X₁) ∩
        strictTransform b (P.support : Set X) (D (pr j).2 : Set X) = ∅ := by
      apply hSep X X₁ b (P * ((∏ i, I i) * ∏ k ∈ Finset.univ.erase j, separationIdeal D pr k)) (D (pr j).1) (D (pr j).2) P.support
      · have h1 := blowupCenter_eq_mul_separationIdeal P I D pr j
        rw [h1] at hbQ
        exact hbQ
      · exact hprZ j
    rw [Set.eq_empty_iff_forall_notMem]
    rintro w ⟨hw1, hw2⟩
    have h1 := hSub X X₁ W b ν₂ (P.support : Set X) (D (pr j).1 : Set X) hw1
    have h2 := hSub X X₁ W b ν₂ (P.support : Set X) (D (pr j).2 : Set X) hw2
    have h3 : ν₂.base w ∈ (∅ : Set X₁) := by rw [← h0]; exact ⟨h1, h2⟩
    exact h3

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
