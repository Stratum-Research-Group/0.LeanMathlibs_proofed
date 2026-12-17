import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.NonSncLocus
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

open Classical

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.SncBoundaryOfRegularSubscheme in
theorem primeDivisorSncAlongStrictTransform_of_sncResolutionOfDivisorsInDimLe (d : ℕ) (hT : SncResolutionOfDivisorsInDimLe.{u} d) (hLH : ResolutionOfPrimeDivisor.{u}) (hPR : PushForwardAdmissibleSequence.{u}) (hS : SncIffRestrictionSnc.{u}) (hStrictTransformComp : StrictTransformComp.{u})
    (hPr : AdmissibleSequencePrimeDivisorTransform.{u}) (hSub : SncBoundaryOfDivisorsOfMembers.{u}) (hDim : AdmissibleSequenceKrullDimLe.{u}) : PrimeDivisorSncAlongStrictTransform.{u} d := by
  intro k _ _ X p _ _ _ hdim P κ _ Q hP hQ _ _ ι F Ex hF hEx
  have hB : ∀ i, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Sum.elim (fun _ : Unit => P) Q i) := by
    rintro (i | j)
    · exact hP.1
    · exact (hQ j).1
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = nonSimpleNormalCrossingsLocus (Sum.elim (fun _ : Unit => P) Q) [] := ⟨_, rfl⟩
  rw [← hZ]
  have hZc : IsClosed Z := hZ ▸ isClosed_nonSimpleNormalCrossingsLocus p _ hB
  by_cases hPZ : (P.support : Set X) ⊆ Z
  · refine ⟨BlowupSequenceState.initial F Ex, Relation.ReflTransGen.refl, ?_⟩
    intro w hw
    rw [strictTransformReduced_eq_top_of_support_subset _ Z P hPZ] at hw
    exact absurd hw (by simp)
  obtain ⟨t₁, ht₁, hreg₁⟩ := hLH k X p P hP (Unit ⊕ κ) _ [] hB (by simp)
  have hsubZ : nonSimpleNormalCrossingsLocus (fun _ : Unit => P) [] ⊆ Z := by
    intro x hx
    rw [hZ]
    intro hb
    exact hx (hSub X (Unit ⊕ κ) Unit _ [] (fun _ => P) (fun _ => Sum.inl (Sum.inl ())) (fun a b _ => rfl)
      (fun _ => hP.1) (fun _ => le_rfl) x hb)
  have hZPc : IsClosed (nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []) := isClosed_nonSimpleNormalCrossingsLocus p _ (fun _ => hP.1)
  have hA₁ : IsAdmissibleEnd p Z t₁.W t₁.π := isAdmissibleEnd_mono p hsubZ (isAdmissibleEnd_of_isReachableByAdmissibleBlowups p _ _ t₁ ht₁)
  have hPeq : strictTransformReduced t₁.π (nonSimpleNormalCrossingsLocus (fun _ : Unit => P) []) P = strictTransformReduced t₁.π Z P := by
    have h := hStrictTransformComp k X X p (𝟙 X) Z _ hZPc (fun x hx => hsubZ hx) _ _ _ t₁ (by rw [Category.id_comp]; exact ht₁) P
    rw [Category.comp_id, strictTransformReduced_id Z hZc P hP hPZ] at h
    exact h.symm
  rw [hPeq] at hreg₁
  obtain ⟨⟨hP₁, hP₁n⟩, hQ₁c, hQ₁p, hoff₁, hn₁⟩ := isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_sumElim hPr p P Q hP hQ Z hZ hZc hPZ hA₁
  obtain ⟨a1, a2, a3⟩ := smooth_comp_of_isAdmissibleEnd p hA₁
  have hdim₁ := hDim k X p _ _ _ _ t₁ ht₁ (d + 1) hdim
  obtain ⟨Z', t₂, hZ'c, hZ', ht₂, hfin⟩ := exists_isReachableByAdmissibleBlowups_isSimpleNormalCrossingsBoundaryAt d hT hPR hS hSub (t₁.π ≫ p) hdim₁ _ hP₁ hreg₁ _ hQ₁c hn₁
    (t₁.π.base ⁻¹' Z) (fun w hw => hoff₁ w hw) hP₁n
  have hA : IsAdmissibleEnd p Z t₂.W (t₂.π ≫ t₁.π) := isAdmissibleEnd_comp p hA₁ hZ' (isAdmissibleEnd_of_isReachableByAdmissibleBlowups (t₁.π ≫ p) Z' _ t₂ ht₂)
  obtain ⟨⟨hP₂, -⟩, hQ₂c, -, -, hn₂⟩ := isSimpleNormalCrossingsBoundaryAt_strictTransformReduced_sumElim hPr p P Q hP hQ Z hZ hZc hPZ hA
  have hc : ∀ R : X.IdealSheafData, strictTransformReduced (t₂.π ≫ t₁.π) Z R = strictTransformReduced t₂.π Z' (strictTransformReduced t₁.π Z R) :=
    fun R => hStrictTransformComp k X t₁.W p t₁.π Z Z' hZ'c hZ' _ _ _ t₂ ht₂ R
  have hle : ∀ c, t₂.M c ≤ strictTransformReduced (t₂.π ≫ t₁.π) Z (Q c) := by
    intro c
    by_cases hj : ((Q c).support : Set X) ⊆ Z
    · rw [strictTransformReduced_eq_top_of_support_subset _ Z (Q c) hj]
      exact le_top
    · obtain ⟨h1, h2⟩ := hQ₁p c hj
      obtain ⟨-, -, G, -, -, hG⟩ := hPr k t₁.W (t₁.π ≫ p) Z' hZ'c κ _ [] t₂ ht₂ c h1 (fun h => h2 (h.trans hZ'))
      rw [hc, hG]
      exact mul_le_right _ _
  obtain ⟨M', Ex', hTransformSpec⟩ := hA ι F Ex hF hEx
  refine ⟨⟨t₂.W, t₂.π ≫ t₁.π, M', Ex'⟩, hTransformSpec, ?_⟩
  intro w hw
  change w ∈ ((strictTransformReduced (t₂.π ≫ t₁.π) Z P).support : Set t₂.W) at hw
  change IsSimpleNormalCrossingsBoundaryAt (Sum.elim (fun _ : Unit => strictTransformReduced (t₂.π ≫ t₁.π) Z P) (fun j => strictTransformReduced (t₂.π ≫ t₁.π) Z (Q j))) [] w
  rw [hc P] at hw hP₂ hn₂ ⊢
  exact hfin (fun j => strictTransformReduced (t₂.π ≫ t₁.π) Z (Q j)) hQ₂c hle hn₂ hP₂ w hw

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
