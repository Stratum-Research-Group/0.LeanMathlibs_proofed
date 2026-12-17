import Desingularization.FunctorialResolution.JetTubes.GroupoidPoints.PairPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.HahnNorm Desingularization.FunctorialResolution.JetTubes.GroupoidPoints

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {κ : Type u} [Field κ] [Algebra k κ]

theorem jetDistance_le (ξ : S.ParameterRing →ₐ[k] HahnRing κ) (P' : Q.FibrePoint (HahnRing κ)) (lam t : HahnRing κ) (σ' : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ)
    (lam' : Fin S.jetData.rank → HahnRing κ) (hσ : ∀ c, σ' c - S.baseMap ξ c ∈ Ideal.span {lam})
    (hl' : ∀ s, lam' s - S.uValues ξ s ∈ Ideal.span {lam})
    (hσP : ∀ c, S.formalPointSectionValues P' c - σ' c ∈ Ideal.span {t ^ S.M}) (hw : ∀ s, S.jetVectorAt P' s - lam' s ∈ Ideal.span {t ^ S.M})
    (ht : t ^ S.M ∈ Ideal.span {lam}) :
    S.jetDistance (S.arcCoordinates ξ) (S.formalPointCoordinates P') (S.arcSectionValues ξ) (S.formalPointSectionValues P') ≤ hahnNorm lam := by
  have key : ∀ d : HahnRing κ, d ∈ Ideal.span {lam} → hahnNorm d ≤ hahnNorm lam := by
    intro d hd
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hd
    rw [hahnNorm_mul]
    exact mul_le_of_le_one_left (hahnNorm_nonneg _) (hahnNorm_le_one _)
  have hM : Ideal.span {t ^ S.M} ≤ Ideal.span {lam} :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
  have hsec : ∀ c, S.arcSectionValues ξ c - S.formalPointSectionValues P' c ∈ Ideal.span {lam} := by
    intro c
    have e : S.arcSectionValues ξ c - S.formalPointSectionValues P' c =
        -((S.formalPointSectionValues P' c - σ' c) + (σ' c - S.baseMap ξ c)) := by
      show S.baseMap ξ c - S.formalPointSectionValues P' c = _
      ring
    rw [e]
    exact neg_mem (add_mem (hM (hσP c)) (hσ c))
  have hcoord : ∀ i, S.arcCoordinates ξ i - S.formalPointCoordinates P' i ∈ Ideal.span {lam} := by
    rintro (s | i)
    · have e : S.arcCoordinates ξ (Sum.inl s) - S.formalPointCoordinates P' (Sum.inl s) =
          -((S.jetVectorAt P' s - lam' s) + (lam' s - S.uValues ξ s)) := by
        show S.uValues ξ s - S.jetVectorAt P' s = _
        ring
      rw [e]
      exact neg_mem (add_mem (hM (hw s)) (hl' s))
    · exact hsec (S.etaleCoordinates i)
  unfold JetSetup.jetDistance
  split_ifs with hres
  · exact Real.iSup_le (fun i => key _ (hcoord i)) (hahnNorm_nonneg _)
  · by_contra hlt
    rw [not_le] at hlt
    apply hres
    have hr : ∀ a b : HahnRing κ, a - b ∈ Ideal.span {lam} → residue a = residue b := by
      intro a b hab
      have h0 : residue (a - b) = 0 := residue_eq_zero_iff.mpr (lt_of_le_of_lt (key _ hab) hlt)
      have h1 := residue_add (a - b) b
      rw [sub_add_cancel, h0, zero_add] at h1
      exact h1
    exact ⟨fun i => hr _ _ (hcoord i), fun c => hr _ _ (hsec c)⟩

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
