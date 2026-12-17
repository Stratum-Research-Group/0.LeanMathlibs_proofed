import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.StrictNormalCrossingsSlice
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCosupportedIn_of_isMonomialIdealAt {U : PointSpace k K} {mm π : IdealSheaf k K} (hU : ∀ R ∈ U, ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ U)
    (hm : IsCoherentIdeal U mm) (hmono : ∀ R ∈ U, IsMonomialIdealAt π mm R) : IsCosupportedIn U mm π := by
  intro R hR x hx
  obtain ⟨A, hA, hRA, hAU⟩ := hU R hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hgen⟩ := hm A hA hAU
  have hf : f ∈ mm R := by
    rw [hgen R hRA]
    exact Submodule.subset_span hfS
  have hex : ∃ m, m ∈ mm R ∧ m ∈ boundaryMonoid π R := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    have he : mm R ∩ boundaryMonoid π R = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact hne y
    have h1 := hmono R hR
    unfold IsMonomialIdealAt at h1
    rw [he] at h1
    rw [h1] at hf
    unfold spanIn at hf
    rw [Submodule.span_empty] at hf
    exact hf0 ((Submodule.mem_bot R).1 hf)
  obtain ⟨m, hmR, hmM⟩ := hex
  obtain ⟨hxR, n, hn⟩ := hmM.2.2 hx
  refine ⟨hxR, n, ?_⟩
  unfold spanIn at hn ⊢
  exact Submodule.span_mono (Set.singleton_subset_iff.2 hmR) hn

end

variable (k : Type u) [CommRing k]

theorem logBlowupOpenInModel_of_normalizedBlowupProperties (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) : LogBlowupOpenInModel k := by
  intro K _ _ _ j F W U mm hW hUW hUi _ hmi hmI hmono
  rcases U.eq_empty_or_nonempty with he | hne
  · subst he
    refine ⟨W, hW, ?_, ?_⟩
    · intro R hR
      obtain ⟨R0, hR0, -⟩ := hR
      exact absurd hR0 (Set.notMem_empty _)
    · intro R hR
      obtain ⟨R0, hR0, -⟩ := hR
      exact absurd hR0 (Set.notMem_empty _)
  have hQ : F.IsAdmissibleIdeal U mm := ⟨hmi, hmI, isCosupportedIn_of_isMonomialIdealAt hUW.2 hmi hmono⟩
  obtain ⟨hQW, hagree⟩ := hM.closeUp K j F W U mm hW hUW hne hUi hQ
  refine ⟨normalizedBlowup W (extendByClosure U mm), hM.isModel_blowup hW hQW, ?_⟩
  have hWv : IsNormalVariety W := (hM.var hW).1
  have e : normalizedBlowup U mm = normalizedBlowup U (extendByClosure U mm) := hN.congr (fun R hR => (hagree R hR).symm)
  rw [e]
  exact (hN.res hWv hQW.1 hUW).2

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LogBlowupUnitLocus
