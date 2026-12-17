import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.GoodReduction.SimpleExtensionLift
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem mem_integers_coeff_C {K : IntermediateField k Ω} {x : K} (hx : w (x : Ω) ≤ 1) : HasIntegralCoeffs w (C x) := fun i => by
  rw [coeff_C]
  split_ifs
  · exact hx
  · simp

theorem simpleExtension_refl (K : IntermediateField k Ω) : simpleGenerator w K K := by
  refine ⟨le_rfl, fun s hs => ⟨0, K.zero_mem, isIntegral_zero, ?_, fun x hx => ?_⟩⟩
  · rw [minpoly.zero]
    intro i
    rw [coeff_X]
    split_ifs <;> simp
  · exact ⟨C ⟨x, (hs x hx).1⟩, C 1, mem_integers_coeff_C (hs x hx).2, mem_integers_coeff_C (by simp), by simp, by simp⟩

theorem hasGoodReduction_of_isSimple [CharZero k] (hGS : CohomologicalFlatness.CohomologicallyFlatOfIsSimple.{u}) {K K' : IntermediateField k Ω} (h : simpleGenerator w K K') :
    HasGoodReduction w h.1 := by
  letI := closureAlgebra w K
  letI := closureAlgebra w K'
  letI := valuationRingAlgebra w h.1
  have := isTower_closure w h.1
  exact hGS (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') (of_simpleExtension K K' h)

theorem hasGoodReduction_trans (hGC : CohomologicalFlatness.CohomologicallyFlatStableUnderComposition.{u}) {K K' K'' : IntermediateField k Ω} (h : K ≤ K') (h' : K' ≤ K'')
    (h1 : HasGoodReduction w h) (h2 : HasGoodReduction w h') : HasGoodReduction w (h.trans h') := by
  letI := closureAlgebra w K
  letI := closureAlgebra w K'
  letI := closureAlgebra w K''
  letI := valuationRingAlgebra w h
  letI := valuationRingAlgebra w h'
  letI := valuationRingAlgebra w (h.trans h')
  have := isTower_closure w h
  have := isTower_closure w h'
  have := isTower_closure w (h.trans h')
  have := isTower_integers w h h'
  exact hGC (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w K) (IsAdmissibleExtension w K') (IsAdmissibleExtension w K'') h1 h2

theorem hasGoodReductionInTower [CharZero k] (hGS : CohomologicalFlatness.CohomologicallyFlatOfIsSimple.{u}) (hGC : CohomologicalFlatness.CohomologicallyFlatStableUnderComposition.{u}) : HasGoodReductionInTower (k := k) w := by
  intro K K' h
  induction h with
  | refl => exact hasGoodReduction_of_isSimple hGS (simpleExtension_refl K)
  | step h1 h2 ih => exact hasGoodReduction_trans hGC h1.le h2.1 ih (hasGoodReduction_of_isSimple hGS h2)

theorem exists_mem_of_directed {𝒯 : Set (IntermediateField k Ω)} (hne : 𝒯.Nonempty) (hd : DirectedOn (· ≤ ·) 𝒯) (s : Finset Ω)
    (hs : ∀ x ∈ s, ∃ K ∈ 𝒯, x ∈ K) : ∃ K ∈ 𝒯, ∀ x ∈ s, x ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨K, hK⟩ := hne
    exact ⟨K, hK, by simp⟩
  | insert a s _ ih =>
    obtain ⟨K₁, h1, h1'⟩ := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    obtain ⟨K₂, h2, h2'⟩ := hs a (Finset.mem_insert_self a s)
    obtain ⟨K, hK, l1, l2⟩ := hd K₁ h1 K₂ h2
    refine ⟨K, hK, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact l2 h2'
    · exact l1 (h1' x hx)

theorem hasGoodReductionOnUnion (hT : HasGoodReductionInTower (k := k) w) (hCov : CohomologicalFlatness.CohomologicallyFlatOfCover.{u}) (hEq : CohomologicalFlatness.CohomologicallyFlatOfEquiv.{u}) : HasGoodReductionOnUnion (k := k) w := by
  intro L hL
  obtain ⟨𝒯, hne, hd, h𝒯, hcov⟩ := hL
  letI := closureAlgebra w L
  letI := closureAlgebra w (algClosure L)
  letI := valuationRingAlgebra w (le_closure L)
  have := isTower_closure w (le_closure L)
  refine hCov (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w L) (IsAdmissibleExtension w (algClosure L)) fun S => ?_
  classical
  obtain ⟨K, hK, hS⟩ := exists_mem_of_directed hne hd (S.image fun x : IsAdmissibleExtension w (algClosure L) => ((x : algClosure L) : Ω)) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
    exact hcov _ (y : algClosure L).2)
  obtain ⟨hKt, hKa⟩ := h𝒯 K hK
  have hg := hT L K hKt
  letI := closureAlgebra w K
  letI := valuationRingAlgebra w hKt.le
  have := isTower_closure w hKt.le
  let f : IsAdmissibleExtension w K →ₐ[IsAdmissibleExtension w L] IsAdmissibleExtension w (algClosure L) := { valuationRingHom w hKa with commutes' := fun _ => rfl }
  have hf : Function.Injective f := integersHom_injective w hKa
  refine ⟨f.range, fun a ha => ?_, hEq (valuationRingOfClosure (k := k) w) (IsAdmissibleExtension w L) (IsAdmissibleExtension w K) f.range (AlgEquiv.ofInjective f hf) hg⟩
  exact ⟨⟨⟨((a : algClosure L) : Ω), hS _ (Finset.mem_image_of_mem _ ha)⟩, a.2⟩, rfl⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
