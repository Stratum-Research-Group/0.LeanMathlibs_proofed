import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedNaturalPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ZeroSectionQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom

theorem exists_fieldHom_comp_eq_of_injective {P K' L : Type*} [CommRing P] [IsDomain P] [Field K'] [Field L] (ρ : P →+* K')
    (hρ : Function.Injective ρ) (hgen : ∀ s : Subfield K', Set.range ρ ⊆ s → s = ⊤) (t : P →+* L)
    (ht : Function.Injective t) : ∃ T : K' →+* L, ∀ y, T (ρ y) = t y := by
  let F := FractionRing P
  let ρe : F →+* K' := IsFractionRing.lift hρ
  have hρe : Function.Surjective ρe := by
    have h1 : ρe.fieldRange = ⊤ := by
      apply hgen
      rintro _ ⟨y, rfl⟩
      exact ⟨algebraMap P F y, IsFractionRing.lift_algebraMap hρ y⟩
    intro x
    have hx : x ∈ ρe.fieldRange := by rw [h1]; trivial
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨a, ha⟩
  let E : F ≃+* K' := RingEquiv.ofBijective ρe ⟨ρe.injective, hρe⟩
  refine ⟨(IsFractionRing.lift ht : F →+* L).comp E.symm.toRingHom, fun y => ?_⟩
  have hE : E.symm (ρ y) = algebraMap P F y := by
    rw [RingEquiv.symm_apply_eq]
    exact (IsFractionRing.lift_algebraMap hρ y).symm
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hE,
    IsFractionRing.lift_algebraMap]

noncomputable def evalVar {k K K' : Type*} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] (A : Subalgebra k K)
    {l : ℕ} (v : Fin l → K') : MvPolynomial (Fin l) A →+* K' :=
  MvPolynomial.eval₂Hom ((algebraMap K K').comp A.val.toRingHom) v

theorem evalVar_injective {k K K' : Type*} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] (A : Subalgebra k K)
    {l : ℕ} (v : Fin l → K') (hv : AlgebraicIndependent K v) : Function.Injective (evalVar A v) := by
  have h : ∀ y, evalVar A v y = MvPolynomial.aeval v (MvPolynomial.map A.val.toRingHom y) := by
    intro y
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  intro y z hyz
  rw [h, h] at hyz
  exact MvPolynomial.map_injective _ Subtype.val_injective (hv hyz)

theorem eq_top_of_range_evalVar_subset {k K K' : Type*} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra K K'] (A : Subalgebra k K)
    {l : ℕ} (v : Fin l → K') (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b)
    (hgen : IntermediateField.adjoin K (Set.range v) = ⊤) :
    ∀ s : Subfield K', Set.range (evalVar A v) ⊆ s → s = ⊤ := by
  intro s hs
  have hK : ∀ x : K, algebraMap K K' x ∈ s := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hA x
    have h1 : algebraMap K K' a ∈ s := hs ⟨MvPolynomial.C ⟨a, ha⟩, by simp [evalVar]⟩
    have h2 : algebraMap K K' b ∈ s := hs ⟨MvPolynomial.C ⟨b, hb⟩, by simp [evalVar]⟩
    rw [map_div₀]
    exact s.div_mem h1 h2
  let s' : IntermediateField K K' := s.toIntermediateField hK
  have hle : IntermediateField.adjoin K (Set.range v) ≤ s' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hs ⟨MvPolynomial.X a, by simp [evalVar]⟩
  rw [hgen] at hle
  rw [eq_top_iff]
  intro x _
  exact hle (IntermediateField.mem_top (x := x))

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionFieldHom
