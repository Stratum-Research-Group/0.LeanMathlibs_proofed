import Desingularization.SemistableReduction.InitialFrames.CoefficientSolutions

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
open Polynomial

section
variable {P : Type u} [Field P]

theorem range_algebraMap_subfield (S : Subfield P) : Set.range (algebraMap S P) = S := by
  ext x; constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem range_algebraMap_intermediateField {F : Type*} [Field F] [Algebra F P] (S : IntermediateField F P) :
    Set.range (algebraMap S P) = S := by
  ext x; constructor
  · rintro ⟨x, rfl⟩; exact x.2
  · intro hx; exact ⟨⟨x, hx⟩, rfl⟩

theorem exists_map_eq_of_coeff_mem_range {F : Type*} [Field F] [Algebra F P] (f : P[X])
    (hf : ∀ i, f.coeff i ∈ Set.range (algebraMap F P)) : ∃ f' : F[X], f'.map (algebraMap F P) = f :=
  (mem_lifts f).1 ((lifts_iff_coeff_lifts f).2 hf)

theorem isSeparable_of_separable_eval_eq_zero {F : Type*} [Field F] [Algebra F P] {x : P} (f : P[X]) (hs : f.Separable)
    (hc : ∀ i, f.coeff i ∈ Set.range (algebraMap F P)) (hx : f.eval x = 0) : IsSeparable F x := by
  obtain ⟨f', rfl⟩ := exists_map_eq_of_coeff_mem_range f hc
  have hs' : f'.Separable := (separable_map _).1 hs
  have h0 : aeval x f' = 0 := by rw [aeval_def, eval₂_eq_eval_map]; exact hx
  exact hs'.of_dvd (minpoly.dvd F x h0)

theorem isIntegral_of_monic_eval_eq_zero {F : Type*} [Field F] [Algebra F P] {x : P} (f : P[X]) (hm : f.Monic)
    (hc : ∀ i, f.coeff i ∈ Set.range (algebraMap F P)) (hx : f.eval x = 0) : IsIntegral F x := by
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts f).2 hc) hm
  refine ⟨q, hqm, ?_⟩
  rw [eval₂_eq_eval_map, hq, hx]

theorem isAlgebraic_of_eval_eq_zero {F : Type*} [Field F] [Algebra F P] {x : P} (f : P[X]) (hn : f ≠ 0)
    (hc : ∀ i, f.coeff i ∈ Set.range (algebraMap F P)) (hx : f.eval x = 0) : IsAlgebraic F x := by
  obtain ⟨f', rfl⟩ := exists_map_eq_of_coeff_mem_range f hc
  refine ⟨f', fun h => hn (by rw [h, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]; exact hx

theorem exists_monic_separable_eval_eq_zero_of_isSeparable {F : Type*} [Field F] [Algebra F P] {x : P} (h : IsSeparable F x) :
    ∃ f : P[X], f.Monic ∧ f.Separable ∧ (∀ i, f.coeff i ∈ Set.range (algebraMap F P)) ∧
      f.eval x = 0 :=
  ⟨(minpoly F x).map (algebraMap F P), (minpoly.monic h.isIntegral).map _,
    (separable_map _).2 h, fun i => by rw [coeff_map]; exact ⟨_, rfl⟩,
    by rw [eval_map, ← aeval_def, minpoly.aeval]⟩

theorem exists_monic_eval_eq_zero_of_isIntegral {F : Type*} [Field F] [Algebra F P] {x : P} (h : IsIntegral F x) :
    ∃ f : P[X], f.Monic ∧ (∀ i, f.coeff i ∈ Set.range (algebraMap F P)) ∧ f.eval x = 0 :=
  ⟨(minpoly F x).map (algebraMap F P), (minpoly.monic h).map _,
    fun i => by rw [coeff_map]; exact ⟨_, rfl⟩, by rw [eval_map, ← aeval_def, minpoly.aeval]⟩

theorem algebraicIndependent_of_algebraMap_mem_range {ι : Type*} (y : ι → P) (F₁ F₂ : Type*) [Field F₁] [Field F₂] [Algebra F₁ P]
    [Algebra F₂ P] (hle : ∀ x : F₂, algebraMap F₂ P x ∈ Set.range (algebraMap F₁ P))
    (h : AlgebraicIndependent F₁ y) : AlgebraicIndependent F₂ y := by
  classical
  have hinj := (algebraMap F₁ P).injective
  let e : F₁ ≃+* (algebraMap F₁ P).range := RingEquiv.ofBijective (algebraMap F₁ P).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), (algebraMap F₁ P).rangeRestrict_surjective⟩
  let φ : F₂ →+* F₁ := e.symm.toRingHom.comp ((algebraMap F₂ P).codRestrict _ fun x => hle x)
  have hφ : ∀ x, algebraMap F₁ P (φ x) = algebraMap F₂ P x := by
    intro x
    have := congrArg Subtype.val (e.apply_symm_apply ⟨algebraMap F₂ P x, hle x⟩)
    exact this
  rw [algebraicIndependent_iff] at h ⊢
  intro q hq
  have h1 : q.map φ = 0 := by
    apply h
    have hc : (algebraMap F₁ P).comp φ = algebraMap F₂ P := RingHom.ext hφ
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hc]
    rw [MvPolynomial.aeval_def] at hq
    exact hq
  exact MvPolynomial.map_injective φ φ.injective (by rw [h1, map_zero])

end
end Desingularization.SemistableReduction.AffinoidFrames.SeparableRelations
