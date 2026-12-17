import Desingularization.SemistableReduction.EquivariantFamilies.GaussTupleEvaluation
open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.ShiftAction
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation

universe u

variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F]
  {N : ℕ}

theorem norm_prod_pow_pos {b : Fin N → F} {ρ : Fin N → ℝ≥0} (hb : ∀ i, ‖b i‖ = ρ i)
    (hρ : ∀ i, 0 < ρ i) (d : Fin N →₀ ℕ) : 0 < ‖∏ i, b i ^ d i‖ := by
  rw [norm_prod]
  refine Finset.prod_pos fun i _ => ?_
  rw [norm_pow, hb]
  exact pow_pos (by exact_mod_cast hρ i) _

theorem eval₂Hom_injective_of_isGaussTuple {L : IntermediateField k F} {Q : L →ₐ[k] F} {b : Fin N → F}
    {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) Q b ρ) (hρ : ∀ i, 0 < ρ i) :
    Function.Injective (eval₂Hom (Q : L →+* F) b) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  ext d
  have h1 := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p d
  rw [show eval₂ (Q : L →+* F) b p = 0 from hp, norm_zero] at h1
  have h2 := norm_prod_pow_pos (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1 hρ d
  have h3 : ‖Q (p.coeff d)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (Q (p.coeff d))]) (norm_nonneg _)
  rw [norm_eq_zero] at h3
  have h4 := (map_eq_zero_iff (Q : L →+* F) (Q : L →+* F).injective).1 h3
  simp [h4]

theorem isGaussTuple_comp_isometry {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) {ρ : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation F) L.val b ρ) (χ : M →ₐ[k] F)
    (hχ : ∀ x, ‖χ x‖ = ‖(x : F)‖) :
    IsGaussTuple (normValuation F) (χ.comp (IntermediateField.inclusion hM1)) (fun i => χ ⟨b i, hM2 i⟩) ρ := by
  have hb : ∀ i, ‖χ ⟨b i, hM2 i⟩‖ = ‖b i‖ := fun i => hχ _
  refine isGaussTuple_of_norm (fun i => (hb i).trans ((norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1 i)) fun p d => ?_
  rw [← apply_evalTupleInto hM1 hM2, hχ, coe_evalTupleInto, AlgHom.comp_apply, hχ]
  have := (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).2 p d
  convert this using 2
  all_goals first | rfl | (rw [norm_prod, norm_prod]; simp [norm_pow, hb])

theorem exists_isometric_extension_of_isGaussTuple {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) {ρ : Fin N → ℝ≥0}
    (hρ : ∀ i, 0 < ρ i) (hG : IsGaussTuple (normValuation F) L.val b ρ) {φ : L →ₐ[k] F}
    (hφ : ∀ x, ‖φ x‖ = ‖(x : F)‖) {b' : Fin N → F} (hG' : IsGaussTuple (normValuation F) φ b' ρ) :
    ∃ ψ : M →ₐ[k] F, (∀ x : L, ψ (IntermediateField.inclusion hM1 x) = φ x) ∧
      (∀ i, ψ ⟨b i, hM2 i⟩ = b' i) ∧ ∀ x, ‖ψ x‖ = ‖(x : F)‖ := by
  classical
  let R := MvPolynomial (Fin N) L
  let ι := evalTupleInto hM1 hM2
  have hι : Function.Injective ι := by
    intro p q h
    apply eval₂Hom_injective_of_isGaussTuple hG hρ
    simp only [coe_eval₂Hom]
    rw [← coe_evalTupleInto hM1 hM2, ← coe_evalTupleInto hM1 hM2]
    exact congrArg _ h
  have hβ0 := eval₂Hom_injective_of_isGaussTuple hG' hρ
  let α : FractionRing R →+* M := IsFractionRing.lift hι
  let β : FractionRing R →+* F := IsFractionRing.lift hβ0
  have hα : ∀ p, α (algebraMap R _ p) = ι p := IsFractionRing.lift_algebraMap hι
  have hβ : ∀ p, β (algebraMap R _ p) = eval₂ (φ : L →+* F) b' p :=
    IsFractionRing.lift_algebraMap hβ0
  have hsurj : Function.Surjective α := fun x => by
    obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleInto_div hM1 hM2 hM3 x
    exact ⟨algebraMap R _ p / algebraMap R _ q, by rw [map_div₀, hα, hα]⟩
  let e : FractionRing R ≃+* M := RingEquiv.ofBijective α ⟨α.injective, hsurj⟩
  have he : ∀ z, e z = α z := fun _ => rfl
  let ψ0 : M →+* F := β.comp e.symm.toRingHom
  have hψ0 : ∀ z, ψ0 (α z) = β z := fun z => by
    change β (e.symm (α z)) = β z
    rw [← he, e.symm_apply_apply]
  have hψι : ∀ p, ψ0 (ι p) = eval₂ (φ : L →+* F) b' p := fun p => by
    rw [← hα, hψ0, hβ]
  have hincl : ∀ x : L, ψ0 (IntermediateField.inclusion hM1 x) = φ x := fun x => by
    have : ι (C x) = IntermediateField.inclusion hM1 x := by simp [ι, evalTupleInto]
    rw [← this, hψι, eval₂_C]
    rfl
  have hnorm : ∀ p, ‖eval₂ (φ : L →+* F) b' p‖ = ‖((ι p : M) : F)‖ := fun p => by
    rw [coe_evalTupleInto]
    exact le_antisymm (norm_eval₂_le_of_norm_coeff_eq (norm_eq_and_norm_coeff_le_of_isGaussTuple hG').1 hG (fun c => hφ c) p)
      (norm_eval₂_le_of_norm_coeff_eq (norm_eq_and_norm_coeff_le_of_isGaussTuple hG).1 hG' (fun c => (hφ c).symm) p)
  refine ⟨⟨ψ0, fun c => ?_⟩, hincl, fun i => ?_, fun x => ?_⟩
  · change ψ0 (algebraMap k M c) = algebraMap k F c
    have : algebraMap k M c = IntermediateField.inclusion hM1 (algebraMap k L c) := by
      ext; simp
    rw [this, hincl, AlgHom.commutes]
  · have : ι (X i) = ⟨b i, hM2 i⟩ := by simp [ι, evalTupleInto]
    change ψ0 _ = _
    rw [← this, hψι, eval₂_X]
  · obtain ⟨z, rfl⟩ := hsurj x
    change ‖ψ0 (α z)‖ = _
    rw [hψ0]
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hβ, hβ, hα, hα, IntermediateField.coe_div, norm_div, norm_div,
      hnorm, hnorm]

theorem sameGraded_of_isGaussTuple_of_eq_on_tuple {L M : IntermediateField k F} (hM1 : L ≤ M) {b : Fin N → F}
    (hM2 : ∀ i, b i ∈ M) (hM3 : M ≤ L ⊔ adjoin k (range b)) {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) {χ₁ χ₂ : M →ₐ[k] F} (hχ : ∀ x, ‖χ₁ x‖ = ‖(x : F)‖)
    (hL : Desingularization.AbsorbingWords.SameGraded (χ₁.comp (IntermediateField.inclusion hM1)) (χ₂.comp (IntermediateField.inclusion hM1)))
    (hb : ∀ i, χ₁ ⟨b i, hM2 i⟩ = χ₂ ⟨b i, hM2 i⟩) : Desingularization.AbsorbingWords.SameGraded χ₁ χ₂ := by
  have hG1 := isGaussTuple_comp_isometry hM1 hM2 hG χ₁ hχ
  have hp : ∀ p, ‖χ₂ (evalTupleInto hM1 hM2 p) - χ₁ (evalTupleInto hM1 hM2 p)‖ < ‖χ₁ (evalTupleInto hM1 hM2 p)‖ ∨
      χ₂ (evalTupleInto hM1 hM2 p) = χ₁ (evalTupleInto hM1 hM2 p) := fun p => by
    rw [apply_evalTupleInto, apply_evalTupleInto]
    simp only [← hb]
    exact norm_eval₂_sub_lt_or_eq_of_sameGraded hL hG1 p
  intro x hx
  obtain ⟨p, q, rfl⟩ := exists_eq_evalTupleInto_div hM1 hM2 hM3 x
  have hq : evalTupleInto hM1 hM2 q ≠ 0 := by rintro h; simp [h] at hx
  have hp0 : evalTupleInto hM1 hM2 p ≠ 0 := by rintro h; simp [h] at hx
  have h1 : χ₁ (evalTupleInto hM1 hM2 p) ≠ 0 := by simpa using hp0
  have h2 : χ₁ (evalTupleInto hM1 hM2 q) ≠ 0 := by simpa using hq
  rw [map_div₀, map_div₀]
  rcases hp p with hp' | hp' <;> rcases hp q with hq' | hq'
  · exact norm_div_sub_div_lt_of_norm_sub_lt hp' hq'
  · rw [hq']; exact norm_div_sub_div_lt_of_norm_sub_lt hp' (by simpa using norm_pos_iff.2 h2)
  · rw [hp']; exact norm_div_sub_div_lt_of_norm_sub_lt (by simpa using norm_pos_iff.2 h1) hq'
  · rw [hp', hq']; simpa using norm_pos_iff.2 (div_ne_zero h1 h2)

end Desingularization.SemistableReduction.EquivariantActions.ShiftAction
