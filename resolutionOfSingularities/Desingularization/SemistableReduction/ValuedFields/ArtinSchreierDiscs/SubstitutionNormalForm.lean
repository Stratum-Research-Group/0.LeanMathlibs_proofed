import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.DivisibilityProjection
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}
  {p : ℕ} [Fact p.Prime] [CharP P p] {F : GlobalFrames.series n P} {i : Fin n}
  {c0 : Fin n → GlobalFrames.series n P} {g : GlobalFrames.series n P}

lemma hasBoundedCoeffs_subst {c : Fin n → GlobalFrames.series n P} (hc : ∀ m, IntegralityCondition (c m) ∧ constantCoeff (c m) = 0)
    {f : GlobalFrames.series n P} (hf : IsBounded f) : IsBounded (subst c f) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨max S 0, norm_coeff_subst_le (fun m => (hc m).2) (fun m => (hc m).1) (le_max_right _ _)
    (fun I => (hS I).trans (le_max_left _ _))⟩

theorem exists_normalForm {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : LargeAction k P) (hF : IsBounded F)
    (hHN : ∀ l I, ‖coeff I (pairing l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖)
    (hc0 : ∀ m, IntegralityCondition (c0 m) ∧ constantCoeff (c0 m) = 0) (hdet : ‖(linearMap c0).det‖ = 1)
    (hg : g ^ p = subst (witness p i) (subst c0 F)) (hgi : coeff (Finsupp.single i 1) g ≠ 0) :
    ∃ (c1 : Fin n → GlobalFrames.series n P) (κ : P) (G1 : GlobalFrames.series n P),
      (∀ m, IntegralityCondition (c1 m) ∧ constantCoeff (c1 m) = 0) ∧ ‖(linearMap c1).det‖ = 1 ∧ κ ≠ 0 ∧ IsBounded G1 ∧
      subst c1 F = κ • X i + G1 ^ p := by
  classical
  have : IsAlgClosed P := hP.ac
  have hpp : p.Prime := Fact.out
  have hp0 : 0 < p := hpp.pos
  have hp2 : 2 ≤ p := hpp.two_le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  set F0 := subst c0 F with hF0
  set κ := coeff (Finsupp.single i 1) F0 with hκdef
  have hκ0 : κ ≠ 0 := by rw [hκdef, norm_le_of_dvd hg]; exact pow_ne_zero _ hgi
  have hnot1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
  have hκF : ‖coeff (Finsupp.single i 1) F‖ ≤ ‖κ‖ := by
    refine norm_vector_le (linearMap c0) (fun j l => (hc0 j).1 _) hdet (fun j => coeff (Finsupp.single j 1) F)
      (norm_nonneg κ) (fun b => ?_) i
    have : ∑ l, coeff (Finsupp.single l 1) F * linearMap c0 l b = coeff (Finsupp.single b 1) F0 := by
      rw [hF0, coeff_linear_subst h0c0]; rfl
    rw [this]
    by_cases hb : b = i
    · rw [hb]
    · rw [dvd_of_norm_lt_one hg (Finsupp.single b 1) b hb (by simpa using hnot1), norm_zero]; exact norm_nonneg _
  have hE : ∀ J, ¬ p ∣ J i → ‖coeff J F0‖ ≤ ‖κ‖ := fun J hJ =>
    dvd_pow_of_dvd hP hF hc0 (norm_nonneg _) (fun l I => (hHN l I).trans hκF) J hJ
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ I, ‖coeff I F0‖ ≤ S := by
    obtain ⟨S, hS⟩ := hasBoundedCoeffs_subst hc0 hF
    exact ⟨max S 0, le_max_right _ _, fun I => (hS I).trans (le_max_left _ _)⟩
  let Q : GlobalFrames.series n P := fun J => if p ∣ J i then coeff J F0 else 0
  have hQc : ∀ J, coeff J Q = if p ∣ J i then coeff J F0 else 0 := fun J => rfl
  let G0 : GlobalFrames.series n P := fun J => projection p hp0 (coeff (p • J) F0)
  have hG0c : ∀ J, coeff J G0 = projection p hp0 (coeff (p • J) F0) := fun J => rfl
  have hG0 : G0 ^ p = Q := by
    ext K
    by_cases hall : ∀ l, p ∣ K l
    · obtain ⟨J, rfl⟩ := exists_smul_of_dvd hp0 K hall
      rw [coeff_pow_smul, hG0c, projection_pow, hQc, if_pos (hall i)]
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      rw [coeff_pow_of_not_dvd p G0 hl, hQc]
      by_cases hKi : p ∣ K i
      · rw [if_pos hKi]
        have hli : l ≠ i := by rintro rfl; exact hl hKi
        exact (dvd_of_norm_lt_one hg K l hli hl).symm
      · rw [if_neg hKi]
  have hG0b : ∀ J, ‖coeff J G0‖ ≤ max 1 S := fun J => norm_projection_le hp0 _ (hS _)
  set R := F0 - Q with hR
  have hRc : ∀ J, coeff J R = if p ∣ J i then 0 else coeff J F0 := by
    intro J; rw [hR, map_sub, hQc]; split_ifs <;> simp
  set φ : GlobalFrames.series n P := κ⁻¹ • R with hφ
  have hφc : ∀ J, coeff J φ = κ⁻¹ * coeff J R := fun J => by rw [hφ, coeff_smul]
  have hφint : IntegralityCondition φ := by
    intro J; rw [hφc, hRc]
    split_ifs with hJ
    · simp
    · rw [norm_mul, norm_inv]
      calc ‖κ‖⁻¹ * ‖coeff J F0‖ ≤ ‖κ‖⁻¹ * ‖κ‖ := mul_le_mul_of_nonneg_left (hE J hJ) (by positivity)
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hκ0)
  have hφ0 : constantCoeff φ = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hφc, hRc, if_pos (by simp), mul_zero]
  have hφlin : ∀ l, coeff (Finsupp.single l 1) φ = if l = i then 1 else 0 := by
    intro l; rw [hφc, hRc]
    by_cases hl : l = i
    · subst hl; rw [if_neg (by simpa using hnot1), if_pos rfl, ← hκdef, inv_mul_cancel₀ hκ0]
    · rw [if_pos (by simp [Finsupp.single_apply, hl]), if_neg hl, mul_zero]
  let χ0 : Fin n → GlobalFrames.series n P := fun l => if l = i then φ else X l
  have hχ0 : ∀ l, IntegralityCondition (χ0 l) ∧ constantCoeff (χ0 l) = 0 := by
    intro l; by_cases hl : l = i
    · simp only [χ0, if_pos hl]; exact ⟨hφint, hφ0⟩
    · simp only [χ0, if_neg hl]; exact ⟨isIntegral_X l, constantCoeff_X l⟩
  have hlinχ0 : linearMap χ0 = 1 := by
    ext l m
    simp only [linearMap, Matrix.of_apply, Matrix.one_apply, χ0]
    by_cases hl : l = i
    · subst hl; rw [if_pos rfl, hφlin]; simp only [eq_comm]
    · rw [if_neg hl, coeff_X]
      by_cases hm : l = m
      · subst hm; simp
      · rw [if_neg hm, if_neg]; intro h; exact hm (Finsupp.single_left_injective one_ne_zero h).symm
  obtain ⟨χ, hχ, hχχ0, -, hLL⟩ := exists_inv χ0 hχ0 (by rw [hlinχ0, Matrix.det_one, norm_one])
  have hlinχ : linearMap χ = 1 := by rwa [hlinχ0, one_mul] at hLL
  have hχφ : subst χ φ = X i := by have := hχχ0 i; simpa [χ0] using this
  have h0χ : ∀ m, constantCoeff (χ m) = 0 := fun m => (hχ m).2
  refine ⟨fun l => subst χ (c0 l), κ, subst χ G0, fun l => ⟨isIntegral_subst h0χ (fun m => (hχ m).1)
    (hc0 l).1, constantCoeff_subst_eq_zero (hasSubst_zero h0χ) h0χ (h0c0 l)⟩, ?_, hκ0,
    hasBoundedCoeffs_subst hχ ⟨max 1 S, hG0b⟩, ?_⟩
  · have : linearMap (fun l => subst χ (c0 l)) = linearMap c0 * linearMap χ := by
      ext l m; simp only [linearMap, Matrix.of_apply, Matrix.mul_apply]; rw [coeff_linear_subst h0χ]
    rw [this, hlinχ, mul_one, hdet]
  · have hdec : F0 = G0 ^ p + κ • φ := by
      rw [hG0, hφ, smul_smul, mul_inv_cancel₀ hκ0, one_smul, hR]; ring
    rw [← subst_comp_subst_apply (hasSubst_zero h0c0) (hasSubst_zero h0χ), ← hF0, hdec,
      ← substAlgHom_apply (hasSubst_zero h0χ), map_add, map_pow, map_smul, substAlgHom_apply,
      substAlgHom_apply, hχφ, add_comm]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ExpansionDerivation
