import Desingularization.SemistableReduction.PthRootSeries.NthRootSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}
  {p : ℕ} [Fact p.Prime] [CharP P p] {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {i : Fin n}
  {c0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}

lemma isBdd_subst {c : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hc : ∀ m, CoeffsNormLeOne (c m) ∧ constantCoeff (c m) = 0)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c f) := by
  obtain ⟨S, hS⟩ := hf
  exact ⟨max S 0, norm_coeff_subst_le (fun m => (hc m).2) (fun m => (hc m).1) (le_max_right _ _)
    (fun I => (hS I).trans (le_max_left _ _))⟩

theorem exists_subst_eq_smul_X_add_pow {k : Type u} [Field k] [Algebra k P] [CharP k p] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F)
    (hHN : ∀ l I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv l F)‖ ≤ ‖coeff (Finsupp.single i 1) F‖)
    (hc0 : ∀ m, CoeffsNormLeOne (c0 m) ∧ constantCoeff (c0 m) = 0) (hdet : ‖(linearPartMatrix c0).det‖ = 1)
    (hg : g ^ p = subst (substPowVar p i) (subst c0 F)) (hgi : coeff (Finsupp.single i 1) g ≠ 0) :
    ∃ (c1 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (κ : P) (G1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P),
      (∀ m, CoeffsNormLeOne (c1 m) ∧ constantCoeff (c1 m) = 0) ∧ ‖(linearPartMatrix c1).det‖ = 1 ∧ κ ≠ 0 ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G1 ∧
      subst c1 F = κ • X i + G1 ^ p := by
  classical
  have : IsAlgClosed P := hP.ac
  have hpp : p.Prime := Fact.out
  have hp0 : 0 < p := hpp.pos
  have hp2 : 2 ≤ p := hpp.two_le
  have h0c0 : ∀ m, constantCoeff (c0 m) = 0 := fun m => (hc0 m).2
  set F0 := subst c0 F with hF0
  set κ := coeff (Finsupp.single i 1) F0 with hκdef
  have hκ0 : κ ≠ 0 := by rw [hκdef, coeff_single_subst_eq_pow_of_pow_eq hg]; exact pow_ne_zero _ hgi
  have hnot1 : ¬ p ∣ 1 := fun h => absurd (Nat.le_of_dvd one_pos h) (by omega)
  have hκF : ‖coeff (Finsupp.single i 1) F‖ ≤ ‖κ‖ := by
    refine norm_le_of_norm_vecMul_le (linearPartMatrix c0) (fun j l => (hc0 j).1 _) hdet (fun j => coeff (Finsupp.single j 1) F)
      (norm_nonneg κ) (fun b => ?_) i
    have : ∑ l, coeff (Finsupp.single l 1) F * linearPartMatrix c0 l b = coeff (Finsupp.single b 1) F0 := by
      rw [hF0, coeff_single_one_subst h0c0]; rfl
    rw [this]
    by_cases hb : b = i
    · rw [hb]
    · rw [coeff_subst_eq_zero_of_not_dvd_of_pow_eq hg (Finsupp.single b 1) b hb (by simpa using hnot1), norm_zero]; exact norm_nonneg _
  have hE : ∀ J, ¬ p ∣ J i → ‖coeff J F0‖ ≤ ‖κ‖ := fun J hJ =>
    norm_coeff_subst_le_of_not_dvd hP hF hc0 (norm_nonneg _) (fun l I => (hHN l I).trans hκF) J hJ
  obtain ⟨S, hS0, hS⟩ : ∃ S : ℝ, 0 ≤ S ∧ ∀ I, ‖coeff I F0‖ ≤ S := by
    obtain ⟨S, hS⟩ := isBdd_subst hc0 hF
    exact ⟨max S 0, le_max_right _ _, fun I => (hS I).trans (le_max_left _ _)⟩
  let Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun J => if p ∣ J i then coeff J F0 else 0
  have hQc : ∀ J, coeff J Q = if p ∣ J i then coeff J F0 else 0 := fun J => rfl
  let G0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun J => nthRoot p hp0 (coeff (p • J) F0)
  have hG0c : ∀ J, coeff J G0 = nthRoot p hp0 (coeff (p • J) F0) := fun J => rfl
  have hG0 : G0 ^ p = Q := by
    ext K
    by_cases hall : ∀ l, p ∣ K l
    · obtain ⟨J, rfl⟩ := exists_smul_eq_of_dvd hp0 K hall
      rw [coeff_smul_index_pow, hG0c, nthRoot_pow, hQc, if_pos (hall i)]
    · push Not at hall
      obtain ⟨l, hl⟩ := hall
      rw [coeff_pow_eq_zero_of_not_dvd p G0 hl, hQc]
      by_cases hKi : p ∣ K i
      · rw [if_pos hKi]
        have hli : l ≠ i := by rintro rfl; exact hl hKi
        exact (coeff_subst_eq_zero_of_not_dvd_of_pow_eq hg K l hli hl).symm
      · rw [if_neg hKi]
  have hG0b : ∀ J, ‖coeff J G0‖ ≤ max 1 S := fun J => norm_nthRoot_le_max hp0 _ (hS _)
  set R := F0 - Q with hR
  have hRc : ∀ J, coeff J R = if p ∣ J i then 0 else coeff J F0 := by
    intro J; rw [hR, map_sub, hQc]; split_ifs <;> simp
  set φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := κ⁻¹ • R with hφ
  have hφc : ∀ J, coeff J φ = κ⁻¹ * coeff J R := fun J => by rw [hφ, coeff_smul]
  have hφint : CoeffsNormLeOne φ := by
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
  let χ0 : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun l => if l = i then φ else X l
  have hχ0 : ∀ l, CoeffsNormLeOne (χ0 l) ∧ constantCoeff (χ0 l) = 0 := by
    intro l; by_cases hl : l = i
    · simp only [χ0, if_pos hl]; exact ⟨hφint, hφ0⟩
    · simp only [χ0, if_neg hl]; exact ⟨coeffsNormLeOne_X l, constantCoeff_X l⟩
  have hlinχ0 : linearPartMatrix χ0 = 1 := by
    ext l m
    simp only [linearPartMatrix, Matrix.of_apply, Matrix.one_apply, χ0]
    by_cases hl : l = i
    · subst hl; rw [if_pos rfl, hφlin]; simp only [eq_comm]
    · rw [if_neg hl, coeff_X]
      by_cases hm : l = m
      · subst hm; simp
      · rw [if_neg hm, if_neg]; intro h; exact hm (Finsupp.single_left_injective one_ne_zero h).symm
  obtain ⟨χ, hχ, hχχ0, -, hLL⟩ := exists_subst_inverse_coeffsNormLeOne χ0 hχ0 (by rw [hlinχ0, Matrix.det_one, norm_one])
  have hlinχ : linearPartMatrix χ = 1 := by rwa [hlinχ0, one_mul] at hLL
  have hχφ : subst χ φ = X i := by have := hχχ0 i; simpa [χ0] using this
  have h0χ : ∀ m, constantCoeff (χ m) = 0 := fun m => (hχ m).2
  refine ⟨fun l => subst χ (c0 l), κ, subst χ G0, fun l => ⟨coeffsNormLeOne_subst h0χ (fun m => (hχ m).1)
    (hc0 l).1, constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_eq_zero h0χ) h0χ (h0c0 l)⟩, ?_, hκ0,
    isBdd_subst hχ ⟨max 1 S, hG0b⟩, ?_⟩
  · have : linearPartMatrix (fun l => subst χ (c0 l)) = linearPartMatrix c0 * linearPartMatrix χ := by
      ext l m; simp only [linearPartMatrix, Matrix.of_apply, Matrix.mul_apply]; rw [coeff_single_one_subst h0χ]
    rw [this, hlinχ, mul_one, hdet]
  · have hdec : F0 = G0 ^ p + κ • φ := by
      rw [hG0, hφ, smul_smul, mul_inv_cancel₀ hκ0, one_smul, hR]; ring
    rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero h0c0) (hasSubst_of_constantCoeff_eq_zero h0χ), ← hF0, hdec,
      ← substAlgHom_apply (hasSubst_of_constantCoeff_eq_zero h0χ), map_add, map_pow, map_smul, substAlgHom_apply,
      substAlgHom_apply, hχφ, add_comm]

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.PowerVariableSubstitution
