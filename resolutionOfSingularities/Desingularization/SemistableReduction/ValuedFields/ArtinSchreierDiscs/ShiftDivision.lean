import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.LevelData
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoefficientwiseLimit
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_shift_add {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f + g) := by
  intro I
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma isIntegral_shift_sub {f g : series j P} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f - g) := by
  intro I
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma isIntegral_shift_X (m : Fin j) : IntegralityCondition (X m : series j P) := ((isInjectiveSubst_X (j := j) (P := P)).1 m).1

lemma shift_subst_zero {a : Fin j → series j P} (ha : HasSubst a) : subst a (0 : series j P) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma shift_coeff_X_mul (m₀ : Fin j) (K : series j P) (I : Fin j →₀ ℕ) :
    coeff (I + Finsupp.single m₀ 1) ((X m₀ : series j P) * K) = coeff I K := by
  rw [X_def, coeff_monomial_mul]
  simp

lemma isIntegral_shift_of_X_mul {m₀ : Fin j} {K : series j P} (h : IntegralityCondition ((X m₀ : series j P) * K)) :
    IntegralityCondition K := by
  intro I
  rw [← shift_coeff_X_mul m₀ K I]
  exact h _

lemma shift_eq_zero_of_X_mul {m₀ : Fin j} {K : series j P} (h : (X m₀ : series j P) * K = 0) :
    K = 0 := by
  ext I
  rw [← shift_coeff_X_mul m₀ K I, h, map_zero, map_zero]

noncomputable def shiftQuotient (m₀ : Fin j) (τ : Fin j → series j P) : Fin j → series j P :=
  fun m => if m = m₀ then (X m₀ : series j P) else X m + X m₀ * τ m

noncomputable def shiftRemainder (m₀ : Fin j) : Fin j → series j P := fun m => if m = m₀ then 0 else X m

variable (m₀ : Fin j) (τ : Fin j → series j P)

lemma shiftQuotient_self : shiftQuotient m₀ τ m₀ = X m₀ := by simp [shiftQuotient]

lemma shiftQuotient_constCoeff (m : Fin j) : constantCoeff (shiftQuotient m₀ τ m) = 0 := by
  unfold shiftQuotient; split_ifs <;> simp

lemma shiftRemainder_constCoeff (m : Fin j) : constantCoeff (shiftRemainder (P := P) m₀ m) = 0 := by
  unfold shiftRemainder; split_ifs <;> simp

lemma shiftQuotient_hasSubst : HasSubst (shiftQuotient m₀ τ) := hasSubst_of_constantCoeff_zero (shiftQuotient_constCoeff m₀ τ)

lemma shiftRemainder_hasSubst : HasSubst (shiftRemainder (P := P) m₀) := hasSubst_of_constantCoeff_zero (shiftRemainder_constCoeff m₀)

lemma isIntegral_shiftQuotient (hτ : ∀ m, IntegralityCondition (τ m)) (m : Fin j) : IntegralityCondition (shiftQuotient m₀ τ m) := by
  unfold shiftQuotient; split_ifs
  · exact isIntegral_shift_X _
  · exact isIntegral_shift_add (isIntegral_shift_X _) (IntegralSubstitution.isIntegral_mul (isIntegral_shift_X _) (hτ m))

lemma shiftRemainder_shiftQuotient (G : series j P) :
    subst (shiftRemainder (P := P) m₀) (subst (shiftQuotient m₀ τ) G) = subst (shiftRemainder m₀) G := by
  rw [subst_comp_subst_apply (shiftQuotient_hasSubst m₀ τ) (shiftRemainder_hasSubst m₀)]
  congr 1
  funext m
  by_cases h : m = m₀
  · subst h
    rw [shiftQuotient_self, subst_X (shiftRemainder_hasSubst _)]
  · simp only [shiftQuotient, if_neg h]
    rw [subst_add (shiftRemainder_hasSubst m₀), subst_mul (shiftRemainder_hasSubst m₀), subst_X (shiftRemainder_hasSubst m₀),
      subst_X (shiftRemainder_hasSubst m₀)]
    simp [shiftRemainder, h]

lemma shiftRemainder_coeff (H : series j P) (I : Fin j →₀ ℕ) (hI : I m₀ = 0) :
    coeff I (subst (shiftRemainder (P := P) m₀) H) = coeff I H := by
  classical
  rw [coeff_subst (shiftRemainder_hasSubst m₀)]
  have key : ∀ d : Fin j →₀ ℕ,
      coeff I (d.prod fun s e => (shiftRemainder (P := P) m₀ s) ^ e) = if d = I then 1 else 0 := by
    intro d
    by_cases hd : d m₀ = 0
    · have h1 : (d.prod fun s e => (shiftRemainder (P := P) m₀ s) ^ e) =
          d.prod fun s e => (X s : series j P) ^ e := by
        apply Finsupp.prod_congr
        intro s hs
        have : s ≠ m₀ := by rintro rfl; exact (Finsupp.mem_support_iff.1 hs) hd
        simp [shiftRemainder, this]
      rw [h1, ← MvPowerSeries.monomial_one_eq, coeff_monomial]
      by_cases h : d = I
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    · have hz : (d.prod fun s e => (shiftRemainder (P := P) m₀ s) ^ e) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hd)
        simp [shiftRemainder, zero_pow hd]
      have hne : d ≠ I := by rintro rfl; exact hd hI
      rw [hz, map_zero, if_neg hne]
  simp_rw [key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl]

lemma shift_dvd_of_shiftRemainder (H : series j P) : (X m₀ : series j P) ∣ H - subst (shiftRemainder m₀) H := by
  rw [X_dvd_iff]
  intro I hI
  rw [map_sub, shiftRemainder_coeff m₀ H I hI, sub_self]

lemma shiftQuotient_pow_injective (k : ℕ) :
    ∀ G : series j P, subst (shiftQuotient m₀ τ) G = 0 → (X m₀ : series j P) ^ k ∣ G := by
  induction k with
  | zero => intro G _; simp
  | succ k ih =>
    intro G hG
    obtain ⟨G₁, hG₁⟩ := shift_dvd_of_shiftRemainder m₀ G
    have h0 : subst (shiftRemainder (P := P) m₀) G = 0 := by
      rw [← shiftRemainder_shiftQuotient m₀ τ G, hG, shift_subst_zero (shiftRemainder_hasSubst m₀)]
    rw [h0, sub_zero] at hG₁
    have h1 : subst (shiftQuotient m₀ τ) G₁ = 0 := by
      apply shift_eq_zero_of_X_mul (m₀ := m₀)
      have h2 := hG
      rw [hG₁, subst_mul (shiftQuotient_hasSubst m₀ τ), subst_X (shiftQuotient_hasSubst m₀ τ), shiftQuotient_self] at h2
      exact h2
    obtain ⟨K, hK⟩ := ih G₁ h1
    exact ⟨K, by rw [hG₁, hK, pow_succ]; ring⟩

lemma shiftQuotient_injective (G : series j P) (hG : subst (shiftQuotient m₀ τ) G = 0) : G = 0 := by
  ext I
  rw [map_zero]
  exact X_pow_dvd_iff.1 (shiftQuotient_pow_injective m₀ τ (I m₀ + 1) G hG) I (Nat.lt_succ_self _)

lemma shiftQuotient_succ (hτ : ∀ m, IntegralityCondition (τ m)) (F : series j P) (hF : IntegralityCondition F) :
    ∃ F₁ : series j P, IntegralityCondition F₁ ∧ F = subst (shiftQuotient m₀ τ) F + X m₀ * F₁ := by
  have hdvd : (X m₀ : series j P) ∣ F - subst (shiftQuotient m₀ τ) F := by
    have h1 := shift_dvd_of_shiftRemainder m₀ F
    have h2 := shift_dvd_of_shiftRemainder m₀ (subst (shiftQuotient m₀ τ) F)
    rw [shiftRemainder_shiftQuotient] at h2
    have h3 := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at h3
  obtain ⟨F₁, h⟩ := hdvd
  refine ⟨F₁, isIntegral_shift_of_X_mul (m₀ := m₀) ?_, by rw [← h]; ring⟩
  rw [← h]
  exact isIntegral_shift_sub hF (isIntegral_subst _ (fun m => ⟨isIntegral_shiftQuotient m₀ τ hτ m, shiftQuotient_constCoeff m₀ τ m⟩) F hF)

lemma shiftQuotient_surjective (hτ : ∀ m, IntegralityCondition (τ m)) (F : series j P) (hF : IntegralityCondition F) :
    ∃ G : series j P, IntegralityCondition G ∧ subst (shiftQuotient m₀ τ) G = F := by
  classical
  have hq := shiftQuotient_hasSubst m₀ τ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℕ → series j P, r 0 = F ∧
      ∀ n, IntegralityCondition (r n) ∧ r n = subst (shiftQuotient m₀ τ) (r n) + X m₀ * r (n + 1) := by
    let φ : series j P → series j P := fun H =>
      if h : IntegralityCondition H then Classical.choose (shiftQuotient_succ m₀ τ hτ H h) else 0
    have hφ : ∀ H, IntegralityCondition H → IntegralityCondition (φ H) ∧ H = subst (shiftQuotient m₀ τ) H + X m₀ * φ H := by
      intro H hH
      simp only [φ, dif_pos hH]
      exact Classical.choose_spec (shiftQuotient_succ m₀ τ hτ H hH)
    have hint : ∀ n, IntegralityCondition (φ^[n] F) := by
      intro n
      induction n with
      | zero => exact hF
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hφ _ ih).1
    refine ⟨fun n => φ^[n] F, rfl, fun n => ⟨hint n, ?_⟩⟩
    simp only
    rw [Function.iterate_succ_apply']
    exact (hφ _ (hint n)).2
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → series j P, s 0 = 0 ∧
      ∀ l, s (l + 1) = s l + X m₀ ^ l * r l :=
    ⟨fun l => ∑ n ∈ Finset.range l, (X m₀ : series j P) ^ n * r n, by simp,
      fun l => Finset.sum_range_succ _ _⟩
  have hsint : ∀ l, IntegralityCondition (s l) := by
    intro l
    induction l with
    | zero => rw [hs0]; intro I; simp
    | succ l ih =>
      rw [hs]
      exact isIntegral_shift_add ih
        (IntegralSubstitution.isIntegral_mul (IntegralSubstitution.isIntegral_pow (isIntegral_shift_X m₀) l) (hr l).1)
  have htel : ∀ l, F = subst (shiftQuotient m₀ τ) (s l) + X m₀ ^ l * r l := by
    intro l
    induction l with
    | zero => rw [hs0, shift_subst_zero hq, hr0]; ring
    | succ l ih =>
      rw [hs, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shiftQuotient_self]
      conv_lhs => rw [ih, (hr l).2]
      ring
  have hvan : ∀ (l : ℕ) (H : series j P) (I : Fin j →₀ ℕ), I m₀ < l →
      coeff I ((X m₀ : series j P) ^ l * H) = 0 :=
    fun l H I hI => X_pow_dvd_iff.1 ⟨H, rfl⟩ I hI
  have hstab : ∀ (I : Fin j →₀ ℕ) (n : ℕ),
      coeff I (s (I m₀ + 1 + n)) = coeff I (s (I m₀ + 1)) := by
    intro I n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, hs, map_add, hvan _ _ _ (by omega), add_zero, ih]
  let G : series j P := fun I => coeff I (s (I m₀ + 1))
  have hG : ∀ I, coeff I G = coeff I (s (I m₀ + 1)) := fun _ => rfl
  refine ⟨G, fun I => by rw [hG]; exact hsint _ I, ?_⟩
  ext I
  have hdiv : (X m₀ : series j P) ^ (I m₀ + 1) ∣ G - s (I m₀ + 1) := by
    rw [X_pow_dvd_iff]
    intro J hJ
    obtain ⟨n, hn⟩ : ∃ n, I m₀ + 1 = J m₀ + 1 + n := ⟨I m₀ - J m₀, by omega⟩
    rw [map_sub, hG, hn, hstab, sub_self]
  obtain ⟨R, hR⟩ := hdiv
  rw [sub_eq_iff_eq_add] at hR
  rw [hR, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shiftQuotient_self, map_add,
    hvan _ _ _ (Nat.lt_succ_self _), zero_add]
  conv_rhs => rw [htel (I m₀ + 1)]
  rw [map_add, hvan _ _ _ (Nat.lt_succ_self _), add_zero]

end

theorem coord_shear {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {T : series j P →ₐ[P] MvPowerSeries (Fin j) (series j P)} {i : Fin j} {p N : ℕ}
    (e : Fin j → series j P) (he : coordinateFunction T i p N e) (m₀ : Fin j) (τ : Fin j → series j P)
    (hτ : ∀ m, IntegralityCondition (τ m)) :
    coordinateFunction T i p N (fun m => subst e (if m = m₀ then (X m₀ : series j P) else X m + X m₀ * τ m)) := by
  have hq := shiftQuotient_hasSubst m₀ τ
  have hqi : ∀ m, IntegralityCondition (shiftQuotient m₀ τ m) ∧ constantCoeff (shiftQuotient m₀ τ m) = 0 :=
    fun m => ⟨isIntegral_shiftQuotient m₀ τ hτ m, shiftQuotient_constCoeff m₀ τ m⟩
  have he' : HasSubst e := hasSubst_of_constantCoeff e he.1.1
  change coordinateFunction T i p N (fun m => subst e (shiftQuotient m₀ τ m))
  have hcomp : ∀ g : series j P,
      subst (fun m => subst e (shiftQuotient m₀ τ m)) g = subst e (subst (shiftQuotient m₀ τ) g) :=
    fun g => (subst_comp_subst_apply hq he' g).symm
  choose Λ hΛ using fun m => shiftQuotient_surjective m₀ τ hτ (X m : series j P) (isIntegral_shift_X (P := P) m)
  have hΛcc : ∀ m, constantCoeff (Λ m) = 0 := by
    intro m
    have h1 := constantCoeff_subst (shiftQuotient_constCoeff m₀ τ) (Λ m)
    rw [(hΛ m).2] at h1
    simpa using h1.symm
  have hΛs : HasSubst Λ := hasSubst_of_constantCoeff_zero hΛcc
  have hinv : ∀ m, subst Λ (shiftQuotient m₀ τ m) = X m := by
    intro m
    have h1 : subst (shiftQuotient m₀ τ) (subst Λ (shiftQuotient m₀ τ m) - X m) = 0 := by
      rw [subst_sub hq, subst_comp_subst_apply hΛs hq,
        show (fun s => subst (shiftQuotient m₀ τ) (Λ s)) = (X : Fin j → series j P) from
          funext fun s => (hΛ s).2,
        subst_self, subst_X hq]
      simp
    exact sub_eq_zero.1 (shiftQuotient_injective m₀ τ _ h1)
  have hcq : Desingularization.SemistableReduction.RegularModels.UniversalSplitting.ComparisonInjective (shiftQuotient m₀ τ) :=
    isInjectiveSubst_of_leftInverse _ Λ hqi (fun m => ⟨(hΛ m).1, hΛcc m⟩) hinv
  refine ⟨isInjectiveSubst_comp he.1 hcq, fun g hg => ?_, fun f hf => ?_⟩
  · rw [hcomp]
    exact he.2.1 _ (isIntegral_subst _ hqi g hg)
  · obtain ⟨F, hF, rfl⟩ := he.2.2 f hf
    obtain ⟨G, hG, hShiftQuotientEq⟩ := shiftQuotient_surjective m₀ τ hτ F hF
    exact ⟨G, hG, by rw [hcomp, hShiftQuotientEq]⟩

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HasseDerivatives
