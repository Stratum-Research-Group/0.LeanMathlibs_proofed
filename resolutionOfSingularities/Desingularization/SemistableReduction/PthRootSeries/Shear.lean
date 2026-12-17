import Desingularization.SemistableReduction.PthRootSeries.LevelCoordinates
import Desingularization.SemistableReduction.PthRootSeries.DegreewiseLimit
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffsNormLeOne_add_of_coeffsNormLeOne {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f + g) := by
  intro I
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffsNormLeOne_sub_of_coeffsNormLeOne {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffsNormLeOne f) (hg : CoeffsNormLeOne g) : CoeffsNormLeOne (f - g) := by
  intro I
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma coeffsNormLeOne_X_var (m : Fin j) : CoeffsNormLeOne (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ((isCoeffwiseInjectiveSubst_X (j := j) (P := P)).1 m).1

lemma subst_zero {a : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : HasSubst a) : subst a (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma coeff_add_single_X_mul (m₀ : Fin j) (K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff (I + Finsupp.single m₀ 1) ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K) = coeff I K := by
  rw [X_def, coeff_monomial_mul]
  simp

lemma coeffsNormLeOne_of_X_mul {m₀ : Fin j} {K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : CoeffsNormLeOne ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K)) : CoeffsNormLeOne K := by
  intro I
  rw [← coeff_add_single_X_mul m₀ K I]
  exact h _

lemma eq_zero_of_X_mul_eq_zero {m₀ : Fin j} {K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K = 0) : K = 0 := by
  ext I
  rw [← coeff_add_single_X_mul m₀ K I, h, map_zero, map_zero]

noncomputable def shear (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => if m = m₀ then (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X m₀ * τ m

noncomputable def setVarZero (m₀ : Fin j) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => if m = m₀ then 0 else X m

variable (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma shear_self : shear m₀ τ m₀ = X m₀ := by simp [shear]

lemma constantCoeff_shear (m : Fin j) : constantCoeff (shear m₀ τ m) = 0 := by
  unfold shear; split_ifs <;> simp

lemma constantCoeff_setVarZero (m : Fin j) : constantCoeff (setVarZero (P := P) m₀ m) = 0 := by
  unfold setVarZero; split_ifs <;> simp

lemma hasSubst_shear : HasSubst (shear m₀ τ) := hasSubst_of_constantCoeff_zero (constantCoeff_shear m₀ τ)

lemma hasSubst_setVarZero : HasSubst (setVarZero (P := P) m₀) := hasSubst_of_constantCoeff_zero (constantCoeff_setVarZero m₀)

lemma coeffsNormLeOne_shear (hτ : ∀ m, CoeffsNormLeOne (τ m)) (m : Fin j) : CoeffsNormLeOne (shear m₀ τ m) := by
  unfold shear; split_ifs
  · exact coeffsNormLeOne_X_var _
  · exact coeffsNormLeOne_add_of_coeffsNormLeOne (coeffsNormLeOne_X_var _) (CoeffsNormLeOneSubstitution.coeffsNormLeOne_mul (coeffsNormLeOne_X_var _) (hτ m))

lemma subst_setVarZero_subst_shear (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst (setVarZero (P := P) m₀) (subst (shear m₀ τ) G) = subst (setVarZero m₀) G := by
  rw [subst_comp_subst_apply (hasSubst_shear m₀ τ) (hasSubst_setVarZero m₀)]
  congr 1
  funext m
  by_cases h : m = m₀
  · subst h
    rw [shear_self, subst_X (hasSubst_setVarZero _)]
  · simp only [shear, if_neg h]
    rw [subst_add (hasSubst_setVarZero m₀), subst_mul (hasSubst_setVarZero m₀), subst_X (hasSubst_setVarZero m₀), subst_X (hasSubst_setVarZero m₀)]
    simp [setVarZero, h]

lemma coeff_subst_setVarZero_of_eq_zero (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) (hI : I m₀ = 0) :
    coeff I (subst (setVarZero (P := P) m₀) H) = coeff I H := by
  classical
  rw [coeff_subst (hasSubst_setVarZero m₀)]
  have key : ∀ d : Fin j →₀ ℕ,
      coeff I (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = if d = I then 1 else 0 := by
    intro d
    by_cases hd : d m₀ = 0
    · have h1 : (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = d.prod fun s e => (X s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ e := by
        apply Finsupp.prod_congr
        intro s hs
        have : s ≠ m₀ := by rintro rfl; exact (Finsupp.mem_support_iff.1 hs) hd
        simp [setVarZero, this]
      rw [h1, ← MvPowerSeries.monomial_one_eq, coeff_monomial]
      by_cases h : d = I
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    · have hz : (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hd)
        simp [setVarZero, zero_pow hd]
      have hne : d ≠ I := by rintro rfl; exact hd hI
      rw [hz, map_zero, if_neg hne]
  simp_rw [key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl]

lemma X_dvd_sub_subst_setVarZero (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∣ H - subst (setVarZero m₀) H := by
  rw [X_dvd_iff]
  intro I hI
  rw [map_sub, coeff_subst_setVarZero_of_eq_zero m₀ H I hI, sub_self]

lemma X_pow_dvd_of_subst_shear_eq_zero (k : ℕ) : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst (shear m₀ τ) G = 0 → (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ k ∣ G := by
  induction k with
  | zero => intro G _; simp
  | succ k ih =>
    intro G hG
    obtain ⟨G₁, hG₁⟩ := X_dvd_sub_subst_setVarZero m₀ G
    have h0 : subst (setVarZero (P := P) m₀) G = 0 := by
      rw [← subst_setVarZero_subst_shear m₀ τ G, hG, subst_zero (hasSubst_setVarZero m₀)]
    rw [h0, sub_zero] at hG₁
    have h1 : subst (shear m₀ τ) G₁ = 0 := by
      apply eq_zero_of_X_mul_eq_zero (m₀ := m₀)
      have h2 := hG
      rw [hG₁, subst_mul (hasSubst_shear m₀ τ), subst_X (hasSubst_shear m₀ τ), shear_self] at h2
      exact h2
    obtain ⟨K, hK⟩ := ih G₁ h1
    exact ⟨K, by rw [hG₁, hK, pow_succ]; ring⟩

lemma eq_zero_of_subst_shear_eq_zero (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hG : subst (shear m₀ τ) G = 0) : G = 0 := by
  ext I
  rw [map_zero]
  exact X_pow_dvd_iff.1 (X_pow_dvd_of_subst_shear_eq_zero m₀ τ (I m₀ + 1) G hG) I (Nat.lt_succ_self _)

lemma exists_eq_subst_shear_add_X_mul (hτ : ∀ m, CoeffsNormLeOne (τ m)) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffsNormLeOne F) :
    ∃ F₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffsNormLeOne F₁ ∧ F = subst (shear m₀ τ) F + X m₀ * F₁ := by
  have hdvd : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∣ F - subst (shear m₀ τ) F := by
    have h1 := X_dvd_sub_subst_setVarZero m₀ F
    have h2 := X_dvd_sub_subst_setVarZero m₀ (subst (shear m₀ τ) F)
    rw [subst_setVarZero_subst_shear] at h2
    have h3 := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at h3
  obtain ⟨F₁, h⟩ := hdvd
  refine ⟨F₁, coeffsNormLeOne_of_X_mul (m₀ := m₀) ?_, by rw [← h]; ring⟩
  rw [← h]
  exact coeffsNormLeOne_sub_of_coeffsNormLeOne hF (coeffsNormLeOne_subst _ (fun m => ⟨coeffsNormLeOne_shear m₀ τ hτ m, constantCoeff_shear m₀ τ m⟩) F hF)

lemma exists_subst_shear_eq (hτ : ∀ m, CoeffsNormLeOne (τ m)) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffsNormLeOne F) :
    ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffsNormLeOne G ∧ subst (shear m₀ τ) G = F := by
  classical
  have hq := hasSubst_shear m₀ τ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, r 0 = F ∧
      ∀ n, CoeffsNormLeOne (r n) ∧ r n = subst (shear m₀ τ) (r n) + X m₀ * r (n + 1) := by
    let φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun H =>
      if h : CoeffsNormLeOne H then Classical.choose (exists_eq_subst_shear_add_X_mul m₀ τ hτ H h) else 0
    have hφ : ∀ H, CoeffsNormLeOne H → CoeffsNormLeOne (φ H) ∧ H = subst (shear m₀ τ) H + X m₀ * φ H := by
      intro H hH
      simp only [φ, dif_pos hH]
      exact Classical.choose_spec (exists_eq_subst_shear_add_X_mul m₀ τ hτ H hH)
    have hint : ∀ n, CoeffsNormLeOne (φ^[n] F) := by
      intro n
      induction n with
      | zero => exact hF
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hφ _ ih).1
    refine ⟨fun n => φ^[n] F, rfl, fun n => ⟨hint n, ?_⟩⟩
    simp only
    rw [Function.iterate_succ_apply']
    exact (hφ _ (hint n)).2
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, s 0 = 0 ∧
      ∀ l, s (l + 1) = s l + X m₀ ^ l * r l :=
    ⟨fun l => ∑ n ∈ Finset.range l, (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ n * r n, by simp,
      fun l => Finset.sum_range_succ _ _⟩
  have hsint : ∀ l, CoeffsNormLeOne (s l) := by
    intro l
    induction l with
    | zero => rw [hs0]; intro I; simp
    | succ l ih =>
      rw [hs]
      exact coeffsNormLeOne_add_of_coeffsNormLeOne ih (CoeffsNormLeOneSubstitution.coeffsNormLeOne_mul (CoeffsNormLeOneSubstitution.coeffsNormLeOne_pow (coeffsNormLeOne_X_var m₀) l) (hr l).1)
  have htel : ∀ l, F = subst (shear m₀ τ) (s l) + X m₀ ^ l * r l := by
    intro l
    induction l with
    | zero => rw [hs0, subst_zero hq, hr0]; ring
    | succ l ih =>
      rw [hs, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shear_self]
      conv_lhs => rw [ih, (hr l).2]
      ring
  have hvan : ∀ (l : ℕ) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ), I m₀ < l → coeff I ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ l * H) = 0 :=
    fun l H I hI => X_pow_dvd_iff.1 ⟨H, rfl⟩ I hI
  have hstab : ∀ (I : Fin j →₀ ℕ) (n : ℕ), coeff I (s (I m₀ + 1 + n)) = coeff I (s (I m₀ + 1)) := by
    intro I n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, hs, map_add, hvan _ _ _ (by omega), add_zero, ih]
  let G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I (s (I m₀ + 1))
  have hG : ∀ I, coeff I G = coeff I (s (I m₀ + 1)) := fun _ => rfl
  refine ⟨G, fun I => by rw [hG]; exact hsint _ I, ?_⟩
  ext I
  have hdiv : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (I m₀ + 1) ∣ G - s (I m₀ + 1) := by
    rw [X_pow_dvd_iff]
    intro J hJ
    obtain ⟨n, hn⟩ : ∃ n, I m₀ + 1 = J m₀ + 1 + n := ⟨I m₀ - J m₀, by omega⟩
    rw [map_sub, hG, hn, hstab, sub_self]
  obtain ⟨R, hR⟩ := hdiv
  rw [sub_eq_iff_eq_add] at hR
  rw [hR, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shear_self, map_add,
    hvan _ _ _ (Nat.lt_succ_self _), zero_add]
  conv_rhs => rw [htel (I m₀ + 1)]
  rw [map_add, hvan _ _ _ (Nat.lt_succ_self _), add_zero]

end

theorem isIntegralCoordinateSystem_subst_shear {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p N : ℕ}
    (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (he : IsIntegralCoordinateSystem T i p N e) (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hτ : ∀ m, CoeffsNormLeOne (τ m)) :
    IsIntegralCoordinateSystem T i p N (fun m => subst e (if m = m₀ then (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X m₀ * τ m)) := by
  have hq := hasSubst_shear m₀ τ
  have hqi : ∀ m, CoeffsNormLeOne (shear m₀ τ m) ∧ constantCoeff (shear m₀ τ m) = 0 :=
    fun m => ⟨coeffsNormLeOne_shear m₀ τ hτ m, constantCoeff_shear m₀ τ m⟩
  have he' : HasSubst e := hasSubst_of_coeffsNormLeOne_of_constantCoeff_eq_zero e he.1.1
  change IsIntegralCoordinateSystem T i p N (fun m => subst e (shear m₀ τ m))
  have hcomp : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst (fun m => subst e (shear m₀ τ m)) g = subst e (subst (shear m₀ τ) g) :=
    fun g => (subst_comp_subst_apply hq he' g).symm
  choose Λ hΛ using fun m => exists_subst_shear_eq m₀ τ hτ (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (coeffsNormLeOne_X_var (P := P) m)
  have hΛcc : ∀ m, constantCoeff (Λ m) = 0 := by
    intro m
    have h1 := constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_shear m₀ τ) (Λ m)
    rw [(hΛ m).2] at h1
    simpa using h1.symm
  have hΛs : HasSubst Λ := hasSubst_of_constantCoeff_zero hΛcc
  have hinv : ∀ m, subst Λ (shear m₀ τ m) = X m := by
    intro m
    have h1 : subst (shear m₀ τ) (subst Λ (shear m₀ τ m) - X m) = 0 := by
      rw [subst_sub hq, subst_comp_subst_apply hΛs hq,
        show (fun s => subst (shear m₀ τ) (Λ s)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from funext fun s => (hΛ s).2,
        subst_self, subst_X hq]
      simp
    exact sub_eq_zero.1 (eq_zero_of_subst_shear_eq_zero m₀ τ _ h1)
  have hcq : Desingularization.SemistableReduction.ArtinSchreierDiscs.IsCoeffwiseInjectiveSubst (shear m₀ τ) :=
    isCoeffwiseInjectiveSubst_of_leftInverse _ Λ hqi (fun m => ⟨(hΛ m).1, hΛcc m⟩) hinv
  refine ⟨isCoeffwiseInjectiveSubst_subst he.1 hcq, fun g hg => ?_, fun f hf => ?_⟩
  · rw [hcomp]
    exact he.2.1 _ (coeffsNormLeOne_subst _ hqi g hg)
  · obtain ⟨F, hF, rfl⟩ := he.2.2 f hf
    obtain ⟨G, hG, hSubstShearEq⟩ := exists_subst_shear_eq m₀ τ hτ F hF
    exact ⟨G, hG, by rw [hcomp, hSubstShearEq]⟩

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
