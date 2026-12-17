import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PthRootSeries.DirectionalTaylorMap
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Finset.HasAntidiagonal

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma erase_eq_self_of_apply_eq_zero (i : Fin j) (K : Fin j →₀ ℕ) (h : K i = 0) : K.erase i = K := by
  have := erase_add_single_apply i K
  rw [h, Finsupp.single_zero, add_zero] at this
  exact this

lemma eq_zero_iff_erase_eq_zero_and_apply_eq_zero (i : Fin j) (K : Fin j →₀ ℕ) : K = 0 ↔ K.erase i = 0 ∧ K i = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    rw [← erase_add_single_apply i K, h1, h2]; simp

lemma directionalTaylorMap_algebraMap (i : Fin j) (s c : P) :
    directionalTaylorMap T i s (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) c := by
  refine MvPowerSeries.ext (fun K => ?_)
  have hA : (algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) c = C (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) :=
    MvPowerSeries.algebraMap_apply
  rw [coeff_directionalTaylorMap, lineTaylorCoeff_algebraMap, hA, coeff_C]
  by_cases h : K i = 0
  · rw [if_pos h, hasseDeriv_algebraMap]
    by_cases h0 : K = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg (fun h' => h0 ((eq_zero_iff_erase_eq_zero_and_apply_eq_zero i K).2 ⟨h', h⟩))]
  · rw [if_neg h, hasseDeriv_map_zero, if_neg (fun h' => h ((eq_zero_iff_erase_eq_zero_and_apply_eq_zero i K).1 h').2)]

lemma directionalTaylorMap_add (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : directionalTaylorMap T i s (f + g) = directionalTaylorMap T i s f + directionalTaylorMap T i s g := by
  refine MvPowerSeries.ext (fun K => ?_)
  rw [map_add, coeff_directionalTaylorMap, coeff_directionalTaylorMap, coeff_directionalTaylorMap, lineTaylorCoeff_add, hasseDeriv_add]

lemma lineTaylorCoeff_map_zero (i : Fin j) (s : P) (n : ℕ) : lineTaylorCoeff T i s 0 n = 0 := by
  simp [lineTaylorCoeff, hasseDerivAlong_map_zero]

variable (T) in
noncomputable def directionalTaylorAlgHom (i : Fin j) (s : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  toFun := directionalTaylorMap T i s
  map_one' := by simpa using directionalTaylorMap_algebraMap (T := T) i s 1
  map_mul' := directionalTaylorMap_mul i s
  map_zero' := by
    refine MvPowerSeries.ext (fun K => ?_)
    rw [coeff_directionalTaylorMap, lineTaylorCoeff_map_zero, hasseDeriv_map_zero, map_zero]
  map_add' := directionalTaylorMap_add i s
  commutes' := directionalTaylorMap_algebraMap i s

lemma lineTaylorCoeff_coord {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i m : Fin j) (s : P) (n : ℕ) :
    lineTaylorCoeff T i s (β m) n = if n = 0 then β m else if n = 1 ∧ m = i then 1 else 0 := by
  have hc := hT.1
  by_cases hn : n = 0
  · subst hn; rw [lineTaylorCoeff_zero hc, if_pos rfl]
  rw [if_neg hn]
  unfold lineTaylorCoeff
  by_cases h1 : n = 1 ∧ m = i
  · obtain ⟨rfl, rfl⟩ := h1
    rw [if_pos ⟨rfl, rfl⟩]
    rw [Finset.Nat.antidiagonal_succ]
    simp [hasseDerivAlong_coord hT, hasseDerivAlong_one, hasseDerivAlong_zero hc]
    rw [← add_smul, sub_add_cancel, one_smul]
  · rw [if_neg h1]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [mem_antidiagonal] at hx
    rw [hasseDerivAlong_coord hT]
    by_cases hb : x.2 = 0
    · rw [if_pos hb, hasseDerivAlong_coord hT, if_neg (by omega)]
      rw [if_neg (fun h => h1 ⟨by omega, h.2⟩), smul_zero]
    · rw [if_neg hb]
      split_ifs with h2
      · rw [hasseDerivAlong_one, if_neg (by omega), smul_zero]
      · rw [hasseDerivAlong_map_zero, smul_zero]

lemma directionalTaylorAlgHom_isTaylorExpansionInCoords {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i : Fin j) (s : P) :
    IsTaylorExpansionInCoords β (directionalTaylorAlgHom T i s) := by
  have hc := hT.1
  refine ⟨fun f => ?_, fun m => ?_⟩
  · show constantCoeff (directionalTaylorMap T i s f) = f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_directionalTaylorMap]
    simp [lineTaylorCoeff_zero hc, hasseDeriv_zero hc]
  · show directionalTaylorMap T i s (β m) = C (β m) + X m
    refine MvPowerSeries.ext (fun K => ?_)
    rw [coeff_directionalTaylorMap, lineTaylorCoeff_coord hT, map_add, coeff_C, coeff_X]
    by_cases h0 : K i = 0
    · rw [if_pos h0, erase_eq_self_of_apply_eq_zero i K h0]
      show coeff K (T (β m)) = _
      rw [hT.2 m, map_add, coeff_C, coeff_X]
    · rw [if_neg h0]
      have hK0 : K ≠ 0 := fun h => h0 (by simp [h])
      rw [if_neg hK0, zero_add]
      by_cases h1 : K i = 1 ∧ m = i
      · obtain ⟨hk, rfl⟩ := h1
        rw [if_pos ⟨hk, rfl⟩, hasseDeriv_one]
        have : K.erase m = 0 ↔ K = Finsupp.single m 1 := by
          constructor
          · intro h; rw [← erase_add_single_apply m K, h, hk, zero_add]
          · rintro rfl; simp
        by_cases h2 : K.erase m = 0
        · rw [if_pos h2, if_pos (this.1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 (this.2 h))]
      · rw [if_neg h1, hasseDeriv_map_zero, if_neg]
        rintro rfl
        apply h1
        by_cases hm : m = i
        · subst hm; simp at h0 ⊢
        · simp [Finsupp.single_apply, Ne.symm hm] at h0

lemma lineTaylorCoeff_eq_hasseDerivAlong {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : lineTaylorCoeff T i s f n = hasseDerivAlong T i n f := by
  have h := huniq _ (directionalTaylorAlgHom_isTaylorExpansionInCoords hT i s)
  have h2 : coeff (Finsupp.single i n) (directionalTaylorAlgHom T i s f) = coeff (Finsupp.single i n) (T f) := by
    rw [h]
  change coeff _ (directionalTaylorMap T i s f) = _ at h2
  rw [coeff_directionalTaylorMap] at h2
  rw [Finsupp.erase_single, Finsupp.single_eq_same, hasseDeriv_zero hT.1] at h2
  exact h2

end

lemma eq_zero_of_sum_bernstein_eq_zero {R : Type*} [CommRing R] (n : ℕ) (e : ℕ → R)
    (h : ∑ a ∈ Finset.range (n + 1),
      Polynomial.C (e a) * Polynomial.X ^ a * (1 - Polynomial.X) ^ (n - a) = 0) :
    ∀ a ≤ n, e a = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    have := congrArg (fun Q => Polynomial.coeff Q a) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero] at this
      simpa using this
    · intro b hb hba
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · rw [ih b hlt (by omega), zero_mul]
      · rw [if_neg (by omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

theorem hasseDerivAlong_hasseDerivAlong {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    [Infinite P] (i : Fin j) (a b : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i a (hasseDerivAlong T i b f) = ((a + b).choose a : P) • hasseDerivAlong T i (a + b) f := by
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _
  set n := a + b with hn
  let e : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a' =>
    hasseDerivAlong T i a' (hasseDerivAlong T i (n - a') f) - ((n.choose a' : P) • hasseDerivAlong T i n f)
  let Q : Polynomial (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ∑ a' ∈ Finset.range (n + 1),
    Polynomial.C (e a') * Polynomial.X ^ a' * (1 - Polynomial.X) ^ (n - a')
  have hroot : ∀ s : P, Q.IsRoot (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s) := by
    intro s
    have h1 := lineTaylorCoeff_eq_hasseDerivAlong hT huniq i s f n
    unfold lineTaylorCoeff at h1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    have h2 : (∑ m ∈ Finset.range (n + 1), s ^ m * (1 - s) ^ (n - m) * (n.choose m : P)) = 1 := by
      rw [← add_pow]; simp
    simp only [Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, e]
    have h3 : ∀ m, (hasseDerivAlong T i m (hasseDerivAlong T i (n - m) f) - (n.choose m : P) • hasseDerivAlong T i n f) *
        algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s ^ m * (1 - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s) ^ (n - m) =
        (s ^ m * (1 - s) ^ (n - m)) • hasseDerivAlong T i m (hasseDerivAlong T i (n - m) f) -
          (s ^ m * (1 - s) ^ (n - m) * (n.choose m : P)) • hasseDerivAlong T i n f := by
      intro m
      simp only [Algebra.smul_def, map_mul, map_pow, map_sub, map_one, map_natCast]
      ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
    rw [h1, sub_self]
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    · rintro _ ⟨s, rfl⟩; exact hroot s
    · exact Set.infinite_range_of_injective (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective
  have := eq_zero_of_sum_bernstein_eq_zero n e hQ a (by omega)
  simp only [e, sub_eq_zero] at this
  rwa [show n - a = b by omega] at this
end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
