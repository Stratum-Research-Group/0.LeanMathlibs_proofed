import Desingularization.LogResolution.PurelyInseparableApproximation.RepresentedInBox
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

noncomputable def boxExponent {n q : ℕ} (I : Fin n → Fin q) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma boxExponent_apply {n q : ℕ} (I : Fin n → Fin q) (m : Fin n) : boxExponent I m = I m := rfl

lemma eq_of_boxExponent_eq {n q : ℕ} {I J : Fin n → Fin q} (h : boxExponent I = boxExponent J) : I = J := by
  funext m; exact Fin.ext (by simpa [boxExponent_apply] using DFunLike.congr_fun h m)

lemma isInBox_boxExponent {n p D : ℕ} (I : Fin n → Fin (p ^ D)) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsInBox p D (boxExponent I) := fun m => (I m).2

noncomputable def boxCoeffs {n q : ℕ} {P : Type u} [CommRing P] (f : MvPowerSeries (Fin n) P) : (Fin n → Fin q) → P :=
  fun I => coeff (boxExponent I) f

section
variable {P : Type u} [CommRing P] {n p D : ℕ}

lemma boxCoeffs_smul (a : P) (f : MvPowerSeries (Fin n) P) :
    (boxCoeffs (a • f) : (Fin n → Fin (p ^ D)) → P) = a • boxCoeffs f := by
  funext I; simp [boxCoeffs]

lemma boxCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin n) P) :
    (boxCoeffs (∑ i ∈ s, f i) : (Fin n → Fin (p ^ D)) → P) = ∑ i ∈ s, boxCoeffs (f i) := by
  funext I; simp [boxCoeffs, Finset.sum_apply]

lemma boxCoeffs_eq_of_coeffEqOnBox {f g : MvPowerSeries (Fin n) P} (h : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox p D f g) :
    (boxCoeffs f : (Fin n → Fin (p ^ D)) → P) = boxCoeffs g := by
  funext I; exact h _ (isInBox_boxExponent I)

lemma boxCoeffs_monomial [DecidableEq (Fin n → Fin (p ^ D))] (I : Fin n → Fin (p ^ D)) :
    (boxCoeffs (monomial (boxExponent I) (1 : P)) : (Fin n → Fin (p ^ D)) → P) = Pi.single I 1 := by
  funext J
  simp only [boxCoeffs, coeff_monomial, Pi.single_apply]
  by_cases h : J = I
  · subst h; simp
  · rw [if_neg (fun e => h (eq_of_boxExponent_eq e)), if_neg h]
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {n : ℕ} {η : K →ₐ[k] P} {Φ : K →ₐ[k] MvPowerSeries (Fin n) P}

lemma exists_one_lt_pow_le {c₀ : ℝ} (hc : 1 < c₀) (N : ℕ) : ∃ c : ℝ, 1 < c ∧ c ^ N ≤ c₀ := by
  refine ⟨c₀ ^ ((1 : ℝ) / (N + 1)), Real.one_lt_rpow hc (by positivity), ?_⟩
  calc (c₀ ^ ((1 : ℝ) / (N + 1))) ^ N ≤ (c₀ ^ ((1 : ℝ) / (N + 1))) ^ (N + 1) :=
        pow_le_pow_right₀ (Real.one_le_rpow hc.le (by positivity)) (Nat.le_succ N)
    _ = c₀ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      push_cast
      rw [div_mul_cancel₀ _ (by positivity), Real.rpow_one]

theorem exists_scaled_boxCoeffs_norm_le_norm_sum (vc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p η Φ) (D : ℕ) {c₀ : ℝ} (hc : 1 < c₀) :
    ∃ (g : (Fin n → Fin (p ^ D)) → K) (α : (Fin n → Fin (p ^ D)) → P), (∀ J, α J ≠ 0) ∧
      (∀ J, ‖α J‖ * ‖η (g J)‖ ≤ c₀) ∧ ∀ Z : (Fin n → Fin (p ^ D)) → P, ∀ J,
        ‖Z J‖ ≤ ‖∑ J', Z J' • (α J' • (boxCoeffs (Φ (g J')) : (Fin n → Fin (p ^ D)) → P))‖ := by
  classical
  obtain ⟨c, hc1, hcN⟩ := exists_one_lt_pow_le hc (n * p ^ D)
  have hrep : ∀ I : Fin n → Fin (p ^ D), RepresentedInBox η Φ p D (monomial (boxExponent I) 1) c₀ := fun I => by
    refine (representedInBox_monomial vc D (boxExponent I) hc1).mono (le_trans ?_ hcN)
    refine pow_le_pow_right₀ hc1.le ?_
    calc ∑ m, boxExponent I m ≤ ∑ _m : Fin n, p ^ D := Finset.sum_le_sum fun m _ => (I m).2.le
      _ = n * p ^ D := by simp
  choose r h a hb heq using hrep
  set u : (Σ I : Fin n → Fin (p ^ D), Fin (r I)) → (Fin n → Fin (p ^ D)) → P :=
    fun x => a x.1 x.2 • boxCoeffs (Φ (h x.1 x.2)) with hu
  set γ : (Fin n → Fin (p ^ D)) → (Σ I : Fin n → Fin (p ^ D), Fin (r I)) → P :=
    fun I x => if x.1 = I then 1 else 0 with hγ
  have hsum : ∀ I, ∑ x, γ I x • u x = Pi.single I 1 := fun I => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single I]
    · simp only [hγ, hu, if_true, one_smul]
      rw [← boxCoeffs_monomial I, ← boxCoeffs_eq_of_coeffEqOnBox (heq I), boxCoeffs_sum]
      exact Finset.sum_congr rfl fun t _ => by rw [boxCoeffs_smul]
    · intro I' _ hI'; simp [hγ, hI']
    · intro hI; exact absurd (Finset.mem_univ I) hI
  obtain ⟨σ, hσ⟩ := exists_norm_le_norm_sum_smul_rows u γ (fun I x => by by_cases e : x.1 = I <;> simp [hγ, e]) hsum
  refine ⟨fun J => h (σ J).1 (σ J).2, fun J => a (σ J).1 (σ J).2, fun J hJ => ?_,
    fun J => hb _ _, fun Z J => hσ Z J⟩
  have := hσ (Pi.single J 1) J
  simp only [hu, hJ, zero_smul, Pi.single_apply, ite_smul, one_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, norm_zero] at this
  simp at this
  linarith
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
