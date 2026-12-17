import LargeCharacteristic.Stage.PhaseOneLevels
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs

noncomputable section

universe u

open scoped ENNReal

namespace LargeCharacteristic.Excellent

theorem ExcStageInvariant.ideal_le_maximalIdeal {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
    (O : Type u) [CommRing O] [Algebra k O] [IsLocalRing O] (hO : ExcLocal k d O) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) : I.ideal O a ≤ IsLocalRing.maximalIdeal O := by
  classical
  obtain ⟨m, e, f, x, Y, u, w, hL⟩ := I.lift O hO
  have hP : (IsLocalRing.maximalIdeal O).IsPrime := (IsLocalRing.maximalIdeal.isMaximal O).isPrime
  rw [hL.2.2.2.2.1 a ha ha', sup_le_iff]
  constructor
  · rw [Ideal.span_le, ← hL.2.1]
    intro z hz
    exact Ideal.subset_span (Or.inl (Or.inl hz))
  · rw [weightedMonomialIdeal, Ideal.span_le]
    rintro g ⟨b, hb, rfl⟩
    have hex : ∃ j, b j ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hb
      linarith
    obtain ⟨j, hj⟩ := hex
    have hY : Y j ∈ IsLocalRing.maximalIdeal O := by
      rw [← hL.2.1]
      exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨j, Finset.mem_univ _,
      Ideal.pow_mem_of_mem _ hY _ (Nat.pos_of_ne_zero hj)⟩

variable {k : Type u} [Field k] {d : ℕ} (I : ExcStageInvariant k d)
variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)
variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem phaseOne_minimalPrimes_subset [IsNoetherianRing st.algebra]
    (hcm : ∀ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes,
      n ≤ q → n ∈ AffineStage.phaseOneSigma I st io₀ ep₀) :
    ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes, n ∈ AffineStage.phaseOneSigma I st io₀ ep₀ := by
  classical
  intro n hn
  by_contra hnS
  have hall : ∀ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, ¬ n ≤ q := fun q hq hle => hnS (hcm q hq n hn hle)
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀)
  set F := hfin.toFinset.erase n with hF
  have hinf : F.inf id ≤ AffineStage.phaseOneSigmaIdeal I st io₀ ep₀ := by
    refine le_sInf fun q hq => ?_
    obtain ⟨hqp, -⟩ := id hq
    obtain ⟨n', hn', hle⟩ := Ideal.exists_minimalPrimes_le (I := AffineStage.phaseOneSigmaIdeal I st io₀ ep₀)
      (J := q) (sInf_le hq)
    have hne : n' ≠ n := by
      rintro rfl
      exact hall q hq hle
    exact (Finset.inf_le (f := id) (by simp [F, hne, hn'])).trans hle
  have hnp : n.IsPrime := hn.1.1
  obtain ⟨n', hn'F, hle⟩ := (Ideal.IsPrime.inf_le' hnp).1 (hinf.trans hn.1.2)
  simp only [F, Finset.mem_erase, Set.Finite.mem_toFinset] at hn'F
  exact hn'F.1 (le_antisymm hle (hn.2 hn'F.2.1 hle))

theorem phaseOne_centreIdeal_const
    (hmin : ∀ n ∈ (AffineStage.phaseOneSigmaIdeal I st io₀ ep₀).minimalPrimes, n ∈ AffineStage.phaseOneSigma I st io₀ ep₀)
    {N : ℕ}
    (hconst : ∀ q ∈ AffineStage.phaseOneSigma I st io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
      0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
        haveI := hq
        I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N)) :
    ∀ (i : ℤ) (a : ℝ), 0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a →
      a ≤ (2 * i + 2) / N →
        AffineStage.phaseOneCentreIdeal I st io₀ ep₀ a = AffineStage.phaseOneCentreIdeal I st io₀ ep₀ ((2 * i + 2) / N) := by
  intro i a h1 h2 h3 h4
  unfold AffineStage.phaseOneCentreIdeal
  refine iInf_congr fun n => iInf_congr fun hn => ?_
  rw [hconst n (hmin n hn) _ i a h1 h2 h3 h4]

end LargeCharacteristic.Excellent

end
