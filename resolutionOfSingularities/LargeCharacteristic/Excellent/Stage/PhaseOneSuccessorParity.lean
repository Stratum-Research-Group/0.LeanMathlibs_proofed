import LargeCharacteristic.Stage.PhaseOneParity
import LargeCharacteristic.Stage.LevelSuccessorParity
import LargeCharacteristic.Stage.PhaseOneSuccessorParity
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneParity
import LargeCharacteristic.Excellent.Stage.PhaseOneLevels
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

theorem phaseOne_minimalPrimes_subset_of_centre [IsNoetherianRing st.algebra]
    (hcm : ∀ (q : Ideal st.algebra) [q.IsPrime], q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
      let Pq := (I.centre (Localization.AtPrime q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))
      Pq ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ∧ Pq ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes ∧
        ∀ n ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes, n ≤ q → n = Pq) :
    ∀ n ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes, n ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ := by
  refine phaseOne_minimalPrimes_subset I st io₀ ep₀ fun q hq n hn hle => ?_
  obtain ⟨hqp, -⟩ := id hq
  obtain ⟨h1, -, h3⟩ := hcm q hq
  rw [h3 n hn hle]
  exact h1

theorem phaseOne_successor_S5_of (hS5 : st.S5) (hR : IsNoetherianRing R) (hS1 : st.S1) {N : ℕ}
    {e : Fin r → ℕ} (hevenN : Even N) (hN0 : 0 < N) (he : ∀ j, (e j : ℝ) = N * ep₀ j)
    (heven : ∀ j, Even (e j))
    (hconst : ∀ q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀, ∀ (hq : q.IsPrime) (i : ℤ) (a : ℝ),
      0 ≤ i → 2 * i + 2 ≤ (N : ℤ) → 2 * i / (N : ℝ) < a → a ≤ (2 * i + 2) / N →
        haveI := hq
        I.ideal (Localization.AtPrime q) a = I.ideal (Localization.AtPrime q) ((2 * i + 2) / N))
    (hhom : ∀ i : ℤ, IsHomogeneousIdealOf
      (generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) ((i : ℝ) / N)))
    (hcm : ∀ (q : Ideal st.algebra) [q.IsPrime], q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
      let Pq := (I.centre (Localization.AtPrime q)).comap
        (algebraMap st.algebra (Localization.AtPrime q))
      Pq ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ ∧ Pq ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes ∧
        ∀ n ∈ (AffineStage.phaseOneSigmaIdeal (st := st) I io₀ ep₀).minimalPrimes, n ≤ q → n = Pq)
    (hgen : ∀ (q : Ideal st.algebra) [q.IsPrime], q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
      ∃ (m : ℕ) (z : Fin m → st.algebra) (α : Fin m → ℝ),
        (∀ i, ((z i : st.algebra) : Laurent R r).IsHomogeneous ∧
          (∀ l, ((z i : st.algebra) : Laurent R r).IsHomogeneousOfDegree l →
            ∀ j, st.tauElem j ∈ q → Even (l j)) ∧
          0 ≤ α i ∧ α i ≤ 1 ∧
          (α i = 0 → z i ∈ q) ∧ (0 < α i → z i ∈ AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (α i))) ∧
        Ideal.span (Set.range (fun i => algebraMap st.algebra (Localization.AtPrime q) (z i)) ∪
            (fun j => algebraMap st.algebra (Localization.AtPrime q) (st.tauElem j)) ''
              {j | st.tauElem j ∈ q}) =
          IsLocalRing.maximalIdeal (Localization.AtPrime q) ∧
        Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime q))
            (IsLocalRing.CotangentSpace (Localization.AtPrime q)) =
          m + {j | st.tauElem j ∈ q}.ncard ∧
        ∀ a : ℝ,
          (generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) a).map
              (algebraMap st.algebra (Localization.AtPrime q)) =
            Ideal.span {g | ∃ (β : Fin m →₀ ℕ) (γ : Fin r →₀ ℕ),
              (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
              a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
              g = algebraMap st.algebra (Localization.AtPrime q)
                ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)})
    (hmapc : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
        (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          I.ideal (Localization.AtPrime q) a) ∧
      (q ∉ AffineStage.phaseOneSigma (st := st) I io₀ ep₀ →
        (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ a).map (algebraMap st.algebra (Localization.AtPrime q)) =
          ⊤))
    (st' : AffineStage R (r + 1))
    (hst' : IsLevelSuccessor st
      (fun i : ℤ => generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) ((i : ℝ) / N)) e st')
    (hgood : IsLevelSuccessorGood st e st') : st'.S5 := by
  have : IsNoetherianRing st.algebra := isNoetherianRing_of_fg hS1
  have hmin := phaseOne_minimalPrimes_subset_of_centre I st io₀ ep₀ hcm
  have hC := phaseOne_centreIdeal_const I st io₀ ep₀ hmin hconst
  refine levelSucc_S5 hst' hgood hhom ?_ heven ?_ ?_
  · exact generatedFiltration_eq_top _ (by simp)
  · exact fun i hi => generatedFiltration_odd_le _ hevenN hN0 hC hi
  · exact phaseOne_parity_step I st io₀ ep₀ hS5 hN0 he hhom (fun j => levelSucc_tau_mem hst' j) hgen
      (fun q _ hq hqS => (hmapc q hq one_pos le_rfl).2 hqS)

end LargeCharacteristic.Excellent

end
