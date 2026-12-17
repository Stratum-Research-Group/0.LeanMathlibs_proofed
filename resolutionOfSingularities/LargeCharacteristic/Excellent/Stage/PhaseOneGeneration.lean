import LargeCharacteristic.Stage.PhaseOneGenData
import LargeCharacteristic.Stage.PhaseOneFiltrationGenerators
import LargeCharacteristic.Stage.PhaseOneGeneration
import LargeCharacteristic.Excellent.Defs
import LargeCharacteristic.Excellent.Stage.PhaseOneGenData
import LargeCharacteristic.Excellent.Stage.PhaseOneGenBasis
import LargeCharacteristic.Excellent.Stage.PhaseOneCentreIdeals
import LargeCharacteristic.Excellent.Stage.PhaseOneSigma
import LargeCharacteristic.Excellent.Stage.PhaseOneA
import LargeCharacteristic.Excellent.Stage.PhaseOneDefs
import LargeCharacteristic.Excellent.Stage.PhaseOneTwist
import LargeCharacteristic.Excellent.Stage.PhaseOneEnd
import LargeCharacteristic.Excellent.Stage.PhaseOneFiltrationGenerators

noncomputable section

universe u

set_option linter.unusedSectionVars false

open scoped ENNReal

open IsLocalRing

namespace LargeCharacteristic.Excellent

variable {k : Type u} [Field k] [Fact (ExcellentFiniteTypeStable k)] {d : ℕ} (I : ExcStageInvariant k d)

variable {R : Type u} [CommRing R] [Algebra k R] {r : ℕ} (st : AffineStage R r)

variable (io₀ : Lex (ℕᵒᵈ × ℝ≥0∞)) (ep₀ : Fin r → ℝ)

section Monomials

variable (q : Ideal st.algebra) [q.IsPrime] {e : ℕ} (z : Fin e → st.algebra) (α : Fin e → ℝ)

end Monomials

section Setting

variable [IsNoetherianRing R] [Fact (IsExcellentRing R)] (hS1 : st.S1) (hS5 : st.S5)
    (heft : ∀ (q : Ideal st.algebra) [q.IsPrime], st.IsPoint q → ExcLocal k d (Localization.AtPrime q))
    (hle : ∀ (q : Ideal st.algebra) (hq : q.IsPrime), st.IsPoint q → io₀ ≤ AffineStage.ioAt (st := st) I q hq)

include hS1 hS5 heft hle

theorem phaseOneGeneration_of_data (q : Ideal st.algebra) [q.IsPrime]
    (hqS : q ∈ AffineStage.phaseOneSigma (st := st) I io₀ ep₀) :
    ∃ (e : ℕ) (z : Fin e → st.algebra) (α : Fin e → ℝ),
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
        e + {j | st.tauElem j ∈ q}.ncard ∧
      ∀ a : ℝ,
        (generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) a).map
            (algebraMap st.algebra (Localization.AtPrime q)) =
          Ideal.span {g | ∃ (β : Fin e →₀ ℕ) (γ : Fin r →₀ ℕ),
            (∀ j, γ j ≠ 0 → st.tauElem j ∈ q) ∧
            a ≤ ∑ i, (β i : ℝ) * α i + ∑ j, (γ j : ℝ) * ep₀ j ∧
            g = algebraMap st.algebra (Localization.AtPrime q)
              ((∏ i, z i ^ β i) * ∏ j, st.tauElem j ^ γ j)} := by
  classical
  obtain ⟨e, z, α, hz, hspan, hrank, hM⟩ :=
    phaseOneGen_data I st io₀ ep₀ hS1 hS5 heft hle q hqS
  refine ⟨e, z, α, hz, hspan, hrank, fun a => ?_⟩
  obtain ⟨hqp, hpt, hio, hep⟩ := hqS
  have hep1 : ∀ j, ep₀ j ≤ 1 := by
    intro j
    rw [← hep]
    exact Real.sSup_le (fun x hx => hx.2.1) zero_le_one
  change _ = phaseOneGen_M st ep₀ q z α a
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    unfold generatedFiltration
    refine iSup_le fun m => iSup_le fun b => iSup_le fun hb => ?_
    rw [← Ideal.map_le_iff_le_comap]
    have hmp : Ideal.map (algebraMap st.algebra (Localization.AtPrime q))
        (∏ i, AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (b i)) = ∏ i, Ideal.map
          (algebraMap st.algebra (Localization.AtPrime q)) (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀ (b i)) :=
      map_prod (Ideal.mapHom (algebraMap st.algebra (Localization.AtPrime q))) _ _
    rw [hmp]
    refine le_trans ?_ ((phaseOneGeneration_prod_le st ep₀ q z α b Finset.univ).trans
      (phaseOneGeneration_M_antitone st ep₀ q z α hb.2))
    refine Finset.prod_le_prod' fun i _ => ?_
    rw [(phaseOneSigma_map_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle q hpt (hb.1 i).1
      (hb.1 i).2).1 ⟨hqp, hpt, hio, hep⟩]
    exact hM _ (hb.1 i).1 (hb.1 i).2
  · rw [phaseOneGen_M, Ideal.span_le]
    rintro g ⟨β, γ, -, hw, rfl⟩
    apply Ideal.mem_map_of_mem
    have hzmem : ∀ i, z i ∈ generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (α i) := by
      intro i
      obtain ⟨-, -, h0, h1, -, hC⟩ := hz i
      rcases h0.lt_or_eq with hpos | hzero
      · exact filtrationGen_le_of_level _ hpos h1 (hC hpos)
      · rw [← hzero, filtrationGen_eq_top _ le_rfl]
        trivial
    have hτmem : ∀ j, st.tauElem j ∈ generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (ep₀ j) := by
      intro j
      rcases le_or_gt (ep₀ j) 0 with hle0 | hpos
      · rw [filtrationGen_eq_top _ hle0]
        trivial
      · exact filtrationGen_le_of_level _ hpos (hep1 j)
          (phaseOneSigma_tau_mem_centreIdeal I st io₀ ep₀ hS1 hS5 heft hle j hpos)
    have hprodz : ∀ s : Finset (Fin e), ∏ i ∈ s, z i ^ β i ∈
        generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (∑ i ∈ s, (β i : ℝ) * α i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [filtrationGen_eq_top _ (le_refl (0 : ℝ))]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi]
        exact filtrationGen_mul_le _ _ _
          (Ideal.mul_mem_mul (filtrationGen_pow_mem _ (hzmem i) _) ih)
    have hprodτ : ∀ s : Finset (Fin r), ∏ j ∈ s, st.tauElem j ^ γ j ∈
        generatedFiltration (AffineStage.phaseOneCentreIdeal (st := st) I io₀ ep₀) (∑ j ∈ s, (γ j : ℝ) * ep₀ j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [filtrationGen_eq_top _ (le_refl (0 : ℝ))]
      | insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        exact filtrationGen_mul_le _ _ _
          (Ideal.mul_mem_mul (filtrationGen_pow_mem _ (hτmem j) _) ih)
    exact filtrationGen_antitone _ hw
      (filtrationGen_mul_le _ _ _ (Ideal.mul_mem_mul (hprodz Finset.univ) (hprodτ Finset.univ)))

end Setting

end LargeCharacteristic.Excellent

end
