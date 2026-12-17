import Desingularization.SeparableResidueExtensions.SumRepresentationInClosure
import Desingularization.SemistableReduction.DerivationLifting.EvaluationOfExtendedSeries
import Desingularization.SemistableReduction.DerivationLifting.CompletedLevelField
import Desingularization.SemistableReduction.DerivationLifting.TranscendentalResidue
import Desingularization.SeparableResidueExtensions.SubfieldCoefficientLift
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j ≤ n} {κ : DiscQuotientKind}

theorem exists_pow_char_pow_sub_lt_one_of_mem_levelField (Y : LevelData p η t j hj κ) [Fact p.Prime] [CharP P p] :
    ∃ e : ℕ, ∀ x ∈ Y.Kj, ‖x‖ ≤ 1 → ∃ c ∈ Y.T.K', ‖c‖ ≤ 1 ∧ ‖x ^ p ^ e - c‖ < 1 := by
  obtain ⟨h1, hmul, -, d, E, hE, horth, hspan, e, hpow⟩ := evaluationOfExtendedSeries_exists_orthonormal_basis Y
  refine ⟨e, fun x hx hx1 => ?_⟩
  rw [Y.Kj_eq] at hx
  obtain ⟨c, hcK, rfl⟩ := Desingularization.NilpotentDerivations.PrimitiveElements.exists_sum_eq_of_mem_sup_closure Y.T.K' (evaluationOfExtendedSeries Y) h1 hmul d E (fun i => (hE i).1) hspan x hx
  have hc1 : ∀ l, ‖c l‖ ≤ 1 := fun l => (horth c hcK l).trans hx1
  choose c' hc'K hc'1 hc'E using hpow
  have : ExpChar P p := ExpChar.prime (Fact.out : p.Prime)
  refine ⟨∑ l, c l ^ p ^ e * c' l,
    Y.T.K'.sum_mem fun l _ => Y.T.K'.mul_mem (Y.T.K'.pow_mem (hcK l) _) (hc'K l),
    Desingularization.NilpotentDerivations.PrimitiveElements.norm_sum_le_one _ _ fun l _ => ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (hc1 l)) (norm_nonneg _) (hc'1 l)
  · have hfr : (∑ l, c l * E l) ^ p ^ e = ∑ l, c l ^ p ^ e * E l ^ p ^ e := by
      rw [← iterateFrobenius_def (R := P) p e, map_sum]
      simp only [map_mul, iterateFrobenius_def]
    rw [hfr, ← Finset.sum_sub_distrib]
    refine Desingularization.NilpotentDerivations.PrimitiveElements.norm_sum_lt_one _ _ fun l _ => ?_
    rw [← mul_sub, norm_mul, norm_pow]
    exact lt_of_le_of_lt
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hc1 l))) (hc'E l)

theorem ambientField_over_coeffField (Y : LevelData p η t j hj κ) [Fact p.Prime] [CharP k p] :
    Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.T.KK : Set P) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hK'Kj : Y.T.K' ≤ Y.Kj := by rw [Y.Kj_eq]; exact le_sup_left
  have hKjKK : (Y.Kj : Set P) ⊆ Y.T.KK := by
    intro x hx; rw [Y.KK_eq]; exact (le_sup_left : Y.KKj ≤ _) (Y.Kj_le hx)
  have h0 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.T.K' : Set P) := fun z hz _ _ _ _ _ =>
    ⟨⟨z, hz⟩, by simp⟩
  obtain ⟨e, he⟩ := exists_pow_char_pow_sub_lt_one_of_mem_levelField Y
  have h1 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.Kj : Set P) := Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_pow_char_pow_near _ p e _ _ h0 he
  have h2 : Desingularization.NilpotentDerivations.PrimitiveElements.SimpleRootsNearRange Y.T.K'.subtype (Y.KKj : Set P) := by
    refine Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_boundedSeries_dense (σ := Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Y.Kj (Y.KKj : Set P) (fun f => (Y.ζ f : P))
      (fun f g h hh => by rw [Y.ζ_add f g h hh]; rfl)
      (fun f g h hh => by rw [Y.ζ_mul f g h hh]; rfl)
      (fun f => Y.ζ_iso f) (fun c f hf => Y.ζ_C c f hf)
      (fun x hx => ?_) Y.T.K'.subtype Y.T.K'.subtype (fun _ => rfl) (fun a => hK'Kj a.2)
      (fun a => ⟨MvPowerSeries.C ⟨(a : P), hK'Kj a.2⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩)
      (fun a => by
        show ((Y.ζ _ : Y.KKj) : P) = (a : P)
        exact Y.ζ_C ⟨(a : P), hK'Kj a.2⟩ ⟨MvPowerSeries.C ⟨(a : P), hK'Kj a.2⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl)
      (fun a => by simp)
      (fun a I => ?_) (fun r hr0 hr1 => ?_) ?_ h1
    · obtain ⟨f, g, hfg⟩ := Y.ζ_dense ⟨x, hx⟩ 1 one_pos
      exact ⟨f, g, hfg⟩
    · classical
      rw [MvPowerSeries.coeff_C]; split_ifs
      · exact le_rfl
      · simp
    · obtain ⟨a, haP, ha⟩ := Y.T.P₀_onto r hr0.le
      exact ⟨a, hK'Kj (Y.T.le₁ haP), ha⟩
    · exact exists_norm_one_transcendental_residue_of_isSmallSet Y.Kj (Y.T.KK : Set P) hKjKK Y.T.small
  obtain ⟨a, ha⟩ := exists_pow_char_pow_mem_completedLevelField Y
  refine Desingularization.NilpotentDerivations.PrimitiveElements.simpleRootsNearRange_of_pow_char_pow_near _ p a _ _ h2 fun x hx hx1 => ⟨x ^ p ^ a, ha x hx, ?_, by simp⟩
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx1

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ExtendedSeriesEvaluation
