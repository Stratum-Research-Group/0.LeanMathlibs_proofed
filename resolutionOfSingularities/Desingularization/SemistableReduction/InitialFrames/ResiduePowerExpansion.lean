import Desingularization.SemistableReduction.InitialFrames.FrameResidues
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

lemma exists_residue_mul_apply_eq_sum_mul_pow [Fact p.Prime] (T : TangentSetting p η n n' j) (F : OrthonormalFlagFrame T) (g : K) (hg0 : g ≠ 0) (c0 : P)
    (hc0K : c0 ∈ T.K') (hx1 : ‖c0 * η g‖ ≤ 1) (hc0 : ‖c0‖ * ‖η g‖ = 1) (N : ℕ) :
    ∃ (r : ℕ) (β α : Fin r → IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), (∀ s, β s ∈ residueSubfield T.K') ∧
      (∀ s, α s ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F))) ∧
      residue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = ∑ s, β s * α s ^ p ^ N := by
  obtain ⟨r, b, a, hbB, hle, hlt⟩ := T.grB g N hg0
  have he : ∀ s, ∃ e ∈ T.P₀, ‖e‖ = ‖η (a s)‖⁻¹ :=
    fun s => T.P₀_onto _ (inv_nonneg.2 (norm_nonneg _))
  choose e heP he using he
  set q := p ^ N with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hα1 : ∀ s, ‖e s * η (a s)‖ ≤ 1 := by
    intro s
    rw [norm_mul, he s]
    by_cases h : ‖η (a s)‖ = 0
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hprod : ∀ s, c0 * η (b s) * (e s ^ q)⁻¹ * (e s * η (a s)) ^ q
      = c0 * η (b s * a s ^ q) := by
    intro s
    rw [map_mul, map_pow]
    by_cases h : e s = 0
    · have ha : η (a s) = 0 := by
        have := he s; rw [h, norm_zero] at this
        exact norm_eq_zero.1 (inv_eq_zero.1 this.symm)
      rw [h, ha, zero_pow hq0]; simp
    · rw [mul_pow]; field_simp
  have hβ1 : ∀ s, ‖c0 * η (b s) * (e s ^ q)⁻¹‖ ≤ 1 := by
    intro s
    by_cases h : e s = 0
    · rw [h, zero_pow hq0, inv_zero, mul_zero, norm_zero]; exact zero_le_one
    · have hna : ‖η (a s)‖ ≠ 0 := fun h0 => h (norm_eq_zero.1 (by rw [he s, h0, inv_zero]))
      have h2 : ‖c0 * η (b s) * (e s ^ q)⁻¹‖ = ‖c0 * η (b s * a s ^ q)‖ := by
        rw [← hprod s, norm_mul _ ((e s * η (a s)) ^ q), norm_pow, norm_mul (e s), he s,
          inv_mul_cancel₀ hna, one_pow, mul_one]
      rw [h2, norm_mul]
      calc ‖c0‖ * ‖η (b s * a s ^ q)‖ ≤ ‖c0‖ * ‖η g‖ :=
            mul_le_mul_of_nonneg_left (hle s) (norm_nonneg _)
        _ = 1 := hc0
  let βo : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun s => ⟨c0 * η (b s) * (e s ^ q)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hβ1 s)⟩
  let αo : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun s => ⟨e s * η (a s), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hα1 s)⟩
  refine ⟨r, fun s => residue (βo s), fun s => residue (αo s), fun s => residue_mem_residueSubfield _ ?_,
    fun s => residue_mul_apply_mem_adjoin T F (a s) (e s) (T.le₁ (heP s)) (hα1 s), ?_⟩
  · exact T.K'.mul_mem (T.K'.mul_mem hc0K (T.B₀_le _ (hbB s)))
      (T.K'.inv_mem (T.K'.pow_mem (T.le₁ (heP s)) _))
  · have hsum : residue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = residue (∑ s, βo s * αo s ^ q) := by
      rw [residue_eq_residue_iff_norm_sub_lt_one]
      have : ((∑ s, βo s * αo s ^ q : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = c0 * η (∑ s, b s * a s ^ q) := by
        rw [← unitBallSubtype_apply, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, map_pow, unitBallSubtype_apply, unitBallSubtype_apply]
        exact hprod s
      rw [this, ← mul_sub, ← map_sub, norm_mul]
      calc ‖c0‖ * ‖η (g - ∑ s, b s * a s ^ q)‖ < ‖c0‖ * ‖η g‖ := by
            have hc0pos : 0 < ‖c0‖ := by
              rcases (norm_nonneg c0).lt_or_eq with h | h
              · exact h
              · rw [← h, zero_mul] at hc0; exact absurd hc0 zero_ne_one
            exact mul_lt_mul_of_pos_left hlt hc0pos
        _ = 1 := hc0
    rw [hsum]
    change IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow]

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
