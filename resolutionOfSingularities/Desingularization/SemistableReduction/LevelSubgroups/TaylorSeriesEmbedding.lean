import Desingularization.SemistableReduction.LevelSubgroups.FrobeniusDualDerivations
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

lemma norm_seriesEmbedding_le_iff (c : U.O) (ρ : ℝ) (hρ : 0 ≤ ρ) : ‖U.jO c‖ ≤ ρ ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ρ := by
  have key := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by simp [Subsingleton.elim i 0]) (fun _ => c) ρ hρ
  simpa [Fin.sum_univ_one] using key

lemma norm_seriesEmbedding (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  le_antisymm ((norm_seriesEmbedding_le_iff U c _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl)
    ((norm_seriesEmbedding_le_iff U c _ (norm_nonneg _)).1 le_rfl)

lemma seriesEmbedding_injective : Function.Injective U.jO := by
  intro a b h
  have h0 : ‖U.jO (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [norm_seriesEmbedding] at h0
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((a - b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 (a - b).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h0
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma supNorm_taylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le a))
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 (U.taylor a).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

lemma isIntegral_taylor {a : U.K'} (ha : ‖(a : P)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  fun I => (U.norm_coeff_taylor_le a I).trans ha

lemma exists_pow_char_pow_eq {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (n : ℕ) :
    ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ (p ^ n) = x := by
  induction n with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hP₀ y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩

lemma taylor_of_mem_perfectField (c : P) (hc : c ∈ U.P₀) : (U.taylor ⟨c, U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
    charP_of_injective_algebraMap (R := P) (A := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (MvPowerSeries.C_injective (σ := Fin j)) p
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor, coeff_zero_C]
  set n := I.degree
  obtain ⟨d, hd, rfl⟩ := exists_pow_char_pow_eq U.scal.1 n c hc
  have he : (⟨d ^ (p ^ n), U.le₁ hc⟩ : U.K') = (⟨d, U.le₁ hd⟩ : U.K') ^ (p ^ n) :=
    Subtype.ext (by simp)
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.taylor ⟨d, U.le₁ hd⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  set g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := T - C d
  have hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
    intro J hJ
    have hJ0 : J = 0 := by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ; exact hJ
    subst hJ0
    simp [g, T, coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor]
  have hT : (U.taylor ⟨d ^ (p ^ n), U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (d ^ (p ^ n)) + g ^ (p ^ n) := by
    rw [he, map_pow, SubmonoidClass.coe_pow]
    change T ^ (p ^ n) = _
    rw [show T = C d + g by simp [g], add_pow_char_pow, ← map_pow]
  rw [hT, map_add, coeff_C, if_neg hI, zero_add]
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.pow hg (p ^ n)) I (by rw [one_mul]; exact Nat.lt_pow_self hp.out.one_lt)
  exact this

lemma norm_affinoidEmbedding_le (y : U.AA) : ‖U.jA y‖ ≤ ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero, norm_zero]; exact norm_nonneg _
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hyn : ‖(y : P)‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hl0 : l ≠ 0 := by intro h; rw [h, norm_zero] at hln; exact inv_ne_zero hyn hln.symm
  have hlA : l ∈ U.AA := U.aff.2.2.1 (U.le₁ hl)
  have hliA : l⁻¹ ∈ U.AA := U.aff.2.2.1 (U.le₁ (inv_mem hl))
  set m : U.AA := ⟨l * y, mul_mem hlA y.2⟩
  have hm1 : ‖(m : P)‖ = 1 := by
    change ‖l * (y : P)‖ = 1; rw [norm_mul, hln, inv_mul_cancel₀ hyn]
  have hjm : ‖U.jA m‖ ≤ 1 := by
    have key := U.orthO 1 (fun _ => m) (fun _ => hm1.le)
      (fun c' _ i => by simp [Subsingleton.elim i 0, norm_mul, hm1]) (fun _ => 1) 1
      zero_le_one
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm ((1 : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
    simpa [Fin.sum_univ_one] using key.2 fun _ => h1
  have hyeq : y = ⟨l⁻¹, hliA⟩ * m := Subtype.ext (by
    change (y : P) = l⁻¹ * (l * y); rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul])
  have hc := U.compat ⟨l⁻¹, U.le₁ (inv_mem hl)⟩
  have hjy : U.jA y = U.jA ⟨l⁻¹, hliA⟩ * U.jA m := by rw [hyeq, map_mul]
  rw [hjy]
  calc ‖U.jA ⟨l⁻¹, hliA⟩ * U.jA m‖ ≤ ‖U.jA ⟨l⁻¹, hliA⟩‖ * ‖U.jA m‖ := norm_mul_le _ _
    _ ≤ ‖l⁻¹‖ * 1 := by
        refine mul_le_mul ?_ hjm (norm_nonneg _) (norm_nonneg _)
        rw [show (⟨l⁻¹, hliA⟩ : U.AA) =
            ⟨(⟨l⁻¹, U.le₁ (inv_mem hl)⟩ : U.K'), U.aff.2.2.1 (U.le₁ (inv_mem hl))⟩
          from rfl, hc, norm_seriesEmbedding, supNorm_taylor]
    _ = ‖(y : P)‖ := by rw [mul_one, norm_inv, hln, inv_inv]

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
