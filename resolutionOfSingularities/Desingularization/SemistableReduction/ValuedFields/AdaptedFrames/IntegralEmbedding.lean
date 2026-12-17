import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.PrimePowerDerivation
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j)

lemma norm_integralEmbedding_iff (c : U.O) (ρ : ℝ) (hρ : 0 ≤ ρ) : ‖U.jO c‖ ≤ ρ ↔ supNorm (c : series j P) ≤ ρ := by
  have key := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by simp [Subsingleton.elim i 0]) (fun _ => c) ρ hρ
  simpa [Fin.sum_univ_one] using key

lemma norm_integralEmbedding (c : U.O) : ‖U.jO c‖ = supNorm (c : series j P) :=
  le_antisymm ((norm_integralEmbedding_iff U c _ (supNorm_nonneg _)).2 le_rfl) ((norm_integralEmbedding_iff U c _ (norm_nonneg _)).1 le_rfl)

lemma integralEmbedding_injective : Function.Injective U.jO := by
  intro a b h
  have h0 : ‖U.jO (a - b)‖ = 0 := by rw [_root_.map_sub, h, sub_self, norm_zero]
  rw [norm_integralEmbedding] at h0
  have hb : IsBounded ((a - b : U.O) : series j P) := (U.O_eq _).1 (a - b).2
  have := eq_zero_of_supNorm_eq_zero hb h0
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma supNorm_taylor (a : U.K') : supNorm (U.taylorExpansion a : series j P) = ‖(a : P)‖ := by
  apply le_antisymm (supNorm_le (norm_nonneg _) (U.taylorExpansion_le a))
  have hb : IsBounded (U.taylorExpansion a : series j P) := (U.O_eq _).1 (U.taylorExpansion a).2
  have := norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff] at this

lemma isIntegral_taylor {a : U.K'} (ha : ‖(a : P)‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (U.taylorExpansion a : series j P) :=
  fun I => (U.taylorExpansion_le a I).trans ha

lemma roots_iterate {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (n : ℕ) :
    ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ (p ^ n) = x := by
  induction n with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hP₀ y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩

lemma taylor_constCoeff (c : P) (hc : c ∈ U.P₀) : (U.taylorExpansion ⟨c, U.le₁ hc⟩ : series j P) = C c := by
  haveI : CharP (series j P) p :=
    charP_of_injective_algebraMap (R := P) (A := series j P) (MvPowerSeries.C_injective (σ := Fin j)) p
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff, coeff_zero_C]
  set n := I.degree
  obtain ⟨d, hd, rfl⟩ := roots_iterate U.scal.1 n c hc
  have he : (⟨d ^ (p ^ n), U.le₁ hc⟩ : U.K') = (⟨d, U.le₁ hd⟩ : U.K') ^ (p ^ n) := Subtype.ext (by simp)
  set T : series j P := (U.taylorExpansion ⟨d, U.le₁ hd⟩ : series j P)
  set g : series j P := T - C d
  have hg : support 1 g := by
    intro J hJ
    have hJ0 : J = 0 := by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ; exact hJ
    subst hJ0
    simp [g, T, coeff_zero_eq_constantCoeff_apply, U.taylorExpansion_coeff]
  have hT : (U.taylorExpansion ⟨d ^ (p ^ n), U.le₁ hc⟩ : series j P) = C (d ^ (p ^ n)) + g ^ (p ^ n) := by
    rw [he, _root_.map_pow, SubmonoidClass.coe_pow]
    change T ^ (p ^ n) = _
    rw [show T = C d + g by simp [g], add_pow_char_pow, ← _root_.map_pow]
  rw [hT, map_add, coeff_C, if_neg hI, zero_add]
  have := (support.pow hg (p ^ n)) I (by rw [one_mul]; exact Nat.lt_pow_self hp.out.one_lt)
  exact this

lemma norm_algebraEmbedding_le (y : U.AA) : ‖U.jA y‖ ≤ ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, _root_.map_zero, norm_zero]; exact norm_nonneg _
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
    have h1 : supNorm ((1 : U.O) : series j P) ≤ 1 := by simp [supNorm_one]
    simpa [Fin.sum_univ_one] using key.2 fun _ => h1
  have hyeq : y = ⟨l⁻¹, hliA⟩ * m := Subtype.ext (by
    change (y : P) = l⁻¹ * (l * y); rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul])
  have hc := U.compat ⟨l⁻¹, U.le₁ (inv_mem hl)⟩
  have hjy : U.jA y = U.jA ⟨l⁻¹, hliA⟩ * U.jA m := by rw [hyeq, map_mul]
  rw [hjy]
  calc ‖U.jA ⟨l⁻¹, hliA⟩ * U.jA m‖ ≤ ‖U.jA ⟨l⁻¹, hliA⟩‖ * ‖U.jA m‖ := norm_mul_le _ _
    _ ≤ ‖l⁻¹‖ * 1 := by
        refine mul_le_mul ?_ hjm (norm_nonneg _) (norm_nonneg _)
        rw [show (⟨l⁻¹, hliA⟩ : U.AA) = ⟨(⟨l⁻¹, U.le₁ (inv_mem hl)⟩ : U.K'), U.aff.2.2.1 (U.le₁ (inv_mem hl))⟩
          from rfl, hc, norm_integralEmbedding, supNorm_taylor]
    _ = ‖(y : P)‖ := by rw [mul_one, norm_inv, hln, inv_inv]

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
