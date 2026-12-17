import Desingularization.SemistableReduction.LevelSubgroups.ResidueSubfield
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Cardinal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint

def MovesResiduePoint {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
    (η : K →ₐ[k] P) {M : IntermediateField k K} {m : ℕ} (ex : M →ₐ[k] MvPowerSeries (Fin m) P)
    (K' : Subfield P) {AA : Subring P} (δ : AA ≃+* AA) (z z' : Fin m → P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → AA) (h : Fin r → M), (∀ s, (c s : P) ∈ K') → ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
    ‖∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z' (ex (h s)) - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (ex (h s))‖ < 1

structure RestrictedExpansionData (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (P : Type u) [NormedField P]
    [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P) (M : IntermediateField k K) (m : ℕ) where
  ex : M →ₐ[k] MvPowerSeries (Fin m) P
  restr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h)
  const : ∀ h : M, constantCoeff (ex h) = η h
  cls : ∀ h : M, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (ex h)‖ < ‖η h‖
  coord : ∀ l, (X l : MvPowerSeries (Fin m) P) ∈ Submodule.span P (Set.range ex)
  trans : ∀ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) → ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
    (∀ h : M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) ∧ ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → M),
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • ex (h s))
  K' : Subfield P
  hval : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r
  sph : Desingularization.AbsorbingWords.SphericallyComplete K'
  norm_le_supNorm_of_isOrthogonal : ∀ (r : ℕ) (h : Fin r → M) (A : Matrix (Fin r) (Fin r) P), (∀ a l, A a l ∈ K') →
    (∀ y : Fin r → P, (∀ b, y b ∈ K') → ∀ a, ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * η (h l)‖) →
    ∀ (y : Fin r → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, A b l • ex (h l))
  AA : Subring P
  K'_AA : ∀ x ∈ K', x ∈ AA
  hL : ∀ g, η g ∈ AA
  Γ : Subgroup (AA ≃+* AA)
  iso : ∀ δ ∈ Γ, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  apply_image_eq : ∀ δ ∈ Γ, ∀ g, δ ⟨η g, hL g⟩ = ⟨η g, hL g⟩
  base : ∀ δ ∈ Γ, ∀ y : AA, (y : P) ∈ K' → (δ y : P) ∈ K'
  cnt : (Γ : Set (AA ≃+* AA)).Countable
  cls1 : ∀ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) →
    ∃ δ ∈ Γ, MovesResiduePoint η ex K' δ 0 z
  cls2 : ∀ δ ∈ Γ, ∃ z : Fin m → P, (∀ l, ‖z l‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) ∧
    MovesResiduePoint η ex K' δ 0 z
  cls3 : ∀ δ ∈ Γ, MovesResiduePoint η ex K' δ 0 0 → δ = 1
  N : Subfield P
  K'_N : K' ≤ N
  ηN : ∀ g, η g ∈ N
  small : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ #N < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  ac : IsAlgClosed P
  sphP : Desingularization.AbsorbingWords.SphericallyComplete P
  onto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r

namespace RestrictedExpansionData
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {M : IntermediateField k K} {m : ℕ}
  (S : RestrictedExpansionData k P η M m)

omit [IsUltrametricDist P] in
lemma isRestricted_C (a : P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (C a : MvPowerSeries (Fin m) P) := fun ε hε =>
  (Set.finite_singleton (0 : Fin m →₀ ℕ)).subset fun I hI => by
    by_contra h
    simp only [Set.mem_singleton_iff] at h
    simp only [Set.mem_ofPred_eq, coeff_C, if_neg h, norm_zero] at hI
    linarith

lemma norm_coeff_expansion_le_norm (h : M) (I : Fin m →₀ ℕ) (hI : I ≠ 0) : ‖coeff I (S.ex h)‖ ≤ ‖η h‖ := by
  by_cases h0 : h = 0
  · subst h0; simp
  · exact (S.cls h h0 I hI).le

lemma evalAt_zero_expansion (h : M) : Desingularization.NonarchimedeanAnalysis.evalTsum 0 (S.ex h) = η h := by
  rw [eval_zero_eq_constantCoeff, S.const]

variable [CompleteSpace P]

lemma near_evalAt_expansion_of_mem_openPolydisc {z : Fin m → P} (hz : ∀ l, ‖z l‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h)) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hz
  refine ⟨ρ, hρ1, fun h => ?_⟩
  have hsub : Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) - η h = Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h - C (η h)) := by
    rw [eval_sub (S.restr h) (isRestricted_C _) fun l => (hz l).le, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  show ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex h) - η h‖ ≤ ρ * ‖η h‖
  rw [hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (norm_nonneg _)) fun I => ?_
  by_cases hI : I = 0
  · subst hI; simp [S.const]; positivity
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, norm_mul]
    have h1 := S.norm_coeff_expansion_le_norm h I hI
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 (fun l => hρ l) I
    have hd : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro h0; exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    have h3 : ρ ^ I.degree ≤ ρ := by
      calc ρ ^ I.degree ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0 hρ1.le hd
        _ = ρ := pow_one ρ
    calc ‖coeff I (S.ex h)‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I‖ ≤ ‖η h‖ * ρ := by
          nlinarith [norm_nonneg (coeff I (S.ex h)), norm_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z I), norm_nonneg (η h)]
      _ = ρ * ‖η h‖ := mul_comm _ _

lemma exists_movesResiduePoint_of_mem_openPolydisc {z : Fin m → P} (hz : ∀ l, ‖z l‖ < 1) : ∃ δ ∈ S.Γ, MovesResiduePoint η S.ex S.K' δ 0 z :=
  S.cls1 z (fun l => (hz l).le) (S.near_evalAt_expansion_of_mem_openPolydisc hz)

lemma sum_automorphism_mul_eq {δ : S.AA ≃+* S.AA} (hδ : δ ∈ S.Γ) {r : ℕ} (c : Fin r → S.AA) (h : Fin r → M) :
    ∑ s, (δ (c s) : P) * η (h s) = (δ (∑ s, c s * ⟨η (h s), S.hL _⟩) : P) := by
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_mul, S.apply_image_eq δ hδ]; rfl

lemma norm_sum_mul_evalAt_expansion_le {z : Fin m → P} (hz : ∀ l, ‖z l‖ < 1) {r : ℕ} (c : Fin r → P) (hc : ∀ s, c s ∈ S.K')
    (h : Fin r → M) : ‖∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s))‖ ≤ ‖∑ s, c s * η (h s)‖ := by
  obtain ⟨δ, hδ, hmov⟩ := S.exists_movesResiduePoint_of_mem_openPolydisc hz
  set y := ∑ s, c s * η (h s) with hy
  have key : ∀ lam (hlam : lam ∈ S.K'), ‖lam * y‖ ≤ 1 → ‖lam * ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s)) -
      (δ (∑ s, (⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩ : S.AA) * ⟨η (h s), S.hL _⟩) : P)‖ < 1 := by
    intro lam hlam hle
    have := hmov r (fun s => ⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩) h
      (fun s => S.K'.mul_mem hlam (hc s)) (by simpa [hy, Finset.mul_sum, mul_assoc] using hle)
    simp only [S.evalAt_zero_expansion] at this
    rw [S.sum_automorphism_mul_eq hδ] at this
    convert this using 3
    simp [Finset.mul_sum, mul_assoc]
  by_cases hy0 : y = 0
  · have hAA : ∀ lam (hlam : lam ∈ S.K'), (∑ s, (⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩ : S.AA) *
        ⟨η (h s), S.hL _⟩ : S.AA) = 0 := by
      intro lam hlam
      apply Subtype.ext
      push_cast
      have : ∑ s, lam * c s * η (h s) = lam * y := by simp [hy, Finset.mul_sum, mul_assoc]
      rw [this, hy0, mul_zero]
    rw [hy0, norm_zero]
    by_contra hne
    push Not at hne
    set w := ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s))
    obtain ⟨lam, hlam, hlamn⟩ := S.hval (2 / ‖w‖) (by positivity)
    have := key lam hlam (by rw [hy0, mul_zero, norm_zero]; exact zero_le_one)
    rw [hAA lam hlam, map_zero, Subring.coe_zero, sub_zero, norm_mul, hlamn] at this
    field_simp at this
    linarith
  · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    obtain ⟨lam, hlam, hlamn⟩ := S.hval (1 / ‖y‖) (by positivity)
    have hly : ‖lam * y‖ = 1 := by rw [norm_mul, hlamn]; field_simp
    have h1 := key lam hlam hly.le
    have hδn : ‖(δ (∑ s, (⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩ : S.AA) *
        ⟨η (h s), S.hL _⟩) : P)‖ = 1 := by
      rw [S.iso δ hδ]; push_cast
      have : ∑ s, lam * c s * η (h s) = lam * y := by simp [hy, Finset.mul_sum, mul_assoc]
      rw [this, hly]
    have h2 : ‖lam * ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s))‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (lam * ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (S.ex (h s)) -
        (δ (∑ s, (⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩ : S.AA) * ⟨η (h s), S.hL _⟩) : P))
        (δ (∑ s, (⟨lam * c s, S.K'_AA _ (S.K'.mul_mem hlam (hc s))⟩ : S.AA) * ⟨η (h s), S.hL _⟩) : P)
      rw [sub_add_cancel, hδn] at this
      exact this.trans (max_le h1.le le_rfl)
    rw [norm_mul, hlamn] at h2
    rwa [div_mul_eq_mul_div, one_mul, div_le_one hyn] at h2

end RestrictedExpansionData

end Desingularization.SemistableReduction.AnalyticFrames.GenericResiduePoint
