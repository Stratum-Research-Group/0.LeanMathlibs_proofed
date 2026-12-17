import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormBounds
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace GaussNormMultiplicativity

variable (V : PerfectCompleteValuation p O) {n : ℕ}

lemma exists_memSpanTeichmullerAdd_valuation_eq_gaussNorm {π₀ : O} {h' : MvPowerSeries (Fin n) (WittVector p O)} (hh' : IsRestricted V h')
    (hξc : ∀ e : O, e ≠ 0 → ∀ z, MvPowerSeries.constantCoeff (pSubTeichmullerMul π₀ h') * z ∈
      Ideal.span {WittVector.teichmuller p e} → z ∈ Ideal.span {WittVector.teichmuller p e}) :
    ∀ k : ℕ, ∀ g : MvPowerSeries (Fin n) (WittVector p O), IsRestricted V g →
      V.v π₀ ^ k < gaussNorm V (pSubTeichmullerMul π₀ h') g →
      ∃ c, MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') c g ∧ V.v c = gaussNorm V (pSubTeichmullerMul π₀ h') g := by
  intro k
  induction k with
  | zero =>
    intro g hg hlt
    rw [pow_zero] at hlt
    exact absurd (gaussNorm_le_one V hg) (not_le.2 hlt)
  | succ k ih =>
    intro g hg hlt
    have hr0 : 0 < gaussNorm V (pSubTeichmullerMul π₀ h') g := lt_of_le_of_lt zero_le hlt
    have hr1 : gaussNorm V (pSubTeichmullerMul π₀ h') g ≤ 1 := gaussNorm_le_one V hg
    obtain ⟨ϖ₁, hϖ₁⟩ := V.exists_val (gaussNorm V (pSubTeichmullerMul π₀ h') g / 2) (half_pos hr0)
      (le_trans (NNReal.half_le_self _) hr1)
    have hϖpos : 0 < V.v ϖ₁ := by rw [hϖ₁]; exact half_pos hr0
    have hϖ₁0 : ϖ₁ ≠ 0 := by rintro rfl; rw [map_zero] at hϖpos; exact lt_irrefl _ hϖpos
    have hϖ₁r : V.v ϖ₁ < gaussNorm V (pSubTeichmullerMul π₀ h') g := by rw [hϖ₁]; exact NNReal.half_lt_self hr0.ne'
    have hv1 : V.v ϖ₁ < 1 := lt_of_lt_of_le hϖ₁r hr1
    obtain ⟨d, hd1, hdπ, hdall, hdor⟩ := exists_max_valuation_coeff_zero V hg π₀ hϖ₁0 hv1
    have hvd : 0 < V.v d := lt_of_lt_of_le hϖpos hd1
    have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hvd; exact lt_irrefl _ hvd
    have hJd : MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') d g :=
      memSpanTeichmullerAdd_of_dvd_coeff_zero V hd0 (V.dvd_of_le π₀ d hdπ) hh' hg (fun I => V.dvd_of_le _ d (hdall I))
    have hrd : gaussNorm V (pSubTeichmullerMul π₀ h') g ≤ V.v d := gaussNorm_le_of_memSpanTeichmullerAdd V hJd
    by_cases hlt2 : V.v π₀ < V.v d
    · refine ⟨d, hJd, le_antisymm ?_ hrd⟩
      rcases hdor with h | h | ⟨I, hI⟩
      · exact absurd (h ▸ hrd) (not_le.2 hϖ₁r)
      · exact absurd h hlt2.ne'
      · apply le_gaussNorm_of_forall_memSpanTeichmullerAdd V hg
        intro c hc
        by_contra hcd
        push Not at hcd
        obtain ⟨c', hJc', hc'π, hc'd⟩ : ∃ c', MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') c' g ∧ c' ∣ π₀ ∧
            V.v c' < V.v d := by
          by_cases hcπ : V.v c ≤ V.v π₀
          · exact ⟨π₀, memSpanTeichmullerAdd_mono V hc hcπ, dvd_refl _, hlt2⟩
          · push Not at hcπ
            exact ⟨c, hc, V.dvd_of_le π₀ c hcπ.le, hcd⟩
        obtain ⟨g', k', -, -, hgk⟩ := hJc'
        have := dvd_coeff_zero_coeff_of_eq_teichmuller_mul_add hc'π hgk I
        rw [← hI] at this
        exact absurd (UntiltDomain.v_le_of_dvd V this) (not_le.2 hc'd)
    · push Not at hlt2
      have hJπ : MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') π₀ g := memSpanTeichmullerAdd_mono V hJd hlt2
      have hvπ : 0 < V.v π₀ := lt_of_lt_of_le hvd hlt2
      have hπ0 : π₀ ≠ 0 := by rintro rfl; rw [map_zero] at hvπ; exact lt_irrefl _ hvπ
      obtain ⟨g1, k1, hg1, hk1, hgk⟩ := hJπ
      have hhom := gaussNorm_teichmuller_mul_add V hπ0 (hξc π₀ hπ0) hg hg1 hk1 hgk
      have hlt1 : V.v π₀ ^ k < gaussNorm V (pSubTeichmullerMul π₀ h') g1 := by
        rw [hhom, pow_succ'] at hlt
        exact lt_of_mul_lt_mul_left hlt zero_le
      obtain ⟨c, hc, hvc⟩ := ih g1 hg1 hlt1
      exact ⟨π₀ * c, memSpanTeichmullerAdd_teichmuller_mul_add V hc hk1 hgk, by rw [map_mul, hvc, ← hhom]⟩

def valLtOneIdeal : Ideal O where
  carrier := {a | V.v a < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (V.v.map_add a b) (max_lt ha hb)
  zero_mem' := by show V.v 0 < 1; simp
  smul_mem' := fun c x hx => by
    show V.v (c * x) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one c)) hx

lemma valLtOneIdeal_isPrime : (valLtOneIdeal V).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : O) ∈ valLtOneIdeal V := h ▸ Submodule.mem_top
    have h2 : V.v 1 < 1 := h1
    simp at h2
  · by_contra hc
    push Not at hc
    have ha : V.v a = 1 := le_antisymm (V.le_one a) (not_lt.1 hc.1)
    have hb : V.v b = 1 := le_antisymm (V.le_one b) (not_lt.1 hc.2)
    have h3 : V.v (a * b) < 1 := hab
    rw [map_mul, ha, hb, mul_one] at h3
    exact lt_irrefl _ h3

lemma gaussNorm_lt_one_of_valuation_coeff_zero_lt_one {π₀ : O} {h' x : MvPowerSeries (Fin n) (WittVector p O)} (hπ : V.v π₀ < 1)
    (hh' : IsRestricted V h') (hx : IsRestricted V x)
    (hred : ∀ I, V.v ((WittVector.constantCoeff : WittVector p O →+* O)
      (MvPowerSeries.coeff I x)) < 1) : gaussNorm V (pSubTeichmullerMul π₀ h') x < 1 := by
  obtain ⟨ϖ₁, hϖ₁⟩ := V.exists_val (1 / 2) (by norm_num) (by norm_num)
  have hϖpos : 0 < V.v ϖ₁ := by rw [hϖ₁]; norm_num
  have hϖ₁0 : ϖ₁ ≠ 0 := by rintro rfl; rw [map_zero] at hϖpos; exact lt_irrefl _ hϖpos
  have hv1 : V.v ϖ₁ < 1 := by rw [hϖ₁]; norm_num
  obtain ⟨d, hd1, hdπ, hdall, hdor⟩ := exists_max_valuation_coeff_zero V hx π₀ hϖ₁0 hv1
  have hvd : 0 < V.v d := lt_of_lt_of_le hϖpos hd1
  have hd0 : d ≠ 0 := by rintro rfl; rw [map_zero] at hvd; exact lt_irrefl _ hvd
  have hJd : MemSpanTeichmullerAdd V (pSubTeichmullerMul π₀ h') d x :=
    memSpanTeichmullerAdd_of_dvd_coeff_zero V hd0 (V.dvd_of_le π₀ d hdπ) hh' hx (fun I => V.dvd_of_le _ d (hdall I))
  refine lt_of_le_of_lt (gaussNorm_le_of_memSpanTeichmullerAdd V hJd) ?_
  rcases hdor with h | h | ⟨I, rfl⟩
  · rw [h]; exact hv1
  · rw [h]; exact hπ
  · exact hred I

end GaussNormMultiplicativity

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
