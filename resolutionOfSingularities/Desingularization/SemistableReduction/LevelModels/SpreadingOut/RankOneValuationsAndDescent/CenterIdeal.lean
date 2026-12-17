import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.PolynomialValuationBound
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.MvPolynomialQuotient
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleMapComap
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def centerIdeal (w : Valuation K ℝ≥0) (E : Subalgebra g.vE.integer K) (hE : ∀ e ∈ E, w e ≤ 1) : Ideal E where
  carrier := {e | w (e : K) < 1}
  add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
  zero_mem' := by simp
  smul_mem' := fun c e he => by
    change w ((c : K) * (e : K)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hE c c.2)) he

theorem centerIdeal_isPrime (w : Valuation K ℝ≥0) (E : Subalgebra g.vE.integer K) (hE : ∀ e ∈ E, w e ≤ 1) :
    (centerIdeal w E hE).IsPrime := by
  refine ⟨?_, fun {a b} hab => ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    change ¬ w ((1 : E) : K) < 1
    simp
  · change w ((a : K) * (b : K)) < 1 at hab
    rw [map_mul] at hab
    by_contra h
    push Not at h
    have ha : w (a : K) = 1 := le_antisymm (hE a a.2) (not_lt.1 fun h' => h.1 h')
    have hb : w (b : K) = 1 := le_antisymm (hE b b.2) (not_lt.1 fun h' => h.2 h')
    rw [ha, hb, one_mul] at hab
    exact lt_irrefl _ hab

theorem exists_valuation_lt_one_mul_of_mem_span (E : Subalgebra g.vE.integer K) (S : Set E)
    (hS : ∀ z ∈ S, ∃ c : g.Eb, g.vE c < 1 ∧ ∃ e ∈ E, (z : K) = algebraMap g.Eb K c * e) :
    ∀ z ∈ Ideal.span S, ∃ c : g.Eb, g.vE c < 1 ∧ ∃ e ∈ E, (z : K) = algebraMap g.Eb K c * e := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact hS z hz
  | zero => exact ⟨0, by simp, 0, E.zero_mem, by simp⟩
  | add z₁ z₂ _ _ h₁ h₂ =>
    obtain ⟨c₁, hc₁, e₁, he₁, h1⟩ := h₁
    obtain ⟨c₂, hc₂, e₂, he₂, h2⟩ := h₂
    have key : ∀ (c₁ c₂ : g.Eb) (e₁ e₂ : K), e₁ ∈ E → e₂ ∈ E → g.vE c₁ ≤ g.vE c₂ → g.vE c₂ < 1 →
        ∃ c : g.Eb, g.vE c < 1 ∧ ∃ e ∈ E, algebraMap g.Eb K c₁ * e₁ + algebraMap g.Eb K c₂ * e₂ = algebraMap g.Eb K c * e := by
      intro c₁ c₂ e₁ e₂ he₁ he₂ hle hc2
      by_cases h0 : c₂ = 0
      · subst h0
        have : c₁ = 0 := by
          have := le_antisymm (hle.trans (by simp)) zero_le
          exact (Valuation.zero_iff _).1 this
        subst this
        exact ⟨0, by simp, 0, E.zero_mem, by simp⟩
      · have hv : g.vE (c₁ / c₂) ≤ 1 := by
          rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 h0))]; exact hle
        refine ⟨c₂, hc2, algebraMap g.Eb K (c₁ / c₂) * e₁ + e₂, ?_, ?_⟩
        · refine E.add_mem (E.mul_mem ?_ he₁) he₂
          exact E.algebraMap_mem (⟨c₁ / c₂, hv⟩ : g.vE.integer)
        · rw [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0]
    rw [Subalgebra.coe_add, h1, h2]
    rcases le_total (g.vE c₁) (g.vE c₂) with h | h
    · exact key c₁ c₂ e₁ e₂ he₁ he₂ h hc₂
    · rw [add_comm]; exact key c₂ c₁ e₂ e₁ he₂ he₁ h hc₁
  | smul a z _ h =>
    obtain ⟨c, hc, e, he, h1⟩ := h
    refine ⟨c, hc, (a : K) * e, E.mul_mem a.2 he, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul, h1]; ring

theorem exists_valuation_eq_one_mul_eq_of_etale (w : Valuation K ℝ≥0) (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) {s : ℕ}
    (π : g.vE.integer) (E : Subalgebra g.vE.integer K) (hE : ∀ e ∈ E, w e ≤ 1)
    (f : Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing g.vE.integer 0 0 s π →ₐ[g.vE.integer] E) (hf : f.toRingHom.Etale) (W : Fin s → K)
    (hW : ∀ l, ((f (Desingularization.SemistableReduction.PositiveCharUniformization.SemistablePolynomialRing.residueVar g.vE.integer 0 0 s π l) : E) : K) = W l) (hWi : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w W)
    {a : K} (ha : a ∈ E) (hlt : w a < 1) :
    ∃ t ∈ E, w t = 1 ∧ ∃ c : g.Eb, g.vE c < 1 ∧ ∃ e ∈ E, t * a = algebraMap g.Eb K c * e := by
  have := centerIdeal_isPrime w E hE
  have hWE : ∀ l, W l ∈ E := fun l => by rw [← hW l]; exact (f _).2
  obtain ⟨t, ht, hta⟩ := exists_not_mem_mul_mem_map_comap_of_etale f.toRingHom hf (centerIdeal w E hE) (a := ⟨a, ha⟩) hlt
  have ht1 : w (t : K) = 1 := le_antisymm (hE t t.2) (not_lt.1 ht)
  refine ⟨t, t.2, ht1, ?_⟩
  have := exists_valuation_lt_one_mul_of_mem_span E _ ?_ _ hta
  · simpa using this
  rintro _ ⟨b, hb, rfl⟩
  change w ((f b : E) : K) < 1 at hb
  obtain ⟨P, hP⟩ := exists_mvPolynomial_aeval_eq π E f W hW b
  rw [hP] at hb
  obtain ⟨c, hc, e, he, h⟩ := exists_aeval_eq_mul_of_valuation_lt_one w hw W hWi E hWE P hb
  exact ⟨c, hc, e, he, by rw [← h, ← hP]; rfl⟩

end Desingularization.SemistableReduction.LevelSubrings.EventuallyUniformizerOfVertexValuation
