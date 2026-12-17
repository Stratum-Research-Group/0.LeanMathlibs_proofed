import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.KrasnerLemma
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.KrasnerLemma
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eval_eq_coeff_zero_add_mul_divX_divX (H : Polynomial Ω) (d : Ω) :
    H.eval d = H.coeff 0 + d * (H.coeff 1 + d * (divX (divX H)).eval d) := by
  conv_lhs => rw [← X_mul_divX_add H, ← X_mul_divX_add (divX H)]
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_divX]
  ring

theorem eq_of_eval_eq_zero_of_valuation_sub_lt (G : Polynomial Ω) (θ θ' : Ω) (hG : ∀ i, w (G.coeff i) ≤ 1) (hθ : w θ ≤ 1)
    (h0 : G.eval θ = 0) (h0' : G.eval θ' = 0) (hlt : w (θ' - θ) < w ((derivative G).eval θ)) :
    θ' = θ := by
  by_contra hne
  have hd : θ' - θ ≠ 0 := sub_ne_zero.2 hne
  set H := taylor θ G
  have hH : H.eval (θ' - θ) = 0 := by rw [taylor_eval, sub_add_cancel, h0']
  rw [eval_eq_coeff_zero_add_mul_divX_divX, taylor_coeff_zero, taylor_coeff_one, h0, zero_add] at hH
  have h2 := (mul_eq_zero.1 hH).resolve_left hd
  have h1le : w ((derivative G).eval θ) ≤ 1 := by
    rw [← taylor_coeff_one]; exact valuation_taylor_coeff_le_one G θ hG hθ 1
  have hdle : w (θ' - θ) ≤ 1 := (hlt.trans_le h1le).le
  have hq : w ((divX (divX H)).eval (θ' - θ)) ≤ 1 :=
    valuation_eval_le_one _ _ (fun i => by rw [coeff_divX, coeff_divX]; exact valuation_taylor_coeff_le_one G θ hG hθ _) hdle
  have e : (derivative G).eval θ = -((θ' - θ) * (divX (divX H)).eval (θ' - θ)) :=
    eq_neg_of_add_eq_zero_left h2
  rw [e, Valuation.map_neg, map_mul] at hlt
  exact absurd hlt (not_lt.2 (mul_le_of_le_one_right' hq))

theorem isIntegral_of_eval_eq_zero (E : IntermediateField k Ω) (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ E)
    (hG0 : G ≠ 0) {x : Ω} (hx : G.eval x = 0) : IsIntegral E x := by
  have hl : G ∈ lifts (algebraMap E Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hG n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  replace hq : q.map (algebraMap E Ω) = G := hq
  have hq0 : q ≠ 0 := by rintro rfl; exact hG0 (by rw [← hq, Polynomial.map_zero])
  exact (show IsAlgebraic E x from ⟨q, hq0, by rw [aeval_def, eval₂_eq_eval_map, hq, hx]⟩).isIntegral

theorem exists_root_mem_henselization_of_lt_sq [IsAlgClosed Ω] (hHBasic : HenselizationIsImmediateField k Ω w) (hNP : NewtonPolygonRootCount Ω w) (hHIso : HenselizationIsConjugateInvariant k Ω w)
    (F : IntermediateField k Ω) (G : Polynomial Ω) (θ₀ : Ω)
    (hG : ∀ i, G.coeff i ∈ henselization w F ∧ w (G.coeff i) ≤ 1) (hθ₀ : θ₀ ∈ henselization w F)
    (hw0 : w θ₀ ≤ 1) (hlt : w (G.eval θ₀) < w ((derivative G).eval θ₀) ^ 2) :
    ∃ θ ∈ henselization w F, G.eval θ = 0 ∧ w (θ - θ₀) < w ((derivative G).eval θ₀) ∧
      w (θ - θ₀) * w ((derivative G).eval θ₀) = w (G.eval θ₀) := by
  classical
  set h0 := G.eval θ₀ with hh0
  set h1 := (derivative G).eval θ₀ with hh1
  have h1pos : 0 < w h1 := pos_iff_ne_zero.2 fun h => by rw [h] at hlt; simp at hlt
  by_cases h0z : h0 = 0
  · exact ⟨θ₀, hθ₀, h0z, by simpa using h1pos, by simp [h0z]⟩
  have hG0 : G ≠ 0 := by rintro rfl; simp [hh1] at h1pos
  set H := taylor θ₀ G with hHdef
  have hH0 : H ≠ 0 := by rw [hHdef, Ne, taylor_eq_zero]; exact hG0
  have c0 : H.coeff 0 = h0 := taylor_coeff_zero θ₀ G
  have c1 : H.coeff 1 = h1 := taylor_coeff_one θ₀ G
  have hc : ∀ i, w (H.coeff i) ≤ 1 := valuation_taylor_coeff_le_one G θ₀ (fun i => (hG i).2) hw0
  have h1le : w h1 ≤ 1 := c1 ▸ hc 1
  set ρ := w h0 / w h1 with hρ
  have hρ0 : 0 < ρ := div_pos (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0z)) h1pos
  have hρeq : ρ * w h1 = w h0 := div_mul_cancel₀ _ h1pos.ne'
  have hρlt : ρ < w h1 := by
    rw [hρ, div_lt_iff₀ h1pos, ← sq]; exact hlt
  have hρ1 : ρ ≤ 1 := (hρlt.trans_le h1le).le
  have key : ∀ i, 2 ≤ i → w (H.coeff i) * ρ ^ i < w h1 * ρ := by
    intro i hi
    calc w (H.coeff i) * ρ ^ i ≤ ρ ^ i := mul_le_of_le_one_left' (hc i)
      _ = ρ ^ (i - 1) * ρ := by rw [← pow_succ]; congr 1; omega
      _ ≤ ρ * ρ := mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hρ1 (by omega)) (by positivity)
      _ < w h1 * ρ := mul_lt_mul_of_pos_right hρlt hρ0
  have hyp1 : ∀ i, w (H.coeff i) * ρ ^ i ≤ w (H.coeff 1) * ρ ^ 1 := by
    intro i
    rw [c1, pow_one]
    rcases i with _ | _ | i
    · rw [c0, pow_zero, mul_one, mul_comm, hρeq]
    · rw [c1, zero_add, pow_one]
    · exact (key _ (by omega)).le
  have hyp0 : ∀ i, w (H.coeff i) * ρ ^ i ≤ w (H.coeff 0) * ρ ^ 0 := by
    intro i
    rw [c0, pow_zero, mul_one, ← hρeq, mul_comm ρ]
    rcases i with _ | _ | i
    · rw [c0, pow_zero, mul_one, ← hρeq, mul_comm ρ]
    · rw [c1, zero_add, pow_one]
    · exact (key _ (by omega)).le
  have closed := (hNP H ρ 1 hH0 hρ0 hyp1).1 (fun i hi => by rw [c1, pow_one]; exact key i hi)
  have opn := (hNP H ρ 0 hH0 hρ0 hyp0).2 (fun i hi => absurd hi (Nat.not_lt_zero _))
  obtain ⟨τ, hτ⟩ := Multiset.card_pos_iff_exists_mem.1 (by rw [closed]; norm_num)
  obtain ⟨hτr, hτle⟩ := Multiset.mem_filter.1 hτ
  have hτρ : w τ = ρ := by
    refine le_antisymm hτle (not_lt.1 fun h => ?_)
    have : τ ∈ H.roots.filter fun τ => w τ < ρ := Multiset.mem_filter.2 ⟨hτr, h⟩
    rw [Multiset.card_eq_zero.1 opn] at this
    exact Multiset.notMem_zero _ this
  have hGθ : G.eval (τ + θ₀) = 0 := by
    rw [← taylor_eval]; exact ((mem_roots hH0).1 hτr).eq_zero
  have hdist : w (τ + θ₀ - θ₀) = ρ := by rw [add_sub_cancel_right, hτρ]
  refine ⟨τ + θ₀, ?_, hGθ, hdist ▸ hρlt, by rw [hdist, hρeq]⟩
  obtain ⟨E, hE⟩ := (hHBasic F).1
  have hIso := hHIso F E hE
  have hGE : ∀ i, G.coeff i ∈ E := fun i => by
    show G.coeff i ∈ (E : Set Ω); rw [hE]; exact (hG i).1
  have hθ₀E : θ₀ ∈ E := by show θ₀ ∈ (E : Set Ω); rw [hE]; exact hθ₀
  have hint : IsIntegral E (τ + θ₀) := isIntegral_of_eval_eq_zero E G hGE hG0 hGθ
  obtain ⟨s, hs⟩ := minpoly_map_dvd_of_eval_eq_zero E G hGE hGθ
  set Mm := ((minpoly E (τ + θ₀)).map (algebraMap E Ω)).comp (X + C θ₀) with hMm
  have hMH : Mm ∣ H := ⟨s.comp (X + C θ₀), by rw [hHdef, taylor_apply, hs, mul_comp]⟩
  have hM0 : Mm ≠ 0 := (((minpoly.monic hint).map _).comp_X_add_C _).ne_zero
  have hroot : ∀ σ ∈ Mm.roots, w σ ≤ ρ := by
    intro σ hσ
    have h := ((mem_roots hM0).1 hσ).eq_zero
    rw [hMm, eval_comp] at h
    simp only [eval_add, eval_X, eval_C] at h
    have := valuation_sub_eq_of_aeval_minpoly_eq_zero hIso hint hθ₀E (a' := σ + θ₀) (by rw [aeval_def, eval₂_eq_eval_map]; exact h)
    rw [add_sub_cancel_right, add_sub_cancel_right] at this
    rw [this, hτρ]
  have hcard : Mm.roots.card ≤ 1 := by
    calc Mm.roots.card = (Mm.roots.filter fun τ => w τ ≤ ρ).card := by
          rw [Multiset.filter_eq_self.2 hroot]
      _ ≤ (H.roots.filter fun τ => w τ ≤ ρ).card :=
          Multiset.card_le_card (Multiset.filter_le_filter _ (roots.le_of_dvd hH0 hMH))
      _ = 1 := closed
  rw [IsAlgClosed.card_roots_eq_natDegree, hMm, natDegree_comp, natDegree_X_add_C, mul_one,
    natDegree_map] at hcard
  have h1' : (minpoly E (τ + θ₀)).natDegree = 1 := le_antisymm hcard (minpoly.natDegree_pos hint)
  obtain ⟨c, hc'⟩ := (minpoly.natDegree_eq_one_iff).1 h1'
  rw [← hE, ← hc']; exact c.2

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.KrasnerLemma
