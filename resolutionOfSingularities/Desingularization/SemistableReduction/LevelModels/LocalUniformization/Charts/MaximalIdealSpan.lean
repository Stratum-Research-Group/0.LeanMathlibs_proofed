import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.StandardPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ValuationResidueField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {r c s : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} {W : Fin s → Ω} {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω}

theorem valuation_eq_one_of_valuation_sub_lt_one {a b : Ω} (ha : w a = 1) (h : w (a - b) < 1) : w b = 1 := by
  have e : b = a + -(a - b) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [Valuation.map_neg, ha]; exact h), ha]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra (groundValuationRing k w) Ω) {a : k} (h : w (algebraMap k Ω a) ≤ 1) : algebraMap k Ω a ∈ R :=
  R.algebraMap_mem (⟨a, h⟩ : groundValuationRing k w)

section
variable {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (h : MemIdealSpan R z f) : MemIdealSpanSupMaximalIdealOfBase R z f := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨0, 0, a, by simp, zero_mem _, ha, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.zero : MemIdealSpanSupMaximalIdealOfBase R z 0 := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.zero

theorem MemIdealSpanSupMaximalIdealOfBase.generator (i : ι) : MemIdealSpanSupMaximalIdealOfBase R z (z i) := MemIdealSpanSupMaximalIdealOfBase.of_memIdealSpan (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.MemIdealSpan.generator i)

theorem MemIdealSpanSupMaximalIdealOfBase.algebraMap_mul {ϖ : k} (hϖ : w (algebraMap k Ω ϖ) < 1) (hg : g ∈ R) : MemIdealSpanSupMaximalIdealOfBase R z (algebraMap k Ω ϖ * g) :=
  ⟨ϖ, g, 0, hϖ, hg, fun _ => zero_mem _, by simp⟩

theorem MemIdealSpanSupMaximalIdealOfBase.mul_left (hg : g ∈ R) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R z (g * f) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine ⟨ϖ, g * a₀, fun i => g * a i, hϖ, mul_mem hg ha₀, fun i => mul_mem hg (ha i), ?_⟩
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem MemIdealSpanSupMaximalIdealOfBase.exists_mul_eq_mul_add_mul_of_le {ϖ ϖ' : k} {a₀ b₀ : Ω} (h : w (algebraMap k Ω ϖ') ≤ w (algebraMap k Ω ϖ)) (ha : a₀ ∈ R) (hb : b₀ ∈ R) :
    ∃ c₀ ∈ R, algebraMap k Ω ϖ * a₀ + algebraMap k Ω ϖ' * b₀ = algebraMap k Ω ϖ * c₀ := by
  by_cases h0 : ϖ = 0
  · have : ϖ' = 0 := by
      by_contra h1
      rw [h0, map_zero, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff] at h
      exact h1 (by simpa using h)
    exact ⟨0, zero_mem _, by simp [h0, this]⟩
  · have hΩ : algebraMap k Ω ϖ ≠ 0 := by simpa using h0
    have hq : w (algebraMap k Ω (ϖ' / ϖ)) ≤ 1 := by
      rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ h zero_le
    refine ⟨a₀ + algebraMap k Ω (ϖ' / ϖ) * b₀, add_mem ha (mul_mem (algebraMap_mem_of_valuation_le_one R hq) hb), ?_⟩
    rw [map_div₀]; field_simp

theorem MemIdealSpanSupMaximalIdealOfBase.add (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f + g) := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  obtain ⟨ϖ', b₀, b, hϖ', hb₀, hb, rfl⟩ := hg
  have hs : ∑ i, a i * z i + ∑ i, b i * z i = ∑ i, (a i + b i) * z i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rcases le_total (w (algebraMap k Ω ϖ')) (w (algebraMap k Ω ϖ)) with h | h
  · obtain ⟨c₀, hc₀, e⟩ := MemIdealSpanSupMaximalIdealOfBase.exists_mul_eq_mul_add_mul_of_le h ha₀ hb₀
    exact ⟨ϖ, c₀, fun i => a i + b i, hϖ, hc₀, fun i => add_mem (ha i) (hb i), by rw [← e, ← hs]; ring⟩
  · obtain ⟨c₀, hc₀, e⟩ := MemIdealSpanSupMaximalIdealOfBase.exists_mul_eq_mul_add_mul_of_le h hb₀ ha₀
    exact ⟨ϖ', c₀, fun i => a i + b i, hϖ', hc₀, fun i => add_mem (ha i) (hb i), by rw [← e, ← hs]; ring⟩

theorem MemIdealSpanSupMaximalIdealOfBase.neg (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : MemIdealSpanSupMaximalIdealOfBase R z (-f) := by
  have := MemIdealSpanSupMaximalIdealOfBase.mul_left (neg_mem (one_mem R)) hf
  simpa using this

theorem MemIdealSpanSupMaximalIdealOfBase.sub (hf : MemIdealSpanSupMaximalIdealOfBase R z f) (hg : MemIdealSpanSupMaximalIdealOfBase R z g) : MemIdealSpanSupMaximalIdealOfBase R z (f - g) := by
  rw [sub_eq_add_neg]; exact MemIdealSpanSupMaximalIdealOfBase.add hf (MemIdealSpanSupMaximalIdealOfBase.neg hg)

theorem MemIdealSpanSupMaximalIdealOfBase.sum {α : Type*} (s : Finset α) {F : α → Ω} (h : ∀ a ∈ s, MemIdealSpanSupMaximalIdealOfBase R z (F a)) :
    MemIdealSpanSupMaximalIdealOfBase R z (∑ a ∈ s, F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MemIdealSpanSupMaximalIdealOfBase.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact MemIdealSpanSupMaximalIdealOfBase.add (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem MemIdealSpanSupMaximalIdealOfBase.lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpanSupMaximalIdealOfBase R z f) : w f < 1 := by
  obtain ⟨ϖ, a₀, a, hϖ, ha₀, ha, rfl⟩ := hf
  refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (MemIdealSpan.valuation_lt_one hR hz ⟨a, ha, rfl⟩))
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hR _ ha₀)) hϖ

end

section
variable {V : Subalgebra (groundValuationRing k w) Ω}

theorem exists_eq_algebraMap_mul_of_valuation_lt_one (hW : ResiduesAlgebraicIndependent k w W) {a : Ω} (ha : a ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range W))) (h1 : w a < 1) :
    ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ a' ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range W)), a = algebraMap k Ω ϖ * a' := by
  classical
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 ha
  rw [map_div₀, hh1, div_one] at h1
  rw [Algebra.adjoin_range_eq_range_aeval] at hg
  obtain ⟨P, hP⟩ := hg
  replace hP : MvPolynomial.aeval W P = g := hP
  subst hP
  let P' : MvPolynomial (Fin s) k := P.map (algebraMap (groundValuationRing k w) k)
  have hAevalEq : MvPolynomial.aeval W P = MvPolynomial.aeval W P' := by
    rw [MvPolynomial.aeval_map_algebraMap]
  by_cases hP0 : P' = 0
  · exact ⟨0, by simp, 0, zero_mem _, by rw [hAevalEq, hP0]; simp⟩
  obtain ⟨d0, hd0, hmax⟩ := P'.support.exists_max_image (fun d => w (algebraMap k Ω (P'.coeff d)))
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  set e := P'.coeff d0 with he
  have he0 : e ≠ 0 := (MvPolynomial.mem_support_iff).1 hd0
  have hwe : w (algebraMap k Ω e) ≠ 0 := by simpa using he0
  have hle : ∀ d, w (algebraMap k Ω (P'.coeff d)) ≤ w (algebraMap k Ω e) := fun d => by
    by_cases hd : d ∈ P'.support
    · exact hmax d hd
    · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  let Q : MvPolynomial (Fin s) k := MvPolynomial.C e⁻¹ * P'
  have hQc : ∀ d, w (algebraMap k Ω (Q.coeff d)) ≤ 1 := fun d => by
    rw [MvPolynomial.coeff_C_mul, map_mul, map_mul, map_inv₀, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hwe), mul_one]
    exact hle d
  have hQ1 : w (MvPolynomial.aeval W Q) = 1 :=
    hW Q hQc ⟨d0, by
      show w (algebraMap k Ω (Q.coeff d0)) = 1
      rw [MvPolynomial.coeff_C_mul, ← he, inv_mul_cancel₀ he0]; simp⟩
  have hPQ : MvPolynomial.aeval W P' = algebraMap k Ω e * MvPolynomial.aeval W Q := by
    rw [map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ he0, map_one, one_mul]
  have hQm : MvPolynomial.aeval W Q ∈ Algebra.adjoin (groundValuationRing k w) (Set.range W) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine Subalgebra.sum_mem _ fun d _ => mul_mem (algebraMap_mem_of_valuation_le_one _ (hQc d)) ?_
    exact Subalgebra.prod_mem _ fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
  refine ⟨e, ?_, _, mem_centerSubalgebra.2 ⟨_, hQm, h, hh, hh1, rfl⟩, by rw [hAevalEq, hPQ, mul_div_assoc]⟩
  rw [hAevalEq, hPQ, map_mul, hQ1, mul_one] at h1
  exact h1

end

section
variable {V : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {θ : Ω}

theorem aeval_mem_of_le_of_mem (hVR : V ≤ R) (hθ : θ ∈ R) (p : V[X]) : aeval θ p ∈ R := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hVR (p.coeff n).2) (pow_mem hθ n)

theorem memIdealSpanSupMaximalIdealOfBase_aeval_of_coeff_lt_one (hVR : V ≤ R) (hθ : θ ∈ R)
    (hV3 : ∀ a ∈ V, w a < 1 → ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ a' ∈ V, a = algebraMap k Ω ϖ * a')
    (p : V[X]) (hp : ∀ i, w (p.coeff i : Ω) < 1) : MemIdealSpanSupMaximalIdealOfBase R z (aeval θ p) := by
  rw [aeval_eq_sum_range]
  refine MemIdealSpanSupMaximalIdealOfBase.sum _ fun n _ => ?_
  obtain ⟨ϖ, hϖ, a', ha', e⟩ := hV3 _ (p.coeff n).2 (hp n)
  rw [Algebra.smul_def]
  show MemIdealSpanSupMaximalIdealOfBase R z ((p.coeff n : Ω) * θ ^ n)
  rw [e, mul_assoc]
  exact MemIdealSpanSupMaximalIdealOfBase.algebraMap_mul hϖ (mul_mem (hVR ha') (pow_mem hθ n))

theorem valuation_coeff_lt_one_of_degree_lt (hV1 : ∀ a ∈ V, w a ≤ 1) (hVinv : ∀ a ∈ V, w a = 1 → a⁻¹ ∈ V) (hθ1 : w θ ≤ 1) {d : ℕ}
    (hmin : ∀ m : V[X], m.Monic → w (aeval θ m) < 1 → d ≤ m.natDegree) :
    ∀ n ≤ d, ∀ p : V[X], p.degree < n → w (aeval θ p) < 1 → ∀ i, w (p.coeff i : Ω) < 1 := by
  intro n
  induction n with
  | zero =>
    intro _ p hp _ i
    rw [(degree_lt_iff_coeff_zero p 0).1 hp i (Nat.zero_le _)]; simp
  | succ n ih =>
    intro hn p hp hs i
    have hc := (degree_lt_iff_coeff_zero p (n + 1)).1 hp
    rcases (hV1 _ (p.coeff n).2).lt_or_eq with hlt | heq
    · have hp' : (p - C (p.coeff n) * X ^ n).degree < (n : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro m hm
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow]
        rcases hm.eq_or_lt with rfl | hm'
        · simp
        · rw [hc m hm', if_neg (by omega)]; simp
      have hs' : w (aeval θ (p - C (p.coeff n) * X ^ n)) < 1 := by
        simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
        refine lt_of_le_of_lt (w.map_sub _ _) (max_lt hs ?_)
        rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hθ1)) hlt
      have h3 := ih (by omega) _ hp' hs' i
      have e : p.coeff i = (p - C (p.coeff n) * X ^ n).coeff i + (if i = n then p.coeff n else 0) := by
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp
      rw [e, Subalgebra.coe_add]
      refine lt_of_le_of_lt (w.map_add _ _) (max_lt h3 ?_)
      split_ifs
      · exact hlt
      · simp
    · exfalso
      have ha0 : p.coeff n ≠ 0 := by
        intro h; rw [h] at heq; simp at heq
      have hnd : p.natDegree = n :=
        le_antisymm (natDegree_le_iff_coeff_eq_zero.2 fun N hN => hc N hN) (le_natDegree_of_ne_zero ha0)
      have ha0' : (p.coeff n : Ω) ≠ 0 := fun h => ha0 (Subtype.ext h)
      have hb : (⟨(p.coeff n : Ω)⁻¹, hVinv _ (p.coeff n).2 heq⟩ : V) * p.leadingCoeff = 1 := by
        rw [leadingCoeff, hnd]; exact Subtype.ext (inv_mul_cancel₀ ha0')
      have hm := monic_C_mul_of_mul_leadingCoeff_eq_one hb
      have h4 := hmin _ hm (by
        rw [map_mul, aeval_C, map_mul]
        have : w (algebraMap V Ω ⟨(p.coeff n : Ω)⁻¹, hVinv _ (p.coeff n).2 heq⟩) = 1 := by
          show w ((p.coeff n : Ω)⁻¹) = 1
          rw [map_inv₀, heq, inv_one]
        rw [this, one_mul]; exact hs)
      have h5 := natDegree_C_mul_le (⟨(p.coeff n : Ω)⁻¹, hVinv _ (p.coeff n).2 heq⟩ : V) p
      omega

end

section
variable {V : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {θ : Ω}

theorem aeval_eq_aeval_modByMonic_add_mul {m : V[X]} (hm : m.Monic) (q : V[X]) :
    aeval θ q = aeval θ (q %ₘ m) + aeval θ m * aeval θ (q /ₘ m) := by
  have e := congrArg (aeval θ) (modByMonic_add_div q m)
  rw [map_add, map_mul] at e
  exact e.symm

theorem aeval_derivative_eq_modByMonic_add {m : V[X]} (hm : m.Monic) (q : V[X]) :
    aeval θ (derivative q) = aeval θ (derivative (q %ₘ m)) +
      (aeval θ (derivative m) * aeval θ (q /ₘ m) + aeval θ m * aeval θ (derivative (q /ₘ m))) := by
  have e := congrArg (fun P => aeval θ (derivative P)) (modByMonic_add_div q m)
  simp only [derivative_add, derivative_mul, map_add, map_mul] at e
  exact e.symm

theorem valuation_coeff_derivative_lt_one (hV1 : ∀ a ∈ V, w a ≤ 1) (p : V[X]) (hp : ∀ i, w (p.coeff i : Ω) < 1) (i : ℕ) :
    w ((derivative p).coeff i : Ω) < 1 := by
  rw [coeff_derivative, Subalgebra.coe_mul, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hV1 _ (Subtype.property _))) (hp _)

theorem memIdealSpanSupMaximalIdealOfBase_aeval_of_monic (hVR : V ≤ R) (hR1 : ∀ f ∈ R, w f ≤ 1) (hRinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hV3 : ∀ a ∈ V, w a < 1 → ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ a' ∈ V, a = algebraMap k Ω ϖ * a')
    (hz : ∀ i, w (z i) < 1) (hθ : θ ∈ R)
    {G0 : V[X]} (hG0 : MemIdealSpanSupMaximalIdealOfBase R z (aeval θ G0)) (hG1 : w (aeval θ (derivative G0)) = 1)
    {m : V[X]} (hm : m.Monic) (hms : w (aeval θ m) < 1) (hr : ∀ i, w ((G0 %ₘ m).coeff i : Ω) < 1) :
    MemIdealSpanSupMaximalIdealOfBase R z (aeval θ m) := by
  have hV1 : ∀ a ∈ V, w a ≤ 1 := fun a ha => hR1 _ (hVR ha)
  have e0 := aeval_eq_aeval_modByMonic_add_mul (θ := θ) hm G0
  have e1 := aeval_derivative_eq_modByMonic_add (θ := θ) hm G0
  have hrI : MemIdealSpanSupMaximalIdealOfBase R z (aeval θ (G0 %ₘ m)) := memIdealSpanSupMaximalIdealOfBase_aeval_of_coeff_lt_one hVR hθ hV3 _ hr
  have hr' : w (aeval θ (derivative (G0 %ₘ m))) < 1 :=
    MemIdealSpanSupMaximalIdealOfBase.lt_one (z := z) hR1 hz (memIdealSpanSupMaximalIdealOfBase_aeval_of_coeff_lt_one hVR hθ hV3 _ (valuation_coeff_derivative_lt_one hV1 _ hr))
  have hprod : w (aeval θ (derivative m) * aeval θ (G0 /ₘ m)) = 1 := by
    refine valuation_eq_one_of_valuation_sub_lt_one hG1 ?_
    have : aeval θ (derivative G0) - aeval θ (derivative m) * aeval θ (G0 /ₘ m) =
        aeval θ (derivative (G0 %ₘ m)) + aeval θ m * aeval θ (derivative (G0 /ₘ m)) := by rw [e1]; ring
    rw [this]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt hr' ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hR1 _ (aeval_mem_of_le_of_mem hVR hθ _))) hms
  have hq1 : w (aeval θ (G0 /ₘ m)) = 1 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hR1 _ (aeval_mem_of_le_of_mem hVR hθ (G0 /ₘ m))) hne
    have h2 : w (aeval θ (derivative m)) * w (aeval θ (G0 /ₘ m)) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hR1 _ (aeval_mem_of_le_of_mem hVR hθ _))) hlt
    rw [← map_mul, hprod] at h2
    exact lt_irrefl _ h2
  have hq0 : aeval θ (G0 /ₘ m) ≠ 0 := by
    intro h; rw [h, map_zero] at hq1; exact zero_ne_one hq1
  have e2 : aeval θ m = (aeval θ (G0 /ₘ m))⁻¹ * (aeval θ G0 - aeval θ (G0 %ₘ m)) := by
    rw [e0]; field_simp; ring
  rw [e2]
  exact MemIdealSpanSupMaximalIdealOfBase.mul_left (hRinv _ (aeval_mem_of_le_of_mem hVR hθ _) hq1) (MemIdealSpanSupMaximalIdealOfBase.sub hG0 hrI)

theorem memIdealSpanSupMaximalIdealOfBase_aeval_of_lt_one (hVR : V ≤ R) (hR1 : ∀ f ∈ R, w f ≤ 1) (hRinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hVinv : ∀ a ∈ V, w a = 1 → a⁻¹ ∈ V)
    (hV3 : ∀ a ∈ V, w a < 1 → ∃ ϖ : k, w (algebraMap k Ω ϖ) < 1 ∧ ∃ a' ∈ V, a = algebraMap k Ω ϖ * a')
    (hz : ∀ i, w (z i) < 1) (hθ : θ ∈ R)
    {G0 : V[X]} (hG0m : G0.Monic) (hG0 : MemIdealSpanSupMaximalIdealOfBase R z (aeval θ G0)) (hG1 : w (aeval θ (derivative G0)) = 1)
    (p : V[X]) (hp : w (aeval θ p) < 1) : MemIdealSpanSupMaximalIdealOfBase R z (aeval θ p) := by
  classical
  have hV1 : ∀ a ∈ V, w a ≤ 1 := fun a ha => hR1 _ (hVR ha)
  have hex : ∃ d, ∃ m : V[X], m.Monic ∧ w (aeval θ m) < 1 ∧ m.natDegree = d :=
    ⟨_, G0, hG0m, MemIdealSpanSupMaximalIdealOfBase.lt_one hR1 hz hG0, rfl⟩
  obtain ⟨m, hm, hms, hmd⟩ := Nat.find_spec hex
  have hmin : ∀ m' : V[X], m'.Monic → w (aeval θ m') < 1 → Nat.find hex ≤ m'.natDegree :=
    fun m' h1 h2 => Nat.find_min' hex ⟨m', h1, h2, rfl⟩
  have hrem : ∀ q : V[X], w (aeval θ q) < 1 → ∀ i, w ((q %ₘ m).coeff i : Ω) < 1 := by
    intro q hq
    refine valuation_coeff_lt_one_of_degree_lt hV1 hVinv (hR1 _ hθ) hmin _ le_rfl _ ?_ ?_
    · rw [← hmd, ← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt q hm
    · have e : aeval θ (q %ₘ m) = aeval θ q - aeval θ m * aeval θ (q /ₘ m) := by
        rw [aeval_eq_aeval_modByMonic_add_mul (θ := θ) hm q]; ring
      rw [e]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt hq ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hR1 _ (aeval_mem_of_le_of_mem hVR hθ _))) hms
  have hmI := memIdealSpanSupMaximalIdealOfBase_aeval_of_monic hVR hR1 hRinv hV3 hz hθ hG0 hG1 hm hms (hrem G0 (MemIdealSpanSupMaximalIdealOfBase.lt_one hR1 hz hG0))
  rw [aeval_eq_aeval_modByMonic_add_mul (θ := θ) hm p, mul_comm]
  exact MemIdealSpanSupMaximalIdealOfBase.add (memIdealSpanSupMaximalIdealOfBase_aeval_of_coeff_lt_one hVR hθ hV3 _ (hrem p hp)) (MemIdealSpanSupMaximalIdealOfBase.mul_left (aeval_mem_of_le_of_mem hVR hθ _) hmI)

end

section
variable {V : Subalgebra (groundValuationRing k w) Ω} {x0 θ : Ω}

theorem memIdealSpanSupMaximalIdealOfBase_mul_sub_mul {ι : Type} [Fintype ι] {z : ι → Ω} {a b a' b' : Ω} (ha : a ∈ R) (hb' : b' ∈ R)
    (h1 : MemIdealSpanSupMaximalIdealOfBase R z (a - a')) (h2 : MemIdealSpanSupMaximalIdealOfBase R z (b - b')) : MemIdealSpanSupMaximalIdealOfBase R z (a * b - a' * b') := by
  have e : a * b - a' * b' = a * (b - b') + b' * (a - a') := by ring
  rw [e]; exact MemIdealSpanSupMaximalIdealOfBase.add (MemIdealSpanSupMaximalIdealOfBase.mul_left ha h2) (MemIdealSpanSupMaximalIdealOfBase.mul_left hb' h1)

theorem exists_sub_memIdealSpanSupMaximalIdealOfBase_of_mem_adjoin (hVR : V ≤ R) (hWV : ∀ l, W l ∈ V)
    (hAR : Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))) ≤ R) {g : Ω}
    (hg : g ∈ Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) :
    ∃ e : V, MemIdealSpanSupMaximalIdealOfBase R (maxIdealGenerators x0 x y) (g - e) := by
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨i | i | i, rfl⟩
    · exact ⟨0, by simpa [maxIdealGenerators] using MemIdealSpanSupMaximalIdealOfBase.generator (R := R) (z := maxIdealGenerators a x y) (Sum.inl ())⟩
    · exact ⟨0, by simpa [maxIdealGenerators] using MemIdealSpanSupMaximalIdealOfBase.generator (R := R) (z := maxIdealGenerators x0 x y) (Sum.inr (Sum.inl i))⟩
    · exact ⟨0, by simpa [maxIdealGenerators] using MemIdealSpanSupMaximalIdealOfBase.generator (R := R) (z := maxIdealGenerators x0 x y) (Sum.inr (Sum.inr i))⟩
    · exact ⟨⟨W i, hWV i⟩, by simpa using MemIdealSpanSupMaximalIdealOfBase.zero⟩
  | algebraMap a =>
    refine ⟨algebraMap (groundValuationRing k w) V a, ?_⟩
    have : ((algebraMap (groundValuationRing k w) V a : V) : Ω) = algebraMap (groundValuationRing k w) Ω a := rfl
    rw [this, sub_self]; exact MemIdealSpanSupMaximalIdealOfBase.zero
  | add a b _ _ ha hb =>
    obtain ⟨e, he⟩ := ha
    obtain ⟨e', he'⟩ := hb
    refine ⟨e + e', ?_⟩
    have : a + b - ((e + e' : V) : Ω) = (a - e) + (b - e') := by rw [Subalgebra.coe_add]; ring
    rw [this]; exact MemIdealSpanSupMaximalIdealOfBase.add he he'
  | mul a b ha' _ ha hb =>
    obtain ⟨e, he⟩ := ha
    obtain ⟨e', he'⟩ := hb
    refine ⟨e * e', ?_⟩
    rw [Subalgebra.coe_mul]
    exact memIdealSpanSupMaximalIdealOfBase_mul_sub_mul (hAR ha') (hVR e'.2) he he'

theorem exists_sub_aeval_memIdealSpanSupMaximalIdealOfBase (hVR : V ≤ R) (hWV : ∀ l, W l ∈ V)
    (hAR : Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))) ≤ R) {g : Ω}
    (hg : g ∈ Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))) :
    ∃ P : V[X], MemIdealSpanSupMaximalIdealOfBase R (maxIdealGenerators x0 x y) (g - aeval θ P) := by
  have hθ : θ ∈ R := hAR (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hAR0 : Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))) ≤ R :=
    (Algebra.adjoin_mono (Set.subset_insert _ _)).trans hAR
  induction hg using Algebra.adjoin_induction with
  | mem a ha =>
    rcases ha with rfl | ha
    · exact ⟨X, by rw [aeval_X, sub_self]; exact MemIdealSpanSupMaximalIdealOfBase.zero⟩
    · obtain ⟨e, he⟩ := exists_sub_memIdealSpanSupMaximalIdealOfBase_of_mem_adjoin hVR hWV hAR0 (Algebra.subset_adjoin ha)
      exact ⟨C e, by rw [aeval_C]; exact he⟩
  | algebraMap a =>
    obtain ⟨e, he⟩ := exists_sub_memIdealSpanSupMaximalIdealOfBase_of_mem_adjoin (x0 := x0) (x := x) (y := y) hVR hWV hAR0 (Subalgebra.algebraMap_mem _ a)
    exact ⟨C e, by rw [aeval_C]; exact he⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    refine ⟨P + Q, ?_⟩
    have : a + b - aeval θ (P + Q) = (a - aeval θ P) + (b - aeval θ Q) := by rw [map_add]; ring
    rw [this]; exact MemIdealSpanSupMaximalIdealOfBase.add hP hQ
  | mul a b ha' _ ha hb =>
    obtain ⟨P, hP⟩ := ha
    obtain ⟨Q, hQ⟩ := hb
    refine ⟨P * Q, ?_⟩
    rw [map_mul]
    exact memIdealSpanSupMaximalIdealOfBase_mul_sub_mul (hAR ha') (aeval_mem_of_le_of_mem hVR hθ Q) hP hQ

end

section
variable {V : Subalgebra (groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {θ : Ω}

theorem memIdealSpanSupMaximalIdealOfBase_eval (hθ : θ ∈ R) (D : Polynomial Ω) (hD : ∀ j, MemIdealSpanSupMaximalIdealOfBase R z (D.coeff j)) : MemIdealSpanSupMaximalIdealOfBase R z (D.eval θ) := by
  rw [eval_eq_sum_range]
  refine MemIdealSpanSupMaximalIdealOfBase.sum _ fun n _ => ?_
  rw [mul_comm]; exact MemIdealSpanSupMaximalIdealOfBase.mul_left (pow_mem hθ n) (hD n)

theorem memIdealSpanSupMaximalIdealOfBase_coeff_derivative (D : Polynomial Ω) (hD : ∀ j, MemIdealSpanSupMaximalIdealOfBase R z (D.coeff j)) (j : ℕ) : MemIdealSpanSupMaximalIdealOfBase R z ((derivative D).coeff j) := by
  rw [coeff_derivative, mul_comm]
  exact MemIdealSpanSupMaximalIdealOfBase.mul_left (add_mem (natCast_mem R j) (one_mem R)) (hD _)

theorem exists_monic_memIdealSpanSupMaximalIdealOfBase_eval_sub (hθ : θ ∈ R) {G : Polynomial Ω} (hGm : G.Monic) (hc : ∀ n, ∃ e : V, MemIdealSpanSupMaximalIdealOfBase R z (G.coeff n - e)) :
    ∃ G0 : V[X], G0.Monic ∧ MemIdealSpanSupMaximalIdealOfBase R z (G.eval θ - aeval θ G0) ∧
      MemIdealSpanSupMaximalIdealOfBase R z ((derivative G).eval θ - aeval θ (derivative G0)) := by
  classical
  choose e he using hc
  have hcs : ∀ j, (∑ i ∈ Finset.range G.natDegree, C (e i) * X ^ i : V[X]).coeff j =
      if j < G.natDegree then e j else 0 := by
    intro j
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_range]
  have hdeg : (∑ i ∈ Finset.range G.natDegree, C (e i) * X ^ i : V[X]).degree < (G.natDegree : WithBot ℕ) := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [hcs, if_neg (by omega)]
  refine ⟨X ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, C (e i) * X ^ i, monic_X_pow_add hdeg, ?_⟩
  set G0 : V[X] := X ^ G.natDegree + ∑ i ∈ Finset.range G.natDegree, C (e i) * X ^ i with hG0
  have hD : ∀ j, MemIdealSpanSupMaximalIdealOfBase R z ((G - G0.map (algebraMap V Ω)).coeff j) := by
    intro j
    rw [coeff_sub, coeff_map, hG0, coeff_add, hcs, coeff_X_pow]
    rcases lt_trichotomy j G.natDegree with h | h | h
    · rw [if_neg (by omega), if_pos h, zero_add]; exact he j
    · rw [if_pos h, if_neg (by omega), add_zero, h, hGm.coeff_natDegree, map_one, sub_self]; exact MemIdealSpanSupMaximalIdealOfBase.zero
    · rw [if_neg (by omega), if_neg (by omega), add_zero, coeff_eq_zero_of_natDegree_lt h, map_zero, sub_self]
      exact MemIdealSpanSupMaximalIdealOfBase.zero
  constructor
  · have := memIdealSpanSupMaximalIdealOfBase_eval hθ _ hD
    rwa [eval_sub, eval_map_algebraMap] at this
  · have := memIdealSpanSupMaximalIdealOfBase_eval hθ _ (memIdealSpanSupMaximalIdealOfBase_coeff_derivative _ hD)
    rwa [derivative_sub, derivative_map, eval_sub, eval_map_algebraMap] at this

end

theorem memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators {x0 θ : Ω} {G : Polynomial Ω}
    (hx0 : w x0 < 1) (hxlt : ∀ i, w (x i) < 1) (hylt : ∀ j, w (y j) < 1) (hW : ResiduesAlgebraicIndependent k w W) (hθ1 : w θ ≤ 1)
    (hGm : G.Monic)
    (hGc : ∀ n, G.coeff n ∈ Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))
    (hG0 : G.eval θ = 0) (hG1 : w ((derivative G).eval θ) = 1)
    {f : Ω} (hf : f ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W)))))))
    (h1 : w f < 1) :
    MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range (Sum.elim x (Sum.elim y W))))))) (maxIdealGenerators x0 x y) f := by
  set T := Sum.elim x (Sum.elim y W) with hT
  set A := Algebra.adjoin (groundValuationRing k w) (insert θ (insert x0 (Set.range T))) with hA
  have hT1 : ∀ i, w (T i) ≤ 1 := by
    rintro (i | i | i)
    · exact (hxlt i).le
    · exact (hylt i).le
    · exact (ResidueIndependence.valuation_eq_one hW i).le
  have hA1 : ∀ f ∈ A, w f ≤ 1 := ValuationLeOneSubalgebra.valuation_le_one_of_mem_adjoin (by
    rintro a (rfl | rfl | ⟨i, rfl⟩)
    · exact hθ1
    · exact hx0.le
    · exact hT1 i)
  have hR1 : ∀ f ∈ localizationAtCenterSubalgebra w A, w f ≤ 1 := valuation_le_one_of_mem_centerSubalgebra hA1
  have hVR : localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range W)) ≤ localizationAtCenterSubalgebra w A := centerSubalgebra_mono (Algebra.adjoin_mono (by
    rintro _ ⟨l, rfl⟩
    exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨Sum.inr (Sum.inr l), rfl⟩)))
  have hWV : ∀ l, W l ∈ localizationAtCenterSubalgebra w (Algebra.adjoin (groundValuationRing k w) (Set.range W)) :=
    fun l => le_centerSubalgebra _ (Algebra.subset_adjoin ⟨l, rfl⟩)
  have hz : ∀ i, w (maxIdealGenerators x0 x y i) < 1 := by
    rintro (i | i | i)
    · exact hx0
    · exact hxlt i
    · exact hylt i
  have hθ : θ ∈ localizationAtCenterSubalgebra w A := le_centerSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hAR0 : Algebra.adjoin (groundValuationRing k w) (insert x0 (Set.range T)) ≤ localizationAtCenterSubalgebra w A :=
    (Algebra.adjoin_mono (Set.subset_insert _ _)).trans (le_centerSubalgebra A)
  obtain ⟨G0, hG0m, hG0a, hG0b⟩ := exists_monic_memIdealSpanSupMaximalIdealOfBase_eval_sub (z := maxIdealGenerators x0 x y) hθ hGm fun n => exists_sub_memIdealSpanSupMaximalIdealOfBase_of_mem_adjoin hVR hWV hAR0 (hGc n)
  have hG0I : MemIdealSpanSupMaximalIdealOfBase (localizationAtCenterSubalgebra w A) (maxIdealGenerators x0 x y) (aeval θ G0) := by
    rw [hG0, zero_sub] at hG0a
    simpa using MemIdealSpanSupMaximalIdealOfBase.neg hG0a
  have hG01 : w (aeval θ (derivative G0)) = 1 := valuation_eq_one_of_valuation_sub_lt_one hG1 (MemIdealSpanSupMaximalIdealOfBase.lt_one hR1 hz hG0b)
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := mem_centerSubalgebra.1 hf
  rw [map_div₀, hh1, div_one] at h1
  obtain ⟨P, hP⟩ := exists_sub_aeval_memIdealSpanSupMaximalIdealOfBase hVR hWV (le_centerSubalgebra A) hg
  have hPs : w (aeval θ P) < 1 := by
    have e : aeval θ P = g - (g - aeval θ P) := by ring
    rw [e]
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt h1 (MemIdealSpanSupMaximalIdealOfBase.lt_one hR1 hz hP))
  have hAevalMemSpan := memIdealSpanSupMaximalIdealOfBase_aeval_of_lt_one hVR hR1 (fun f hf h => inv_mem_centerSubalgebra hf h) (fun a ha h => inv_mem_centerSubalgebra ha h)
    (fun a ha h => exists_eq_algebraMap_mul_of_valuation_lt_one hW ha h) hz hθ hG0m hG0I hG01 P hPs
  have e : g / h = h⁻¹ * ((g - aeval θ P) + aeval θ P) := by rw [sub_add_cancel, div_eq_inv_mul]
  rw [e]
  exact MemIdealSpanSupMaximalIdealOfBase.mul_left (inv_mem_centerSubalgebra (le_centerSubalgebra A hh) hh1) (MemIdealSpanSupMaximalIdealOfBase.add hP hAevalMemSpan)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.SimpleRoots
