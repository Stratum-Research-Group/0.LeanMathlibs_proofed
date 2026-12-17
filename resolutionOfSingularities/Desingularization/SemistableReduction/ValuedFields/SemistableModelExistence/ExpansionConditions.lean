import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.IntegralPolynomialEvaluation.HenselRoot
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.HenselExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable {l : IntermediateField k Ω}

noncomputable abbrev FirstCondition (S : MonomialChart w l) (θ θ₁ : Ω) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) (insert θ (insert θ₁ (Set.range (translatedCoordinate S))))

noncomputable abbrev ZerothCondition (S : MonomialChart w l) (θ₁ : Ω) : Subalgebra (valuationRing k w) Ω :=
  Algebra.adjoin (valuationRing k w) (insert θ₁ (Set.range (translatedParameter S 0 0)))

def coordinates (S : MonomialChart w l) : Option (Fin S.r) → Ω := fun o => o.elim S.x0 S.x

theorem valuation_lt_one (S : MonomialChart w l) (o : Option (Fin S.r)) : w (coordinates S o) < 1 := by
  rcases o with _ | i
  · exact S.x0_mem.2
  · exact (S.x_mem i).2

theorem translate_mem (S : MonomialChart w l) (o : Option S.Index) : translatedParameter S 0 0 o ∈ S.R := by
  rcases o with _ | i | i | i
  · exact zero_mem _
  · exact zero_mem _
  · exact (S.y_mem i).1
  · exact S.W_mem i

theorem translate_mem_integers (S : MonomialChart w l) (o : Option S.Index) : translatedCoordinate S o ∈ S.R := by
  rcases o with _ | i
  · exact S.x0_mem.1
  · exact S.t_mem i

theorem sub_translate (S : MonomialChart w l) (o : Option S.Index) : initialIdeal S.R (coordinates S) (translatedCoordinate S o - translatedParameter S 0 0 o) := by
  rcases o with _ | i | i | i
  · show initialIdeal S.R (coordinates S) (S.x0 - 0)
    rw [sub_zero]; exact initialIdeal.of_mem_generators (none : Option (Fin S.r))
  · show initialIdeal S.R (coordinates S) (S.x i - 0)
    rw [sub_zero]; exact initialIdeal.of_mem_generators (some i)
  · show initialIdeal S.R (coordinates S) (S.y i - S.y i)
    rw [sub_self]; exact initialIdeal.zero
  · show initialIdeal S.R (coordinates S) (S.W i - S.W i)
    rw [sub_self]; exact initialIdeal.zero

theorem specialization_sub (S : MonomialChart w l) (Q : (MvPolynomial (Option S.Index) (valuationRing k w))[X]) {b : Ω} (hb : b ∈ S.R) :
    initialIdeal S.R (coordinates S) ((specialization Q (translatedCoordinate S)).eval b - (specialization Q (translatedParameter S 0 0)).eval b) :=
  map_sub_mem_ideal (translate_mem_integers S) (translate_mem S) (sub_translate S) Q hb

theorem root_mem {S : MonomialChart w l} {θ : Ω} {G : Polynomial Ω} (hS : S.IsStandard θ G) : θ ∈ S.R := by
  rw [hS.2.2.2.2.2]
  exact le_center _ ((le_sup_right : Algebra.adjoin (valuationRing k w) {θ} ≤ S.base ⊔ _) (Algebra.subset_adjoin rfl))

theorem exists_root_approx (hH : ValuedFieldExtensions.HenselLemma k Ω w) {S : MonomialChart w l} {θ : Ω}
    {G : Polynomial Ω} (hS : S.IsStandard θ G) {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]}
    (hGt : specialization Gt (translatedCoordinate S) = G) :
    ∃ θ₁ : Ω, (specialization Gt (translatedParameter S 0 0)).eval θ₁ = 0 ∧ w (θ - θ₁) < 1 ∧
      w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) = 1 := by
  have hθ := root_mem hS
  have hθ1 : w θ ≤ 1 := S.le_one hθ
  have ht0 : ∀ i, w (translatedParameter S 0 0 i) ≤ 1 := fun i => S.le_one (translate_mem S i)
  have hSle : ∀ f ∈ S.R, w f ≤ 1 := fun f hf => S.le_one hf
  have hx : ∀ o, w (coordinates S o) < 1 := valuation_lt_one S
  have h1 : w ((specialization Gt (translatedParameter S 0 0)).eval θ) < 1 := by
    have := (specialization_sub S Gt hθ).valuation_lt_one hSle hx
    have e : (specialization Gt (translatedCoordinate S)).eval θ = 0 := by rw [hGt]; exact hS.2.2.2.1
    rwa [e, zero_sub, Valuation.map_neg] at this
  have h2 : w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ) = 1 := by
    have h := (specialization_sub S (derivative Gt) hθ).valuation_lt_one hSle hx
    have e : w ((specialization (derivative Gt) (translatedCoordinate S)).eval θ) = 1 := by
      rw [← isUnit_derivative_eval, hGt]; exact hS.2.2.2.2.1
    rw [isUnit_derivative_eval]; exact eq_one_of_valuation_sub_one_lt_one e h
  obtain ⟨θ₁, -, hr, hd, -⟩ := hH.1 ⊤ (specialization Gt (translatedParameter S 0 0)) θ
    (fun i => ⟨exists_root_henselization _, valuation_coeff_le_one ht0 Gt i⟩) (exists_root_henselization θ) hθ1
    (by rw [h2, one_pow]; exact h1)
  rw [h2] at hd
  have hθ₁ : w θ₁ ≤ 1 := by
    have : θ₁ = (θ₁ - θ) + θ := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le hd.le hθ1)
  refine ⟨θ₁, hr, by rwa [Valuation.map_sub_swap], ?_⟩
  have hc : ∀ i, (derivative (specialization Gt (translatedParameter S 0 0))).coeff i ∈ ValuationSubringAdjoin.valuationSubring (k := k) (w := w) := by
    intro i; rw [isUnit_derivative_eval]; exact valuation_coeff_le_one ht0 _ i
  obtain ⟨H, hH1, e⟩ := eval_add_eq_add_derivative_mul_add_sq_mul (B := ValuationSubringAdjoin.valuationSubring (k := k) (w := w)) hc
    (a := θ₁) (b := θ) hθ₁ hθ1
  have hc2 : ∀ i, w ((derivative (derivative (specialization Gt (translatedParameter S 0 0)))).coeff i) ≤ 1 := by
    intro i; rw [isUnit_derivative_eval, isUnit_derivative_eval]; exact valuation_coeff_le_one ht0 _ i
  have hin : w ((derivative (derivative (specialization Gt (translatedParameter S 0 0)))).eval θ + (θ₁ - θ) * H) ≤ 1 :=
    (w.map_add _ _).trans (max_le (valuation_eval_le_one hc2 hθ1) (mul_lt_one_of_le_one_of_lt_one hd hH1).le)
  rw [e, Valuation.map_add_eq_of_lt_left w (by rw [h2]; exact mul_lt_one_of_le_one_of_lt_one hd hin), h2]

theorem radius_le {S : MonomialChart w l} {θ θ₁ : Ω} {G : Polynomial Ω} (hS : S.IsStandard θ G) :
    S.R ≤ center w (FirstCondition S θ θ₁) := by
  rw [hS.2.2.2.2.2]
  refine center_mono (sup_le (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_))
  · rintro z (rfl | ⟨i, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨none, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨some i, rfl⟩))
  · rintro z rfl
    exact Algebra.subset_adjoin (Or.inl rfl)

theorem unitBound_le_one {S : MonomialChart w l} {θ θ₁ : Ω} {G : Polynomial Ω}
    (hS : S.IsStandard θ G) (h1 : w (θ - θ₁) < 1) : ∀ f ∈ FirstCondition S θ θ₁, w f ≤ 1 := by
  have hθ1 : w θ ≤ 1 := S.le_one (root_mem hS)
  have hθ₁1 : w θ₁ ≤ 1 := by
    have : θ₁ = θ - (θ - θ₁) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le hθ1 h1.le)
  refine ValuationSubringAdjoin.adjoin_le_one ?_
  rintro z (rfl | rfl | ⟨i, rfl⟩)
  · exact hθ1
  · exact hθ₁1
  · exact S.le_one (translate_mem_integers S i)

theorem translate_pow_mem_unitBound (S : MonomialChart w l) (θ θ₁ : Ω) (o : Option S.Index) : translatedParameter S 0 0 o ∈ FirstCondition S θ θ₁ := by
  rcases o with _ | i | i | i
  · exact zero_mem _
  · exact zero_mem _
  · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨some (Sum.inr (Sum.inl i)), rfl⟩))
  · exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨some (Sum.inr (Sum.inr i)), rfl⟩))

theorem valuation_expansion_bound {S : MonomialChart w l} {θ θ₁ : Ω} {G : Polynomial Ω}
    (hS : S.IsStandard θ G) {Gt : (MvPolynomial (Option S.Index) (valuationRing k w))[X]} (hGt : specialization Gt (translatedCoordinate S) = G)
    (h0 : (specialization Gt (translatedParameter S 0 0)).eval θ₁ = 0) (h1 : w (θ - θ₁) < 1)
    (h2 : w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁) = 1) :
    initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (θ - θ₁) := by
  have hθR := root_mem hS
  have hθB : θ ∈ FirstCondition S θ θ₁ := Algebra.subset_adjoin (Or.inl rfl)
  have hθ₁B : θ₁ ∈ FirstCondition S θ θ₁ := Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have hBle := unitBound_le_one hS h1
  have hc : ∀ i, (specialization Gt (translatedParameter S 0 0)).coeff i ∈ FirstCondition S θ θ₁ := by
    intro i; rw [specialization, coeff_map]; exact aeval_mem_integer (translate_pow_mem_unitBound S θ θ₁) _
  obtain ⟨H, hH, e⟩ := eval_add_eq_add_derivative_mul_add_sq_mul hc hθB hθ₁B
  rw [h0, zero_add] at e
  have hdc : ∀ i, (derivative (specialization Gt (translatedParameter S 0 0))).coeff i ∈ FirstCondition S θ θ₁ := by
    intro i; rw [coeff_derivative]
    exact mul_mem (hc _) (add_mem (_root_.natCast_mem _ _) (one_mem _))
  have hE : (derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁ + (θ - θ₁) * H ∈ FirstCondition S θ θ₁ :=
    add_mem (eval_mem_integer hdc hθ₁B) (mul_mem (sub_mem hθB hθ₁B) hH)
  have hE1 : w ((derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁ + (θ - θ₁) * H) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left w (by rw [h2]; exact mul_lt_one_of_le_one_of_lt_one h1 (hBle H hH)), h2]
  have hE0 : (derivative (specialization Gt (translatedParameter S 0 0))).eval θ₁ + (θ - θ₁) * H ≠ 0 := by
    intro h; rw [h] at hE1; simp at hE1
  have hSR := radius_le (θ₁ := θ₁) hS
  have hd := initialIdeal.mono hSR (specialization_sub S Gt hθR)
  have e0 : (specialization Gt (translatedCoordinate S)).eval θ = 0 := by rw [hGt]; exact hS.2.2.2.1
  rw [e0] at hd
  have hd' := (initialIdeal.zero (R := center w (FirstCondition S θ θ₁)) (z := coordinates S)).sub hd
  rw [show (0 : Ω) - (0 - (specialization Gt (translatedParameter S 0 0)).eval θ) = (specialization Gt (translatedParameter S 0 0)).eval θ by ring, e] at hd'
  have := initialIdeal.mul_left (inv_mem_center (le_center _ hE) hE1) hd'
  have e3 : ∀ a b : Ω, b ≠ 0 → b⁻¹ * (a * b) = a := fun a b hb => by field_simp
  rwa [e3 _ _ hE0] at this

theorem initialBound_le (S : MonomialChart w l) (θ θ₁ : Ω) : ZerothCondition S θ₁ ≤ FirstCondition S θ θ₁ := by
  refine Algebra.adjoin_le ?_
  rintro z (rfl | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  · exact translate_pow_mem_unitBound S θ θ₁ i

theorem expand_zero {S : MonomialChart w l} {θ θ₁ : Ω} (hSR : S.R ≤ center w (FirstCondition S θ θ₁))
    (hk : initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (θ - θ₁)) {f : Ω}
    (hf : f ∈ FirstCondition S θ θ₁) : ∃ f₀ ∈ ZerothCondition S θ₁, initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (f - f₀) := by
  have hle : FirstCondition S θ θ₁ ≤ center w (FirstCondition S θ θ₁) := le_center _
  have hθ₁ : θ₁ ∈ ZerothCondition S θ₁ := Algebra.subset_adjoin (Or.inl rfl)
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨θ₁, hθ₁, hk⟩
    · exact ⟨z, hθ₁, by rw [sub_self]; exact initialIdeal.zero⟩
    · exact ⟨translatedParameter S 0 0 i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩), initialIdeal.mono hSR (sub_translate S i)⟩
  | algebraMap c => exact ⟨_, (ZerothCondition S θ₁).algebraMap_mem c, by rw [sub_self]; exact initialIdeal.zero⟩
  | add f g _ _ hf hg =>
    obtain ⟨f₀, hf₀, hf⟩ := hf
    obtain ⟨g₀, hg₀, hg⟩ := hg
    refine ⟨f₀ + g₀, add_mem hf₀ hg₀, ?_⟩
    have := hf.add hg
    rwa [show f - f₀ + (g - g₀) = f + g - (f₀ + g₀) by ring] at this
  | mul f g hfm _ hf hg =>
    obtain ⟨f₀, hf₀, hf⟩ := hf
    obtain ⟨g₀, hg₀, hg⟩ := hg
    refine ⟨f₀ * g₀, mul_mem hf₀ hg₀, ?_⟩
    have := (initialIdeal.mul_left (hle hfm) hg).add (initialIdeal.mul_left (hle (initialBound_le S θ θ₁ hg₀)) hf)
    rwa [show f * (g - g₀) + g₀ * (f - f₀) = f * g - f₀ * g₀ by ring] at this

theorem expand_one {S : MonomialChart w l} {θ θ₁ : Ω} (hB : ∀ f ∈ FirstCondition S θ θ₁, w f ≤ 1)
    (hSR : S.R ≤ center w (FirstCondition S θ θ₁)) (hk : initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (θ - θ₁)) {f : Ω}
    (hf : f ∈ center w (FirstCondition S θ θ₁)) :
    ∃ f₀ ∈ center w (ZerothCondition S θ₁), initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (f - f₀) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨g₀, hg₀, hgm⟩ := expand_zero hSR hk hg
  obtain ⟨h₀, hh₀, hhm⟩ := expand_zero hSR hk hh
  have hlt : w (h - h₀) < 1 := hhm.valuation_lt_one (center_le_one hB) (valuation_lt_one S)
  have hh₀1 : w h₀ = 1 := eq_one_of_valuation_sub_one_lt_one hh1 hlt
  have h0 : h ≠ 0 := by rintro rfl; simp at hh1
  have h₀0 : h₀ ≠ 0 := by rintro rfl; simp at hh₀1
  have hle := le_center (w := w) (FirstCondition S θ θ₁)
  have hle0 := initialBound_le S θ θ₁
  refine ⟨g₀ / h₀, ⟨g₀, hg₀, h₀, hh₀, hh₀1, rfl⟩, ?_⟩
  have hinv : (h * h₀)⁻¹ ∈ center w (FirstCondition S θ θ₁) :=
    inv_mem_center (hle (mul_mem hh (hle0 hh₀))) (by rw [map_mul, hh1, hh₀1, one_mul])
  have := initialIdeal.mul_left hinv ((initialIdeal.mul_left (hle (hle0 hh₀)) hgm).sub
    (initialIdeal.mul_left (hle (hle0 hg₀)) hhm))
  rwa [show (h * h₀)⁻¹ * (h₀ * (g - g₀) - g₀ * (h - h₀)) = g / h - g₀ / h₀ by
    field_simp; ring] at this

theorem expand_nat {S : MonomialChart w l} {θ θ₁ μ : Ω} {D : Subalgebra (valuationRing k w) Ω} (hB : ∀ f ∈ FirstCondition S θ θ₁, w f ≤ 1)
    (hSR : S.R ≤ center w (FirstCondition S θ θ₁)) (hk : initialIdeal (center w (FirstCondition S θ θ₁)) (coordinates S) (θ - θ₁)) (hμ : μ ∈ D)
    {z : Option (Fin S.r) → Ω} (hz : ∀ i, z i ∈ D) (hxz : ∀ i, coordinates S i = μ * z i) (N : ℕ) :
    ∀ f ∈ center w (FirstCondition S θ θ₁), ∃ f₀ ∈ center w (ZerothCondition S θ₁), ∃ P ∈ center w (ZerothCondition S θ₁) ⊔ D,
      ∃ r ∈ center w (D ⊔ FirstCondition S θ θ₁), f = f₀ + μ * P + μ ^ N * r := by
  have hR1 : center w (FirstCondition S θ θ₁) ≤ center w (D ⊔ FirstCondition S θ θ₁) := center_mono le_sup_right
  have hDp : D ≤ center w (D ⊔ FirstCondition S θ θ₁) := le_sup_left.trans (le_center _)
  have hS0 : center w (ZerothCondition S θ₁) ≤ center w (ZerothCondition S θ₁) ⊔ D := le_sup_left
  have hDs : D ≤ center w (ZerothCondition S θ₁) ⊔ D := le_sup_right
  induction N with
  | zero =>
    intro f hf
    exact ⟨0, zero_mem _, 0, zero_mem _, f, hR1 hf, by simp⟩
  | succ N ih =>
    intro f hf
    obtain ⟨f₀, hf₀, a, ha, e⟩ := expand_one hB hSR hk hf
    choose b hb P hP s hs es using fun i => ih (a i) (ha i)
    refine ⟨f₀, hf₀, ∑ i, z i * (b i + μ * P i),
      sum_mem fun i _ => mul_mem (hDs (hz i)) (add_mem (hS0 (hb i)) (mul_mem (hDs hμ) (hP i))),
      ∑ i, z i * s i, sum_mem fun i _ => mul_mem (hDp (hz i)) (hs i), ?_⟩
    have e' : f = f₀ + ∑ i, a i * coordinates S i := by rw [← e]; ring
    rw [e', add_assoc, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxz i, es i]
    ring

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.HenselExpansion

namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion.HenselExpansion

theorem expansion_semistableReduction {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (_hw : ValuedFieldExtensions.trivialValuation k Ω w) (hH : ValuedFieldExtensions.HenselLemma k Ω w) : Expansion k Ω w := by
  intro l S θ G hS Gt _hmon hGt
  obtain ⟨θ₁, h0, h1, h2⟩ := exists_root_approx hH hS hGt
  refine ⟨θ₁, h0, h1, h2, fun ϖ D _ hx0 hxz => ?_⟩
  have hSR := radius_le (θ₁ := θ₁) hS
  have hk := valuation_expansion_bound hS hGt h0 h1 h2
  have hB := unitBound_le_one hS h1
  have hR1 : center w (FirstCondition S θ θ₁) ≤ center w (D ⊔ FirstCondition S θ θ₁) := center_mono le_sup_right
  by_cases hϖ : w (algebraMap k Ω ϖ) ≤ 1
  · have hμ : algebraMap k Ω ϖ ∈ D := D.algebraMap_mem (⟨ϖ, hϖ⟩ : valuationRing k w)
    obtain ⟨z0, hz0, hx0⟩ := hx0
    choose zx hzx hxz using hxz
    have hz : ∀ o, (fun o : Option (Fin S.r) => o.elim z0 zx) o ∈ D := by
      rintro (_ | i)
      · exact hz0
      · exact hzx i
    have hxz' : ∀ o, coordinates S o = algebraMap k Ω ϖ * (fun o : Option (Fin S.r) => o.elim z0 zx) o := by
      rintro (_ | i)
      · exact hx0
      · exact hxz i
    refine ⟨?_, fun f hf N => expand_nat hB hSR hk hμ hz hxz' N f (hSR hf)⟩
    obtain ⟨a, ha, e⟩ := hk
    refine ⟨∑ i, a i * (fun o : Option (Fin S.r) => o.elim z0 zx) i,
      sum_mem fun i _ => mul_mem (center_mono le_sup_right (ha i)) (le_sup_left.trans (le_center _) (hz i)), ?_⟩
    rw [e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxz' i]; ring
  · have hϖ0 : ϖ ≠ 0 := by rintro rfl; simp at hϖ
    have hinv : w (algebraMap k Ω ϖ⁻¹) ≤ 1 := by
      rw [map_inv₀, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hϖ))
    have hc : ∀ A : Subalgebra (valuationRing k w) Ω, algebraMap k Ω ϖ⁻¹ ∈ A := fun A =>
      A.algebraMap_mem (⟨ϖ⁻¹, hinv⟩ : valuationRing k w)
    have hone : algebraMap k Ω ϖ * algebraMap k Ω ϖ⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hϖ0, map_one]
    have hθB : θ - θ₁ ∈ center w (D ⊔ FirstCondition S θ θ₁) :=
      hR1 (le_center _ (sub_mem (Algebra.subset_adjoin (Or.inl rfl)) (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))))
    refine ⟨⟨algebraMap k Ω ϖ⁻¹ * (θ - θ₁), mul_mem (hc _) hθB, ?_⟩, fun f hf N => ?_⟩
    · rw [← mul_assoc, hone, one_mul]
    · refine ⟨0, zero_mem _, 0, zero_mem _, algebraMap k Ω ϖ⁻¹ ^ N * f,
        mul_mem (pow_mem (hc _) N) (hR1 (hSR hf)), ?_⟩
      rw [← mul_assoc, ← mul_pow, hone, one_pow]
      ring

end Desingularization.SemistableReduction.RegularModels.ChartExpansion
