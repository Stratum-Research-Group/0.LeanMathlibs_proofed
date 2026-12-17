import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RegularLocalCharts
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.ValuationCharts.MinpolyDescent
open scoped NNReal IntermediateField

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (S : Subring Ω) (hw : ∀ x : S, w (x : Ω) ≤ 1)

include hw in
theorem pow_mem_adicCompletion {u : Ω} (hu : u ∈ adicCompletion w S) (m : ℕ) : u ^ m ∈ adicCompletion w S :=
  pow_mem (show u ∈ completionSubring w S hw from hu) m

include hw in
theorem zpow_mem_adicCompletion_of_inv_mem {u : Ω} (hu : u ∈ adicCompletion w S) (hui : u⁻¹ ∈ adicCompletion w S) (n : ℤ) : u ^ n ∈ adicCompletion w S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact pow_mem_adicCompletion w S hw hu m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem_adicCompletion w S hw hui m

include hw in
theorem prod_mem_adicCompletion {r : ℕ} (f : Fin r → Ω) (hf : ∀ i, f i ∈ adicCompletion w S) : (∏ i, f i) ∈ adicCompletion w S :=
  prod_mem (S := completionSubring w S hw) fun i _ => (show f i ∈ completionSubring w S hw from hf i)

include hw in
theorem isUnitTimesMonomial_of_isMonomialInCompletion {κ : Subfield Ω} {K : IntermediateField κ Ω} (N : Subalgebra κ K) {r : ℕ}
    (x'' : Fin r → Ω) (x0 : Fin r → N) (u : Fin r → Ω)
    (hu : ∀ i, u i ∈ adicCompletion w S) (hu0 : ∀ i, u i ≠ 0) (hui : ∀ i, (u i)⁻¹ ∈ adicCompletion w S)
    (hx : ∀ i, (((x0 i : N) : K) : Ω) = x'' i * u i) (hx0 : ∀ i, x'' i ≠ 0)
    (hN : ∀ f : K, (f : Ω) ∈ adicCompletion w S → f ∈ N) (ψ : K) (hψ : IsMonomialInCompletion w S x'' (ψ : Ω)) :
    Desingularization.IsUnitTimesMonomial N x0 ψ := by
  obtain ⟨e, he, he0, hei, a, hψe⟩ := hψ
  set P : K := ∏ i, ((x0 i : N) : K) ^ a i with hP
  have hPΩ : (P : Ω) = (∏ i, x'' i ^ a i) * ∏ i, u i ^ a i := by
    rw [hP, IntermediateField.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show ((((x0 i : N) : K) ^ a i : K) : Ω) = (((x0 i : N) : K) : Ω) ^ a i from
      map_zpow₀ K.val _ _, hx, mul_zpow]
  have hX0 : (∏ i, x'' i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hx0 i)
  have hU0 : (∏ i, u i ^ a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hu0 i)
  have hP0 : P ≠ 0 := by
    intro h; apply mul_ne_zero hX0 hU0; rw [← hPΩ, h]; rfl
  have hUhat : (∏ i, u i ^ a i) ∈ adicCompletion w S :=
    prod_mem_adicCompletion w S hw _ fun i => zpow_mem_adicCompletion_of_inv_mem w S hw (hu i) (hui i) (a i)
  have hUihat : (∏ i, u i ^ a i)⁻¹ ∈ adicCompletion w S := by
    rw [← Finset.prod_inv_distrib]
    exact prod_mem_adicCompletion w S hw _ fun i => by
      rw [← inv_zpow]; exact zpow_mem_adicCompletion_of_inv_mem w S hw (hui i) (by rw [inv_inv]; exact hu i) (a i)
  set E : K := ψ / P with hE
  have hEΩ : (E : Ω) = e * (∏ i, u i ^ a i)⁻¹ := by
    rw [hE, IntermediateField.coe_div, hψe, hPΩ]
    field_simp
  have hE0 : E ≠ 0 := by
    intro h; apply mul_ne_zero he0 (inv_ne_zero hU0); rw [← hEΩ, h]; rfl
  have hEi : ((E⁻¹ : K) : Ω) = e⁻¹ * ∏ i, u i ^ a i := by
    rw [IntermediateField.coe_inv, hEΩ, mul_inv, inv_inv]
  have hEN : E ∈ N := hN E (by rw [hEΩ]; exact mul_mem_adicCompletion w S hw he hUihat)
  have hEiN : E⁻¹ ∈ N := hN _ (by rw [hEi]; exact mul_mem_adicCompletion w S hw hei hUhat)
  refine ⟨⟨⟨E, hEN⟩, ⟨E⁻¹, hEiN⟩, Subtype.ext (mul_inv_cancel₀ hE0), Subtype.ext (inv_mul_cancel₀ hE0)⟩, a, ?_⟩
  show ψ = E * P
  rw [hE, div_mul_cancel₀ ψ hP0]

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ExistsChartContainingIntersectCompletion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∃ (R : Subalgebra κ K) (x : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → R) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        Desingularization.IsValuationChart (Desingularization.restrict w K) R x ∧ A₀ ≤ R ∧ Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ R x ∧
        (∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring → f ∈ R) ∧
        ∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (((x i : R) : K) : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i

variable {p Ω w}

theorem isMonomialInCompletion_finCast (S : Subring Ω) {r m : ℕ} (h : r = m) (x : Fin r → Ω) {f : Ω}
    (hf : IsMonomialInCompletion w S x f) : IsMonomialInCompletion w S (fun i : Fin m => x (Fin.cast h.symm i)) f := by
  obtain ⟨e, he, he0, hei, a, rfl⟩ := hf
  refine ⟨e, he, he0, hei, fun i => a (Fin.cast h.symm i), ?_⟩
  congr 1
  exact (Fintype.prod_equiv (finCongr h) _ _ fun i => rfl)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (S : Subring Ω) (hw : ∀ x : S, w (x : Ω) ≤ 1)

include hw in
theorem exists_div_eq_mul_unit_of_mem_monomialFractionClosure (hunit : ∀ y : S, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ S) (A : Set Ω) {r : ℕ} (x : Fin r → Ω)
    (hxS : ∀ k, x k ∈ S) (hx0 : ∀ k, x k ≠ 0) (i : Fin r) (hxi : w (x i) < 1) (hD : x i ∈ monomialFractionClosure w A S x) :
    ∃ a ∈ A, ∃ m ∈ A, IsMonomialInCompletion w S x m ∧ ∃ u : Ω, u ∈ adicCompletion w S ∧ u ≠ 0 ∧ u⁻¹ ∈ adicCompletion w S ∧ a / m = x i * u := by
  obtain ⟨_, hj⟩ := hD
  obtain ⟨a, ha, m, hm, hmono, _, hh⟩ := hj 2
  set h := (x i - a / m) / (∏ k, x k) ^ 2 with hhdef
  set ρ := ∏ k ∈ Finset.univ.erase i, x k with hρ
  have hμ : (∏ k, x k) = x i * ρ := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have hρS : ρ ∈ S := prod_mem fun k _ => hxS k
  have hμS : (∏ k, x k) ∈ S := prod_mem fun k _ => hxS k
  have hμ0 : (∏ k, x k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hx0 k
  have hμw : w (∏ k, x k) < 1 := by
    rw [hμ, map_mul]
    calc w (x i) * w ρ ≤ w (x i) * 1 := by gcongr; exact hw ⟨ρ, hρS⟩
      _ < 1 := by rw [mul_one]; exact hxi
  set v : Ω := -(ρ * h) with hv
  have hvh : v ∈ adicCompletion w S := neg_mem_adicCompletion w S (mul_mem_adicCompletion w S hw (mem_adicCompletion_of_mem w S hρS) hh)
  obtain ⟨hinv, hne⟩ := inv_one_add_mul_mem_adicCompletion w S hw hunit hvh ⟨_, hμS⟩ hμw
  refine ⟨a, ha, m, hm, hmono, 1 + (∏ k, x k) * v,
    add_mem_adicCompletion w S (mem_adicCompletion_of_mem w S S.one_mem) (mul_mem_adicCompletion w S hw (mem_adicCompletion_of_mem w S hμS) hvh), hne, hinv, ?_⟩
  have e1 : a / m = x i - (∏ k, x k) ^ 2 * h := by
    rw [hhdef, mul_div_cancel₀ _ (pow_ne_zero 2 hμ0)]; ring
  rw [e1, hv]
  have : (∏ k, x k) ^ 2 = (∏ k, x k) * (x i * ρ) := by rw [sq, ← hμ]
  rw [this]; ring

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem isUnitTimesMonomial_pow {κ : Subfield Ω} {K : IntermediateField κ Ω} {R : Subalgebra κ K} {r : ℕ} {x : Fin r → R}
    {b : K} (hb : Desingularization.IsUnitTimesMonomial R x b) (n : ℕ) : Desingularization.IsUnitTimesMonomial R x (b ^ n) := by
  obtain ⟨e, a, rfl⟩ := hb
  refine ⟨e ^ n, fun i => (n : ℤ) * a i, ?_⟩
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm (a i)]

theorem isLocalizationOfMonomialQuotientAlgebra_of_localization {κ : Subfield Ω} {K : IntermediateField κ Ω} (A₀ A' R : Subalgebra κ K) {r : ℕ} (x : Fin r → R)
    (b : K) (hb : b ∈ A₀) (hb0 : b ≠ 0) (hbm : Desingularization.IsUnitTimesMonomial R x b) (hfg : A'.FG) (hA0 : A₀ ≤ A')
    (hden : ∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n) (hle : ∀ f ∈ A', Desingularization.restrict w K f ≤ 1)
    (hR : ∀ f : K, f ∈ R ↔ ∃ g ∈ A', ∃ h ∈ A', Desingularization.restrict w K h = 1 ∧ f = g / h) :
    Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ R x := by
  classical
  obtain ⟨G, hG⟩ := hfg
  have hGA : ∀ g ∈ G, g ∈ A' := fun g hg => hG ▸ Algebra.subset_adjoin hg
  choose! nf af haf hfa using fun g (hg : g ∈ G) => hden g (hGA g hg)
  set n := G.sup nf with hn
  set s : Finset K := G.image (fun g => g * b ^ n) with hs
  have hsA : ∀ a ∈ s, a ∈ A₀ := by
    intro a ha
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp ha
    have hle' : nf g ≤ n := Finset.le_sup hg
    have : g * b ^ n = af g * b ^ (n - nf g) := by
      have hpow : b ^ n = b ^ (n - nf g) * b ^ nf g := by rw [← pow_add, Nat.sub_add_cancel hle']
      conv_lhs => rw [hfa g hg, hpow]
      field_simp
    rw [this]; exact A₀.mul_mem (haf g hg) (A₀.pow_mem hb _)
  have himg : ((fun a => a / b ^ n) '' (s : Set K)) = (G : Set K) := by
    rw [hs, Finset.coe_image, Set.image_image]
    conv_rhs => rw [← Set.image_id (G : Set K)]
    refine Set.image_congr fun g _ => ?_
    simp [mul_div_cancel_right₀ _ (pow_ne_zero n hb0)]
  have hB : A₀ ⊔ Algebra.adjoin κ ((fun a => a / b ^ n) '' (s : Set K)) = A' := by
    rw [himg, hG]; exact sup_eq_right.mpr hA0
  refine ⟨s, b ^ n, hsA, A₀.pow_mem hb n, isUnitTimesMonomial_pow hbm n, ?_⟩
  dsimp only
  rw [hB]
  exact ⟨hle, hR⟩

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem valuation_aeval_eq_one_of_subfield_residues_approx (κ κ'' : Subfield Ω) (hres : ∀ a : κ, ∃ b : κ'', w ((a : Ω) - b) < 1)
    (hκ : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1) {m : ℕ} (W : Fin m → Ω) (hW : ∀ i, w (W i) ≤ 1)
    (h : ∀ P : MvPolynomial (Fin m) κ'', P ≠ 0 → w (MvPolynomial.aeval W P) = 1) :
    ∀ P : MvPolynomial (Fin m) κ, P ≠ 0 → w (MvPolynomial.aeval W P) = 1 := by
  classical
  intro P hP
  choose g hg using hres
  let g' : κ → κ'' := fun a => if a = 0 then 0 else g a
  have g'0 : g' 0 = 0 := by simp [g']
  have hg' : ∀ a : κ, a ≠ 0 → w ((a : Ω) - g' a) < 1 := fun a ha => by simp only [g', if_neg ha]; exact hg a
  have hg'1 : ∀ a : κ, a ≠ 0 → w ((g' a : κ'') : Ω) = 1 := by
    intro a ha
    have ha1 : w (a : Ω) = 1 := hκ a (by exact_mod_cast ha)
    have e : ((g' a : κ'') : Ω) = (a : Ω) - ((a : Ω) - g' a) := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [ha1]; exact hg' a ha), ha1]
  let P'' : MvPolynomial (Fin m) κ'' := ∑ s ∈ P.support, MvPolynomial.monomial s (g' (MvPolynomial.coeff s P))
  have hM : ∀ s : Fin m →₀ ℕ, w (s.prod fun n e => W n ^ e) ≤ 1 := by
    intro s
    rw [Finsupp.prod, map_prod]
    exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hW i) _
  have hcoef : ∀ s ∈ P.support, MvPolynomial.coeff s P'' = g' (MvPolynomial.coeff s P) := by
    intro s hs
    simp only [P'', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq' P.support s, if_pos hs]
  have hP'' : P'' ≠ 0 := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hP
    intro h0
    have hs' : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hs
    have h1 := hg'1 _ hs
    rw [← hcoef s hs', h0, MvPolynomial.coeff_zero_apply] at h1
    simp at h1
  have eP : MvPolynomial.aeval W P =
      ∑ s ∈ P.support, ((MvPolynomial.coeff s P : κ) : Ω) * s.prod fun n e => W n ^ e := by
    conv_lhs => rw [MvPolynomial.as_sum P]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial]; rfl
  have eP'' : MvPolynomial.aeval W P'' =
      ∑ s ∈ P.support, ((g' (MvPolynomial.coeff s P) : κ'') : Ω) * s.prod fun n e => W n ^ e := by
    simp only [P'', map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.aeval_monomial]; rfl
  have hdiff : w (MvPolynomial.aeval W P - MvPolynomial.aeval W P'') < 1 := by
    rw [eP, eP'', ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun s hs => ?_
    rw [← sub_mul, map_mul]
    calc w (((MvPolynomial.coeff s P : κ) : Ω) - g' (MvPolynomial.coeff s P)) * w (s.prod fun n e => W n ^ e) ≤
        w (((MvPolynomial.coeff s P : κ) : Ω) - g' (MvPolynomial.coeff s P)) * 1 := by
          gcongr; exact hM s
      _ < 1 := by rw [mul_one]; exact hg' _ (MvPolynomial.mem_support_iff.mp hs)
  have e2 : MvPolynomial.aeval W P =
      MvPolynomial.aeval W P'' + (MvPolynomial.aeval W P - MvPolynomial.aeval W P'') := by ring
  rw [e2, Valuation.map_add_eq_of_lt_left _ (by rw [h P'' hP'']; exact hdiff), h P'' hP'']

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem algebraicIndependentResidues_of_close {κ κ'' : Subfield Ω} {K : IntermediateField κ Ω}
    (hres : ∀ a : κ, ∃ b : κ'', w ((a : Ω) - b) < 1) (hκ : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1) (h'' : IsTriviallyValued w κ'')
    {t : ℕ} (W' : Fin t → Ω) (hW' : ∀ l, w (W' l) ≤ 1)
    (hind : ∀ P : MvPolynomial (Fin t) κ'', P ≠ 0 → w (MvPolynomial.aeval W' P) = 1)
    (W0 : Fin t → K) (hc : ∀ l, w ((W0 l : Ω) - W' l) < 1) : Desingularization.AlgebraicIndependentResidues κ (Desingularization.restrict w K) W0 := by
  have h1 : Desingularization.AlgebraicIndependentResidues κ'' w (fun l => (W0 l : Ω)) :=
    Desingularization.LogResolution.LocalUniformizationCharts.MinimalPolynomialDescent.algebraicIndependentResidues_of_sub_lt_one (k := κ'') (fun c hc0 => h'' c (by exact_mod_cast hc0)) hW' hc hind
  have hW0 : ∀ l, w (W0 l : Ω) ≤ 1 := by
    intro l
    have e : (W0 l : Ω) = ((W0 l : Ω) - W' l) + W' l := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (hc l).le (hW' l))
  exact (Desingularization.LogResolution.LocalMonomialization.algebraicIndependentResidues_restrict_iff W0).2 (valuation_aeval_eq_one_of_subfield_residues_approx w κ κ'' hres hκ _ hW0 h1)

theorem exists_div_approx_of_mem_monomialFractionClosure (S : Subring Ω) (hw : ∀ y : S, w (y : Ω) ≤ 1) (A : Set Ω) {r : ℕ} (x : Fin r → Ω)
    (hμ : w (∏ i, x i) < 1) (h0 : (∏ i, x i) ≠ 0)
    {f : Ω} (hf : f ∈ monomialFractionClosure w A S x) :
    ∃ a ∈ A, ∃ m ∈ A, IsMonomialInCompletion w S x m ∧ a / m ∈ adicCompletion w S ∧ w (f - a / m) < 1 := by
  obtain ⟨_, hj⟩ := hf
  obtain ⟨a, ha, m, hm, hmono, ham, hh⟩ := hj 1
  refine ⟨a, ha, m, hm, hmono, ham, ?_⟩
  have hle := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S hw hh
  have e : f - a / m = ((f - a / m) / (∏ i, x i) ^ 1) * (∏ i, x i) := by
    rw [pow_one, div_mul_cancel₀ _ h0]
  rw [e, map_mul]
  calc w ((f - a / m) / (∏ i, x i) ^ 1) * w (∏ i, x i) ≤ 1 * w (∏ i, x i) := by gcongr
    _ < 1 := by rw [one_mul]; exact hμ

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure
open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

def intersectCompletion {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (K : IntermediateField κ Ω) (S : Subring Ω)
    (hw : ∀ y : S, w (y : Ω) ≤ 1) (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w S) : Subalgebra κ K where
  carrier := {f | (f : Ω) ∈ adicCompletion w S}
  mul_mem' := fun ha hb => mul_mem_adicCompletion w S hw ha hb
  one_mem' := mem_adicCompletion_of_mem w S S.one_mem
  add_mem' := fun ha hb => add_mem_adicCompletion w S ha hb
  zero_mem' := mem_adicCompletion_of_mem w S S.zero_mem
  algebraMap_mem' := fun c => hκ c

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialFractionClosure

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def ChartOfIntersectCompletion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K) (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        (∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (x0 i : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i) →
        ∀ hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ,
          Desingularization.IsValuationChart (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (fun i => ⟨x0 i, hx i⟩) ∧
            Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (fun i => ⟨x0 i, hx i⟩)

variable {p Ω w}

theorem existsChartDenMonomialOfMultiplier_of_chartOfIntersect (hC : ChartOfIntersectCompletion p Ω w) : ExistsChartDenMonomialOfMultiplier p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb ψ hψ hψm
  have := d.reg
  set S := d.R.toSubring with hS
  have hw : ∀ y : S, w (y : Ω) ≤ 1 := fun y => (d.dom ⟨y, y.2⟩).1
  have hunit : ∀ y : S, w (y : Ω) = 1 → (y : Ω)⁻¹ ∈ S := by
    intro y h1
    let yR : d.R := ⟨y, y.2⟩
    have hu : IsUnit yR := by
      by_contra hc
      exact (ne_of_lt ((d.dom yR).2.mp ((IsLocalRing.mem_maximalIdeal yR).mpr hc))) h1
    obtain ⟨v, hv⟩ := hu
    have e : ((v : d.R) : Ω) * ((v⁻¹ : d.Rˣ) : d.R) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv]; rfl
    rw [show (y : Ω) = ((v : d.R) : Ω) from by rw [hv], inv_eq_of_mul_eq_one_right e]
    exact ((v⁻¹ : d.Rˣ) : d.R).2
  have hκ' : ∀ c : κ, (c : Ω) ∈ adicCompletion w S := fun c => hA _ (A₀.algebraMap_mem c)
  have hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K) := hrk.1
  have hx0 : ∀ k, ((d.x k : d.R) : Ω) ≠ 0 := fun k => d.val.1 k
  have hxS : ∀ k, ((d.x k : d.R) : Ω) ∈ S := fun k => (d.x k).2
  have hxw : ∀ k, w ((d.x k : d.R) : Ω) < 1 := by
    intro k
    refine (d.dom (d.x k)).2.mp ?_
    rw [← d.rsp.1]
    exact Ideal.subset_span ⟨Fin.castAdd d.c k, by simp⟩
  have happ : ∀ i : Fin (Desingularization.rationalRank (Desingularization.restrict w K)), ∃ x0 : K, ∃ u : Ω, u ∈ adicCompletion w S ∧ u ≠ 0 ∧ u⁻¹ ∈ adicCompletion w S ∧
      (x0 : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u := by
    intro i
    obtain ⟨a, ha, m, hm, hmono, u, hu, hu0, hui, hau⟩ := MonomialFractionClosure.exists_div_eq_mul_unit_of_mem_monomialFractionClosure w S hw hunit _ _ hxS hx0
      (Fin.cast hr.symm i) (hxw _) (hD _ (d.x _).2)
    obtain ⟨a', -, rfl⟩ := Subalgebra.mem_map.mp ha
    obtain ⟨m', -, rfl⟩ := Subalgebra.mem_map.mp hm
    exact ⟨a' / m', u, hu, hu0, hui, by rw [← hau]; simp⟩
  choose x0 u hu using happ
  have hxN : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K S hw hκ' := by
    intro i
    show ((x0 i : K) : Ω) ∈ adicCompletion w S
    rw [(hu i).2.2.2]
    exact AdicCompletionMembership.mul_mem_adicCompletion w S hw (AdicCompletionMembership.mem_adicCompletion_of_mem w S (hxS _)) (hu i).1
  obtain ⟨hch, hden⟩ := hC κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hxN
  refine ⟨MonomialFractionClosure.intersectCompletion w K S hw hκ', fun i => ⟨x0 i, hxN i⟩, hch, fun g hg => hA g hg, hden, ?_⟩
  exact MonomialFractionClosure.isUnitTimesMonomial_of_isMonomialInCompletion w S hw _ _ _ u (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2.1)
    (fun i => (hu i).2.2.2) (fun i => hx0 _) (fun f hf => hf) ψ (isMonomialInCompletion_finCast S hr _ hψm)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def RegularModelOfIntersectCompletion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K) (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        (∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (x0 i : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i) →
        ∀ hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ,
          (∃ (c : ℕ) (y : Fin c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i => ⟨x0 i, hx i⟩) y)) ∧
            Desingularization.IsLocalizationOfMonomialQuotientAlgebra (Desingularization.restrict w K) A₀ (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (fun i => ⟨x0 i, hx i⟩)

variable {p Ω w}

theorem chartOfIntersectCompletion_of_regularModel (hC : RegularModelOfIntersectCompletion p Ω w) : ChartOfIntersectCompletion p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  obtain ⟨hreg, hden⟩ := hC κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  set S := d.R.toSubring with hS
  have hw : ∀ y : S, w (y : Ω) ≤ 1 := fun y => (d.dom ⟨y, y.2⟩).1
  refine ⟨⟨hreg, ⟨fun i => ?_, ?_⟩, ?_⟩, hden⟩
  · intro h0
    have : (x0 i : Ω) = 0 := by
      have h0' : x0 i = 0 := h0
      rw [h0']; rfl
    rw [(hu i).2.2.2] at this
    exact mul_ne_zero (d.val.1 _) (hu i).2.1 this
  · have hu1 : ∀ i, w (u i) = 1 := by
      intro i
      have h1 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S hw (hu i).1
      have h2 := AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S hw (hu i).2.2.1
      have hpos : 0 < w (u i) := pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (hu i).2.1)
      rw [map_inv₀] at h2
      exact le_antisymm h1 ((inv_le_one₀ hpos).mp h2)
    intro a ha
    have hv : ∀ i, Desingularization.restrict w K (((⟨x0 i, hx i⟩ : MonomialFractionClosure.intersectCompletion w K S hw hκ') : K)) =
        w ((d.x (Fin.cast hr.symm i) : d.R) : Ω) := by
      intro i
      show w (x0 i : Ω) = _
      rw [(hu i).2.2.2, map_mul, hu1 i, mul_one]
    simp only [hv] at ha
    have ha' : ∏ j, w ((d.x j : d.R) : Ω) ^ (a (Fin.cast hr j)) = 1 := by
      rw [← ha]
      exact (Fintype.prod_equiv (finCongr hr) _ _ fun j => by simp)
    have := d.val.2 _ ha'
    funext i
    have := congrFun this (Fin.cast hr.symm i)
    simpa using this
  · obtain ⟨W', hW'⟩ := hrk.2
    have hxw : ∀ k, w ((d.x k : d.R) : Ω) < 1 := by
      intro k
      refine (d.dom (d.x k)).2.mp ?_
      have := d.reg
      rw [← d.rsp.1]
      exact Ideal.subset_span ⟨Fin.castAdd d.c k, by simp⟩
    have hμ0 : (∏ k, ((d.x k : d.R) : Ω)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => d.val.1 k
    have hμ : w (∏ k, ((d.x k : d.R) : Ω)) < 1 := by
      have i0 : Fin d.r := ⟨0, d.rpos⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0), map_mul]
      calc w ((d.x i0 : d.R) : Ω) * w (∏ k ∈ Finset.univ.erase i0, ((d.x k : d.R) : Ω))
          ≤ w ((d.x i0 : d.R) : Ω) * 1 := by
            gcongr
            exact hw ⟨∏ k ∈ Finset.univ.erase i0, ((d.x k : d.R) : Ω), prod_mem fun k _ => (d.x k).2⟩
        _ < 1 := by rw [mul_one]; exact hxw i0
    have happ : ∀ l, ∃ W0 : K, (W0 : Ω) ∈ adicCompletion w S ∧ w ((W0 : Ω) - ((W' l : d.R) : Ω)) < 1 := by
      intro l
      obtain ⟨a, ha, m, hm, -, ham, hc⟩ := MonomialFractionClosure.exists_div_approx_of_mem_monomialFractionClosure w S hw _ _ hμ hμ0 (hD _ (W' l).2)
      obtain ⟨a', -, rfl⟩ := Subalgebra.mem_map.mp ha
      obtain ⟨m', -, rfl⟩ := Subalgebra.mem_map.mp hm
      refine ⟨a' / m', by simpa using ham, ?_⟩
      rw [Valuation.map_sub_swap]; simpa using hc
    choose W0 hW0 hc using happ
    refine ⟨fun l => ⟨W0 l, hW0 l⟩, ?_⟩
    have hκ1 : ∀ a : κ, (a : Ω) ≠ 0 → w a = 1 := by
      intro a ha
      have h := hK.2.1 a (by rintro rfl; exact ha (by simp))
      simp [Desingularization.restrict] at h
      exact h
    exact MonomialFractionClosure.algebraicIndependentResidues_of_close w d.res.1 hκ1 d.triv _ (fun l => hw ⟨_, (W' l).2⟩) hW' W0 hc

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def RegularModelLocalizationOfIntersectCompletion : Prop :=
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      (∃ b₀ : K, IsPSpanningMultiplier p A₀ τ b₀ ∧ IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b₀ : Ω)) →
      ∀ (hκ : ∀ c : κ, (c : Ω) ∈ adicCompletion w d.R.toSubring) (hr : d.r = Desingularization.rationalRank (Desingularization.restrict w K))
        (x0 : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → K) (u : Fin (Desingularization.rationalRank (Desingularization.restrict w K)) → Ω),
        (∀ i, u i ∈ adicCompletion w d.R.toSubring ∧ u i ≠ 0 ∧ (u i)⁻¹ ∈ adicCompletion w d.R.toSubring ∧
          (x0 i : Ω) = ((d.x (Fin.cast hr.symm i) : d.R) : Ω) * u i) →
        ∀ hx : ∀ i, x0 i ∈ MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ,
          (∃ (c : ℕ) (y : Fin c → MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ),
            Desingularization.IsRegularLocalModel (Desingularization.restrict w K) (MonomialFractionClosure.intersectCompletion w K d.R.toSubring (fun y => (d.dom ⟨y, y.2⟩).1) hκ)
              (Fin.append (fun i => ⟨x0 i, hx i⟩) y)) ∧
          ∃ (A' : Subalgebra κ K) (b : K), A'.FG ∧ A₀ ≤ A' ∧ b ∈ A₀ ∧ b ≠ 0 ∧
            IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (b : Ω) ∧
            (∀ f ∈ A', ∃ n : ℕ, ∃ a ∈ A₀, f = a / b ^ n) ∧
            ∀ f : K, (f : Ω) ∈ adicCompletion w d.R.toSubring ↔ ∃ g ∈ A', ∃ h ∈ A', w (h : Ω) = 1 ∧ f = g / h

variable {p Ω w}

theorem regularModelOfIntersectCompletion_of_localization (hC : RegularModelLocalizationOfIntersectCompletion p Ω w) : RegularModelOfIntersectCompletion p Ω w := by
  intro κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  obtain ⟨hreg, A', b, hA'fg, hA0, hbA, hb0, hbm, hden, hloc⟩ :=
    hC κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD hb hκ' hr x0 u hu hx
  refine ⟨hreg, ?_⟩
  set S := d.R.toSubring with hS
  have hw : ∀ y : S, w (y : Ω) ≤ 1 := fun y => (d.dom ⟨y, y.2⟩).1
  have hbN : Desingularization.IsUnitTimesMonomial (MonomialFractionClosure.intersectCompletion w K S hw hκ') (fun i => ⟨x0 i, hx i⟩) b :=
    MonomialFractionClosure.isUnitTimesMonomial_of_isMonomialInCompletion w S hw _ _ _ u (fun i => (hu i).1) (fun i => (hu i).2.1) (fun i => (hu i).2.2.1)
      (fun i => (hu i).2.2.2) (fun i => d.val.1 _) (fun f hf => hf) b (isMonomialInCompletion_finCast S hr _ hbm)
  refine MonomialFractionClosure.isLocalizationOfMonomialQuotientAlgebra_of_localization w A₀ A' _ _ b hbA hb0 hbN hA'fg hA0 hden ?_ ?_
  · intro f hf
    have : (f : Ω) ∈ adicCompletion w S := (hloc f).2 ⟨f, hf, 1, A'.one_mem, by simp, by simp⟩
    exact AdicCompletionMembership.valuation_le_one_of_mem_adicCompletion w S hw this
  · intro f
    exact hloc f

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem existsChartDenMonomialOfMultiplier_of_regularModelLocalization (hC : RegularModelLocalizationOfIntersectCompletion p Ω w) : ExistsChartDenMonomialOfMultiplier p Ω w :=
  existsChartDenMonomialOfMultiplier_of_chartOfIntersect (chartOfIntersectCompletion_of_regularModel (regularModelOfIntersectCompletion_of_localization hC))

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
