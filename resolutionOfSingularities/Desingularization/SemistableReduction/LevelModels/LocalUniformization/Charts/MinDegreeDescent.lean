import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MinDegreeDescentValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.HenselizationDescentProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ValuationApproximation.MemIdealSpanOverBase
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ValuationApproximation.MonomialArithmetic
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MinimalDegreeDescent

theorem descentChartOfMinDegree_of_monomialProperties {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hM : MonomialProperties k Ω w) : DescentChartOfMinDegree k Ω w := by
  intro K K' A G θ₀ θ hKK' hAK _hEss hH hmin C' hDen hIF
  obtain ⟨hAR, hθR, ⟨ϖ, hϖ0, hϖ1, hδϖ⟩, hδ1⟩ := le_ring_and_mem_ring_of_isHenselRoot hH C' hDen hIF
  obtain ⟨B1, hfg, hB1K, hB1R, hH1, hRE, hDenB⟩ := exists_fg_ring_eq_centerSubalgebra_adjoin hM hAK hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  have hA1 : ∀ f ∈ A, w f ≤ 1 := fun f hf => hR1 f (hAR hf)
  have hB1one : ∀ f ∈ B1, w f ≤ 1 := fun f hf => hR1 f (hB1R hf)
  have hdesc : ∀ f ∈ K, f ∈ C'.R → f ∈ localizationAtCenterSubalgebra w B1 := fun f hf hfR =>
    hH1.mem_of_mem_adjoin hB1K hB1one hmin hf (hRE ▸ hfR)
  have hctrR : localizationAtCenterSubalgebra w B1 ≤ C'.R := by rw [hRE]; exact centerSubalgebra_mono le_sup_left
  have hctrK : ∀ f ∈ localizationAtCenterSubalgebra w B1, f ∈ K := fun f hf =>
    centerSubalgebra_le_restrictScalars (B := B1) (K := K) (fun x hx => hB1K x hx) hf
  have hsub : ∀ F : IntermediateField k Ω, (∀ f ∈ B1, f ∈ F) →
      K' ≤ F ⊔ IntermediateField.adjoin k {θ} := by
    intro F hF f hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C'.exists_eq_div hf
    have hle : ∀ x ∈ C'.R, x ∈ F ⊔ IntermediateField.adjoin k {θ} := by
      intro x hx
      rw [hRE] at hx
      refine centerSubalgebra_le_restrictScalars (K := F ⊔ IntermediateField.adjoin k {θ})
        (sup_le (fun x hx => (le_sup_left : F ≤ F ⊔ _) (hF x hx)) ?_) hx
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2
        ((le_sup_right : IntermediateField.adjoin k {θ} ≤ F ⊔ _)
          (IntermediateField.mem_adjoin_simple_self k θ)))
    exact div_mem (hle g hg) (hle h hh)
  have hθK' : θ ∈ K' := C'.mem_field_of_mem_ring hθR
  have hK'eq : K' = K ⊔ IntermediateField.adjoin k {θ} :=
    le_antisymm (hsub K hB1K) (sup_le hKK' (IntermediateField.adjoin_simple_le_iff.2 hθK'))
  have hKL : K ≤ IntermediateField.adjoin k (B1 : Set Ω) :=
    le_adjoin_of_natDegree_le_minpoly hB1K (hKK'.trans (hsub _ (fun x hx => IntermediateField.subset_adjoin k _ hx)))
      hH1.1 hH1.2.1 hH1.2.2.2.1 hmin
  have hAff : IsAffineModel w K B1 := ⟨hfg, hB1one, ValuationLeOneSubalgebra.forall_mem_iff_exists_div_iff_adjoin_eq.2 (le_antisymm
    (IntermediateField.adjoin_le_iff.2 fun x hx => hB1K x hx) hKL)⟩
  have hPm : C'.IsMonomial (∏ i, C'.x i) := ValuationChart.IsMonomial.prod (C := C') Finset.univ fun i _ => C'.isMonomial_boundaryCoord i
  obtain ⟨N, g0, hg0, hgN⟩ := (hM K' C').1 _ hPm ϖ hϖ0 hϖ1
  obtain ⟨e, hE⟩ : ∃ e, 2 ^ N = N + e := Nat.exists_eq_add_of_le (Nat.lt_two_pow_self).le
  have hθjB : newtonIterate G θ₀ N ∈ localizationAtCenterSubalgebra w B1 :=
    hdesc _ (hH.newtonIterate_mem_intermediateField hAK N) (hH.newtonIterate_mem hAR hR1 C'.centerSubalgebra_ring N)
  have ap := fun t (ht : t ∈ C'.R) => exists_mem_centerSubalgebra_sub_eq_pow_mul hH C' hAR hθR hB1R hRE N hθjB ht
  set D := θ₀ - θ with hD
  have hDR : D ∈ C'.R := sub_mem (hAR hH.2.2.1) hθR
  set ϖ' : Ω := algebraMap k Ω ϖ with hϖ'
  have hϖne : ϖ' ≠ 0 := by simpa [hϖ'] using hϖ0
  have hϖR : ϖ' ∈ C'.R := ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C'.R hϖ1.le
  set d := D / ϖ' with hd
  have hDd : D = ϖ' * d := by rw [hd, mul_comm, div_mul_cancel₀ D hϖne]
  obtain ⟨E1, hE1⟩ : ∃ E1, 2 ^ N = E1 + 1 := ⟨2 ^ N - 1, by have := Nat.one_le_two_pow (n := N); omega⟩
  have hDE : ∀ q, D ^ 2 ^ N * q = ϖ' * (ϖ' ^ E1 * d ^ 2 ^ N * q) := fun q => by
    rw [hDd, mul_pow, hE1]; ring
  have hsR : ∀ q ∈ C'.R, ϖ' ^ E1 * d ^ 2 ^ N * q ∈ C'.R := fun q hq =>
    mul_mem (mul_mem (pow_mem hϖR _) (pow_mem hδϖ _)) hq
  have hsmall : ∀ q ∈ C'.R, w (D ^ 2 ^ N * q) < 1 := fun q hq => by
    rw [hDE, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR1 _ (hsR q hq))) hϖ1
  choose x1 hx1B qx hqx hx1 using fun i => ap (C'.x i) (C'.x_mem i).1
  choose y1 hy1B qy hqy hy1 using fun j => ap (C'.y j) (C'.y_mem j).1
  choose W1 hW1B qW hqW hW1 using fun l => ap (C'.W l) (C'.W_mem l)
  have hx0 : ∀ i, C'.x i ≠ 0 := C'.boundaryCoord_ne_zero
  have hQ : ∀ i, ∏ l ∈ Finset.univ.erase i, C'.x l ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.2 fun l _ => hx0 l
  have hgi : ∀ i, ϖ' ^ N / (C'.x i * ∏ l ∈ Finset.univ.erase i, C'.x l) = ϖ' * g0 := fun i => by
    rw [Finset.mul_prod_erase Finset.univ C'.x (Finset.mem_univ i)]; exact hgN
  set c : Fin C'.r → Ω := fun i =>
    d ^ (N + e) * ϖ' ^ e * g0 * (∏ l ∈ Finset.univ.erase i, C'.x l) * qx i with hcdef
  have hcR : ∀ i, c i ∈ C'.R := fun i => mul_mem (mul_mem (mul_mem (mul_mem (pow_mem hδϖ _)
    (pow_mem hϖR _)) hg0) (prod_mem fun l _ => (C'.x_mem l).1)) (hqx i)
  have hxm : ∀ i, x1 i = C'.x i * (1 + ϖ' * c i) := by
    intro i
    have h1 := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.pow_add_div_eq_mul_of_pow_div_mul_eq_mul (D := D) (e := e) hϖne (hx0 i) (hQ i) (hgi i)
    rw [div_eq_iff (hx0 i)] at h1
    have h2 : D ^ 2 ^ N * qx i = C'.x i * (ϖ' * c i) := by
      rw [hE, h1]; simp only [hcdef, hd]; ring
    linear_combination hx1 i + h2
  have hm1 : ∀ i, w (ϖ' * c i) < 1 := fun i => by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' (hR1 _ (hcR i))) hϖ1
  have hu1 : ∀ i, w (1 + ϖ' * c i) = 1 := fun i =>
    eq_one_of_valuation_sub_lt_one (x := 1) (map_one w) (by rw [add_sub_cancel_left]; exact hm1 i)
  have huR : ∀ i, 1 + ϖ' * c i ∈ C'.R := fun i => add_mem (one_mem _) (mul_mem hϖR (hcR i))
  have hu0 : ∀ i, 1 + ϖ' * c i ≠ 0 := fun i h => by
    have := hu1 i; rw [h, map_zero] at this; exact zero_ne_one this
  set ex : Fin C'.r → Ω := fun i => (1 + ϖ' * c i)⁻¹ with hexdef
  have hexR : ∀ i, ex i ∈ C'.R := fun i => C'.inv_mem_of_valuation_eq_one (huR i) (hu1 i)
  have hex1 : ∀ i, w (ex i) = 1 := fun i => by simp only [hexdef, map_inv₀, hu1 i, inv_one]
  have hxe : ∀ i, C'.x i = ex i * x1 i := fun i => by
    show C'.x i = (1 + ϖ' * c i)⁻¹ * x1 i
    rw [hxm i, mul_comm (C'.x i), inv_mul_cancel_left₀ (hu0 i)]
  have hx10 : ∀ i, x1 i ≠ 0 := fun i => by rw [hxm i]; exact mul_ne_zero (hx0 i) (hu0 i)
  have hwx : ∀ i, w (x1 i) = w (C'.x i) := fun i => by rw [hxm i, map_mul, hu1 i, mul_one]
  have hx1lt : ∀ i, w (x1 i) < 1 := fun i => by rw [hwx i]; exact (C'.x_mem i).2
  have hx1K : ∀ i, x1 i ∈ K := fun i => hctrK _ (hx1B i)
  set x0n : Ω := algebraMap k Ω C'.π / ∏ i, x1 i with hx0ndef
  have hpe : (∏ i, ex i) ∈ C'.R ∧ w (∏ i, ex i) = 1 :=
    ⟨prod_mem fun i _ => hexR i, by rw [map_prod]; exact Finset.prod_eq_one fun i _ => hex1 i⟩
  have hpe0 : (∏ i, ex i) ≠ 0 := fun h => by
    have := hpe.2; rw [h, map_zero] at this; exact zero_ne_one this
  have hx0n : x0n = C'.x0 * ∏ i, ex i := by
    have := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.div_prod_mul_eq_mul_prod_inv_of_mul_prod_eq hu0 hx0 C'.prod_eq
    rw [hx0ndef, show (∏ i, x1 i) = ∏ i, (C'.x i * (1 + ϖ' * c i)) from
      Finset.prod_congr rfl fun i _ => hxm i, this]
  have hx0e : C'.x0 = (∏ i, ex i)⁻¹ * x0n := by
    rw [hx0n, mul_comm C'.x0, ← mul_assoc, inv_mul_cancel₀ hpe0, one_mul]
  have hx1p : (∏ i, x1 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx10 i
  have hx0nK : x0n ∈ K := div_mem (K.algebraMap_mem _) (prod_mem fun i _ => hx1K i)
  have hx0nR : x0n ∈ C'.R := by rw [hx0n]; exact mul_mem C'.x0_mem.1 hpe.1
  have hx0nB : x0n ∈ localizationAtCenterSubalgebra w B1 := hdesc _ hx0nK hx0nR
  have hx0nlt : w x0n < 1 := by rw [hx0n, map_mul, hpe.2, mul_one]; exact C'.x0_mem.2
  have hprodeq : x0n * ∏ i, x1 i = algebraMap k Ω C'.π := by rw [hx0ndef, div_mul_cancel₀ _ hx1p]
  have hy1lt : ∀ j, w (y1 j) < 1 := fun j => by
    have : y1 j = C'.y j + D ^ 2 ^ N * qy j := by linear_combination hy1 j
    rw [this]; exact Valuation.map_add_lt w (C'.y_mem j).2 (hsmall _ (hqy j))
  have hWc : ∀ l, w (W1 l - C'.W l) < 1 := fun l => by rw [hW1 l]; exact hsmall _ (hqW l)
  have hWle : ∀ l, w (C'.W l) ≤ 1 := fun l => hR1 _ (C'.W_mem l)
  have hgenIn : ∀ l, MemIdealSpanSupMaximalIdealOfBase C'.R (maxIdealGenerators x0n x1 y1) (C'.maxIdealGenerators l) := by
    rintro (_ | i | j)
    · show MemIdealSpanSupMaximalIdealOfBase C'.R (maxIdealGenerators x0n x1 y1) C'.x0
      rw [hx0e]
      exact Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.mul_left (C'.inv_mem_of_valuation_eq_one hpe.1 hpe.2) (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.generator (Sum.inl ()))
    · show MemIdealSpanSupMaximalIdealOfBase C'.R (maxIdealGenerators x0n x1 y1) (C'.x i)
      rw [hxe i]
      exact Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.mul_left (hexR i) (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.generator (Sum.inr (Sum.inl i)))
    · show MemIdealSpanSupMaximalIdealOfBase C'.R (maxIdealGenerators x0n x1 y1) (C'.y j)
      have : C'.y j = y1 j - ϖ' * (ϖ' ^ E1 * d ^ 2 ^ N * qy j) := by
        rw [← hDE]; linear_combination -(hy1 j)
      rw [this]
      exact Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.sub (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.generator (Sum.inr (Sum.inr j)))
        (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.algebraMap_mul_of_mem hϖ1 (hsR _ (hqy j)))
  have hmax : ∀ f ∈ localizationAtCenterSubalgebra w B1, w f < 1 → ∃ (ϖ₁ : k) (a₀ a' : Ω) (a : Fin C'.r → Ω) (b : Fin C'.c → Ω),
      w (algebraMap k Ω ϖ₁) < 1 ∧ a₀ ∈ localizationAtCenterSubalgebra w B1 ∧ a' ∈ localizationAtCenterSubalgebra w B1 ∧ (∀ i, a i ∈ localizationAtCenterSubalgebra w B1) ∧
      (∀ j, b j ∈ localizationAtCenterSubalgebra w B1) ∧
      f = algebraMap k Ω ϖ₁ * a₀ + a' * x0n + ∑ i, a i * x1 i + ∑ j, b j * y1 j := by
    intro f hf h1
    have h2 : MemIdealSpanSupMaximalIdealOfBase C'.R (maxIdealGenerators x0n x1 y1) f :=
      Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.MemIdealSpanSupMaximalIdealOfBase.trans hgenIn (C'.memIdealSpanSupMaximalIdealOfBase_maxIdealGenerators (hctrR hf) h1)
    obtain ⟨ϖ₂, hϖ₂, h3⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.memIdealSpanSupMaximalIdealOfBase_iff_exists_memIdealSpan.1 h2
    rw [hRE] at h3
    have h4 := hH1.memIdealSpan_of_memIdealSpan_adjoin hB1K hB1one hmin
      (z := Sum.elim (fun _ : Unit => algebraMap k Ω ϖ₂) (maxIdealGenerators x0n x1 y1))
      (fun l => by
        rcases l with _ | _ | i | j
        exacts [K.algebraMap_mem _, hx0nK, hx1K i, hctrK _ (hy1B j)]) (hctrK _ hf) h3
    obtain ⟨ϖ₃, a₀, a, hϖ₃, ha₀, ha, hfa⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation.memIdealSpanSupMaximalIdealOfBase_iff_exists_memIdealSpan.2 ⟨ϖ₂, hϖ₂, h4⟩
    refine ⟨ϖ₃, a₀, a (Sum.inl ()), fun i => a (Sum.inr (Sum.inl i)),
      fun j => a (Sum.inr (Sum.inr j)), hϖ₃, ha₀, ha _, fun i => ha _, fun j => ha _, ?_⟩
    rw [hfa]
    simp only [maxIdealGenerators, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, PUnit.default_eq_unit]
    ring
  have hvi : ValuesMulIndependent k w x1 :=
    ⟨hx10, fun a γ hγ ha => C'.valIndep.2 a γ hγ (by simpa only [hwx] using ha)⟩
  have hri : ResiduesAlgebraicIndependent k w W1 := residuesAlgebraicIndependent_of_valuation_sub_lt_one hWle hWc C'.resIndep
  have hrs : ResidueSeparableOver w (localizationAtCenterSubalgebra w B1) W1 := residueSeparableOver_of_valuation_sub_lt_one hWle hWc hctrR hR1 C'.res_sep
  have hRS : SameRationalRankResidueTrdeg w K (K ⊔ IntermediateField.adjoin k {θ}) :=
    IsImmediate.sameRationalRankResidueTrdeg le_sup_left (hH.isImmediate_sup_adjoin hA1 hAK)
  have hrK : C'.r = rationalRank k (restrictValuation w K) := C'.r_eq.trans (by rw [hK'eq]; exact hRS.1.symm)
  have hsK : C'.s = residueTrdeg k (restrictValuation w K) := C'.s_eq.trans (by rw [hK'eq]; exact hRS.2.symm)
  have hdim : ((C'.r + C'.c + C'.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K :=
    C'.dim_eq.trans (by rw [hK'eq]; exact (hH.trdeg_eq_trdeg_sup_adjoin hAK).symm)
  let C : ValuationChart w K :=
    { r := C'.r, c := C'.c, s := C'.s, π := C'.π, x0 := x0n, x := x1, y := y1, W := W1, R := localizationAtCenterSubalgebra w B1
      aff := ⟨B1, hAff, rfl⟩
      pi_ne := C'.pi_ne
      pi_lt := C'.pi_lt
      prod_eq := hprodeq
      x0_mem := ⟨hx0nB, hx0nlt⟩
      x_mem := fun i => ⟨hx1B i, hx1lt i⟩
      y_mem := fun j => ⟨hy1B j, hy1lt j⟩
      W_mem := hW1B
      max_eq := hmax
      valIndep := hvi
      resIndep := hri
      res_sep := hrs
      r_eq := hrK
      s_eq := hsK
      dim_eq := hdim }
  have hprod : ∀ a : Fin C'.r → ℤ, ∏ i, C'.x i ^ a i = (∏ i, ex i ^ a i) * ∏ i, x1 i ^ a i := by
    intro a; rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hxe i, mul_zpow]
  have hxK : ∀ a : Fin C'.r → ℤ, (∏ i, x1 i ^ a i) ∈ K := fun a =>
    prod_mem fun i _ => zpow_mem (hx1K i) _
  have hx1p0 : ∀ a : Fin C'.r → ℤ, (∏ i, x1 i ^ a i) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx10 i)
  have hMonoT : ∀ f ∈ K, (C.IsMonomial f ↔ C'.IsMonomial f) := by
    intro f hf
    constructor
    · rintro ⟨γ, hγ, e, he, he1, a, rfl⟩
      obtain ⟨hP, hP1⟩ := prod_zpow_mem_ring_and_valuation_eq_one C' ex hexR hex1 a
      have hP0 : (∏ i, ex i ^ a i) ≠ 0 := fun h => by
        rw [h, map_zero] at hP1; exact zero_ne_one hP1
      refine ⟨γ, hγ, e * (∏ i, ex i ^ a i)⁻¹, mul_mem (hctrR he) (C'.inv_mem_of_valuation_eq_one hP hP1), ?_, a, ?_⟩
      · rw [map_mul, map_inv₀, he1, hP1]; simp
      · show algebraMap k Ω γ * e * ∏ i, x1 i ^ a i = _
        rw [hprod a]; field_simp
    · rintro ⟨γ, hγ, e, he, he1, a, rfl⟩
      obtain ⟨hP, hP1⟩ := prod_zpow_mem_ring_and_valuation_eq_one C' ex hexR hex1 a
      have hγ0 : algebraMap k Ω γ ≠ 0 := by simpa using hγ
      have heK : e * ∏ i, ex i ^ a i ∈ K := by
        have : e * ∏ i, ex i ^ a i =
            (algebraMap k Ω γ * e * ∏ i, C'.x i ^ a i) / (algebraMap k Ω γ * ∏ i, x1 i ^ a i) := by
          rw [hprod a]; field_simp [hx1p0 a]
        rw [this]; exact div_mem hf (mul_mem (K.algebraMap_mem γ) (hxK a))
      refine ⟨γ, hγ, e * ∏ i, ex i ^ a i, hdesc _ heK (mul_mem he hP), ?_, a, ?_⟩
      · rw [map_mul, he1, hP1, one_mul]
      · show _ = algebraMap k Ω γ * (e * ∏ i, ex i ^ a i) * ∏ i, x1 i ^ a i
        rw [hprod a]; ring
  have hInT : ∀ f ∈ K, (C.IsGroundMaximalIdealMultiple f ↔ C'.IsGroundMaximalIdealMultiple f) := by
    intro f hf
    constructor
    · rintro ⟨ϖ₁, hϖ₁, g, hg, rfl⟩
      exact ⟨ϖ₁, hϖ₁, g, hctrR hg, rfl⟩
    · rintro ⟨ϖ₁, hϖ₁, g, hg, rfl⟩
      by_cases h0 : ϖ₁ = 0
      · exact ⟨ϖ₁, hϖ₁, 0, zero_mem _, by simp [h0]⟩
      · have h0' : algebraMap k Ω ϖ₁ ≠ 0 := by simpa using h0
        have hgK : g ∈ K := by
          have : g = algebraMap k Ω ϖ₁ * g / algebraMap k Ω ϖ₁ := by field_simp
          rw [this]; exact div_mem hf (K.algebraMap_mem _)
        exact ⟨ϖ₁, hϖ₁, g, hdesc g hgK hg, rfl⟩
  refine ⟨C, ?_, fun f hf => ⟨⟨fun h => hctrR h, hdesc f hf⟩, hMonoT f hf, hInT f hf⟩,
    ⟨rfl, fun i => ⟨ex i, hexR i, hex1 i, hxe i⟩⟩, rfl,
    ⟨(∏ i, ex i)⁻¹, C'.inv_mem_of_valuation_eq_one hpe.1 hpe.2, by rw [map_inv₀, hpe.2, inv_one], hx0e⟩, ?_, ?_⟩
  · refine ValuationChart.hasMonomialDenominatorsOver_of_eq_centerSubalgebra (C := C) (B := B1) rfl (fun f hf => hdesc f (hAK f hf) (hAR hf))
      fun g hg => ?_
    obtain ⟨b, hbA, hbm, hgb⟩ := hDenB g hg
    exact ⟨b, hbA, (hMonoT b (hAK _ hbA)).2 hbm, hgb⟩
  · rintro β ⟨γ, hγ, e, he, he1, a, rfl⟩
    obtain ⟨hP, hP1⟩ := prod_zpow_mem_ring_and_valuation_eq_one C' ex hexR hex1 a
    have hγ0 : algebraMap k Ω γ ≠ 0 := by simpa using hγ
    refine ⟨algebraMap k Ω γ * ∏ i, x1 i ^ a i, mul_mem (K.algebraMap_mem γ) (hxK a),
      ⟨γ, hγ, 1, one_mem _, map_one w, a, by rw [mul_one]⟩, ?_, ?_⟩
    · rw [hprod a, map_mul, map_mul, map_mul, map_mul, he1, hP1]; ring
    · have : (algebraMap k Ω γ * e * ∏ i, C'.x i ^ a i) / (algebraMap k Ω γ * ∏ i, x1 i ^ a i) =
          e * ∏ i, ex i ^ a i := by
        rw [hprod a]; field_simp [hx1p0 a]
      rw [this]; exact mul_mem he hP
  · exact hRE.trans (centerSubalgebra_sup_centerSubalgebra B1 _).symm

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
