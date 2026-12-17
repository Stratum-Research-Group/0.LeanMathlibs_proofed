import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.MinDegreeDescentMonomialUnits
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.MinimalDegreeDescent

theorem descendChartOfMinDegree_of_abhyankarInequality {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hA : AbhyankarInequality k Ω w) (hM : ChartMonomialProperties k Ω w) : DescendChartOfMinDegree k Ω w := by
  intro K K' A G θ₀ θ hKK' hAK hH hmin C' hDen hIF
  obtain ⟨hAR, hθR, hδx, hδ1⟩ := le_localRing_and_root_mem_of_isHenselianRoot hH C' hDen hIF
  obtain ⟨B1, hfg, hB1K, hB1R, hH1, hRE, hDenB⟩ := exists_fg_isHenselianRoot_localRing_eq hM hAK hH C' hDen hIF
  have hR1 : ∀ f ∈ C'.R, w f ≤ 1 := fun f hf => C'.valuation_le_one hf
  have hB1one : ∀ f ∈ B1, w f ≤ 1 := fun f hf => hR1 f (hB1R hf)
  have hdesc : ∀ f ∈ K, f ∈ C'.R → f ∈ localizationAtCenterSubalgebra w B1 := fun f hf hfR =>
    hH1.mem_localizationAtCenterSubalgebra_of_mem_sup_adjoin hB1K hB1one hmin hf (hRE ▸ hfR)
  have hctrR : localizationAtCenterSubalgebra w B1 ≤ C'.R := by rw [hRE]; exact localizationAtCenterSubalgebra_mono le_sup_left
  have hctrK : localizationAtCenterSubalgebra w B1 ≤ K.toSubalgebra := localizationAtCenterSubalgebra_le_intermediateField hB1K
  have hsub : ∀ F : IntermediateField k Ω, B1 ≤ F.toSubalgebra →
      K' ≤ F ⊔ IntermediateField.adjoin k {θ} := by
    intro F hF f hf
    obtain ⟨g, hg, h, hh, -, rfl⟩ := C'.exists_eq_div hf
    have hle : C'.R ≤ (F ⊔ IntermediateField.adjoin k {θ}).toSubalgebra := by
      rw [hRE]
      refine localizationAtCenterSubalgebra_le_intermediateField (sup_le (fun x hx => (le_sup_left : F ≤ F ⊔ _) (hF hx)) ?_)
      exact Algebra.adjoin_le (Set.singleton_subset_iff.2
        ((le_sup_right : IntermediateField.adjoin k {θ} ≤ F ⊔ _)
          (IntermediateField.mem_adjoin_simple_self k θ)))
    exact div_mem (hle hg) (hle hh)
  have hθK' : θ ∈ K' := C'.mem_field_of_mem_localRing hθR
  have hK'eq : K' = K ⊔ IntermediateField.adjoin k {θ} :=
    le_antisymm (hsub K hB1K) (sup_le hKK' (IntermediateField.adjoin_simple_le_iff.2 hθK'))
  have hKL : K ≤ IntermediateField.adjoin k (B1 : Set Ω) :=
    le_adjoin_of_natDegree_le_minpoly hB1K (hKK'.trans (hsub _ (fun x hx => IntermediateField.subset_adjoin k _ hx)))
      hH1.1 hH1.2.1 hH1.2.2.2.1 hmin
  have hAff : IsAffineModel w K B1 := by
    refine ⟨hfg, hB1one, fun f => ⟨fun hf => ?_, ?_⟩⟩
    · have := hKL hf
      rw [IntermediateField.mem_adjoin_iff_div] at this
      obtain ⟨r, hr, s, hs, e⟩ := this
      rw [Algebra.adjoin_eq] at hr hs
      exact ⟨r, hr, s, hs, e⟩
    · rintro ⟨g, hg, h, hh, rfl⟩; exact div_mem (hB1K hg) (hB1K hh)
  have hKfin : Algebra.EssFiniteType k K := hAff.essFiniteType
  have hθ1B : newtonIterate G θ₀ 1 ∈ localizationAtCenterSubalgebra w B1 :=
    hdesc _ (hH.newtonIterate_mem_intermediateField hAK 1) (hH.newtonIterate_mem hAR hR1 C'.localizationAtCenterSubalgebra_localRing 1)
  have ap := fun t (ht : t ∈ C'.R) => exists_mem_localizationAtCenterSubalgebra_sub_eq_sq_mul hH C' hAR hθR hB1R hRE hθ1B ht
  set D := θ₀ - θ with hD
  have hDR : D ∈ C'.R := sub_mem (hAR hH.2.2.1) hθR
  have hDK' : D ∈ K' := C'.mem_field_of_mem_localRing hDR
  have hsmall : ∀ q ∈ C'.R, w (D ^ 2 * q) < 1 := fun q hq => by
    refine lt_of_le_of_lt (valuation_mul_le_of_mem_localRing C' hq) ?_
    rw [map_pow]; exact pow_lt_one₀ zero_le hδ1 (by norm_num)
  choose x1 hx1B qx hqx hx1 using fun i => ap (C'.x i) (C'.x_mem i).1
  choose y1 hy1B qy hqy hy1 using fun j => ap (C'.y j) (C'.y_mem j).1
  choose W1 hW1B qW hqW hW1 using fun l => ap (C'.W l) (C'.W_mem l)
  have hx0 : ∀ i, C'.x i ≠ 0 := C'.monomialCoordinates_ne_zero
  have hDx : ∀ i, D / C'.x i ∈ C'.R := by
    intro i
    have : D / C'.x i = D / (∏ l, C'.x l) * ∏ l ∈ Finset.univ.erase i, C'.x l := by
      rw [← Finset.mul_prod_erase Finset.univ C'.x (Finset.mem_univ i)]
      have : ∏ l ∈ Finset.univ.erase i, C'.x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hx0 l
      field_simp
    rw [this]; exact mul_mem hδx (prod_mem fun l _ => (C'.x_mem l).1)
  have hmR : ∀ i, D * (D / C'.x i * qx i) ∈ C'.R := fun i => mul_mem hDR (mul_mem (hDx i) (hqx i))
  have hm1 : ∀ i, w (D * (D / C'.x i * qx i)) < 1 := fun i =>
    lt_of_le_of_lt (valuation_mul_le_of_mem_localRing C' (mul_mem (hDx i) (hqx i))) hδ1
  have hxm : ∀ i, x1 i = C'.x i * (1 + D * (D / C'.x i * qx i)) := by
    intro i
    have e : D / C'.x i * C'.x i = D := div_mul_cancel₀ D (hx0 i)
    linear_combination hx1 i - D * qx i * e
  have hu1 : ∀ i, w (1 + D * (D / C'.x i * qx i)) = 1 := fun i =>
    valuation_eq_one_of_sub_lt_one (x := 1) (map_one w) (by rw [add_sub_cancel_left]; exact hm1 i)
  have huR : ∀ i, 1 + D * (D / C'.x i * qx i) ∈ C'.R := fun i => add_mem (one_mem _) (hmR i)
  have hu0 : ∀ i, 1 + D * (D / C'.x i * qx i) ≠ 0 := fun i h => by
    have := hu1 i; rw [h, map_zero] at this; exact zero_ne_one this
  set ex : Fin C'.r → Ω := fun i => (1 + D * (D / C'.x i * qx i))⁻¹ with hexdef
  have hexR : ∀ i, ex i ∈ C'.R := fun i => C'.inv_mem (huR i) (hu1 i)
  have hex1 : ∀ i, w (ex i) = 1 := fun i => by simp only [hexdef, map_inv₀, hu1 i, inv_one]
  have hxe : ∀ i, C'.x i = ex i * x1 i := fun i => by
    show C'.x i = (1 + D * (D / C'.x i * qx i))⁻¹ * x1 i
    rw [hxm i, mul_comm (C'.x i), inv_mul_cancel_left₀ (hu0 i)]
  have hx10 : ∀ i, x1 i ≠ 0 := fun i => by rw [hxm i]; exact mul_ne_zero (hx0 i) (hu0 i)
  have hwx : ∀ i, w (x1 i) = w (C'.x i) := fun i => by rw [hxm i, map_mul, hu1 i, mul_one]
  have hx1lt : ∀ i, w (x1 i) < 1 := fun i => by rw [hwx i]; exact (C'.x_mem i).2
  have hy1lt : ∀ j, w (y1 j) < 1 := fun j => by
    have : y1 j = C'.y j + D ^ 2 * qy j := by linear_combination hy1 j
    rw [this]; exact Valuation.map_add_lt w (C'.y_mem j).2 (hsmall _ (hqy j))
  have hWc : ∀ l, w (W1 l - C'.W l) < 1 := fun l => by rw [hW1 l]; exact hsmall _ (hqW l)
  have hWle : ∀ l, w (C'.W l) ≤ 1 := fun l => hR1 _ (C'.W_mem l)
  have hδId : MemIdealSpan C'.R (Sum.elim x1 y1) D := by
    by_cases hr : C'.r = 0
    · rw [eq_zero_of_numMonomialCoordinates_eq_zero hw hA C' hr hDK' hδ1]; exact MemIdealSpan.zero
    · obtain i : Fin C'.r := ⟨0, Nat.pos_of_ne_zero hr⟩
      have : D = (D / C'.x i * ex i) * x1 i := by
        rw [mul_assoc, ← hxe i, div_mul_cancel₀ _ (hx0 i)]
      rw [this]; exact MemIdealSpan.mul_left (mul_mem (hDx i) (hexR i)) (MemIdealSpan.self (Sum.inl i))
  have hxyIn : ∀ l, MemIdealSpan C'.R (Sum.elim x1 y1) (C'.params l) := by
    rintro (i | j)
    · show MemIdealSpan C'.R (Sum.elim x1 y1) (C'.x i)
      rw [hxe i]; exact MemIdealSpan.mul_left (hexR i) (MemIdealSpan.self (Sum.inl i))
    · show MemIdealSpan C'.R (Sum.elim x1 y1) (C'.y j)
      have : C'.y j = y1 j - (D * qy j) * D := by linear_combination -(hy1 j)
      rw [this]; exact MemIdealSpan.sub (MemIdealSpan.self (Sum.inr j)) (MemIdealSpan.mul_left (mul_mem hDR (hqy j)) hδId)
  have hmax : ∀ f ∈ localizationAtCenterSubalgebra w B1, w f < 1 → ∃ (a : Fin C'.r → Ω) (b : Fin C'.c → Ω),
      (∀ i, a i ∈ localizationAtCenterSubalgebra w B1) ∧ (∀ j, b j ∈ localizationAtCenterSubalgebra w B1) ∧ f = ∑ i, a i * x1 i + ∑ j, b j * y1 j := by
    intro f hf h1
    have h2 : MemIdealSpan C'.R (Sum.elim x1 y1) f := MemIdealSpan.trans le_rfl hxyIn (C'.memIdealSpan_params (hctrR hf) h1)
    rw [hRE] at h2
    have h3 := hH1.memIdealSpan_of_memIdealSpan_sup_adjoin hB1K hB1one hmin (z := Sum.elim x1 y1)
      (fun l => by rcases l with i | j; exacts [hctrK (hx1B i), hctrK (hy1B j)]) (hctrK hf) h2
    exact memIdealSpan_sum_elim_iff.1 h3
  have hvi : Desingularization.MultiplicativelyIndependentValues w x1 := ⟨hx10, fun a ha => C'.valIndep.2 a (by simpa only [hwx] using ha)⟩
  have hri : Desingularization.AlgebraicIndependentResidues k w W1 := residueIndependent_of_sub_lt_one hw hWle hWc C'.resIndep
  have hrs : ResidueSeparableOver w (localizationAtCenterSubalgebra w B1) W1 := residueSeparableOver_of_sub_lt_one hw hWle hWc hctrR hR1 C'.res_sep
  have hrK : C'.r = Desingularization.rationalRank (Desingularization.restrict w K) := le_antisymm
    (le_ratRank_of_valIndep hw hA hKfin (fun i => hctrK (hx1B i)) hvi)
    (by rw [C'.r_eq]; exact (ratRank_le_and_resTrdeg_le_of_le hw hA C'.essFiniteType hKK').1)
  have hsK : C'.s = Desingularization.residueTrdeg k (Desingularization.restrict w K) := le_antisymm
    (le_resTrdeg_of_resIndep hw hA hKfin (fun l => hctrK (hW1B l)) hri)
    (by rw [C'.s_eq]; exact (ratRank_le_and_resTrdeg_le_of_le hw hA C'.essFiniteType hKK').2)
  have hdim : ((C'.r + C'.c + C'.s : ℕ) : Cardinal.{u}) = Algebra.trdeg k K := by
    rw [hH.trdeg_eq_trdeg_sup_adjoin hAK, ← hK'eq]; exact C'.dim_eq
  let C : MonomialChart w K :=
    { r := C'.r, c := C'.c, s := C'.s, x := x1, y := y1, W := W1, R := localizationAtCenterSubalgebra w B1
      aff := ⟨B1, hAff, rfl⟩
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
    prod_mem fun i _ => zpow_mem (show x1 i ∈ K from hctrK (hx1B i)) _
  have hx1p0 : ∀ a : Fin C'.r → ℤ, (∏ i, x1 i ^ a i) ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx10 i)
  have hMonoT : ∀ f ∈ K, (C.IsMonomial f ↔ C'.IsMonomial f) := by
    intro f hf
    constructor
    · rintro ⟨e, he, he1, a, rfl⟩
      obtain ⟨hP, hP1⟩ := prod_zpow_mem_localRing_and_valuation_eq_one C' ex hexR hex1 a
      have hP0 : (∏ i, ex i ^ a i) ≠ 0 := fun h => by rw [h, map_zero] at hP1; exact zero_ne_one hP1
      refine ⟨e * (∏ i, ex i ^ a i)⁻¹, mul_mem (hctrR he) (C'.inv_mem hP hP1), ?_, a, ?_⟩
      · rw [map_mul, map_inv₀, he1, hP1]; simp
      · show e * ∏ i, x1 i ^ a i = _
        rw [hprod a]; field_simp
    · rintro ⟨e, he, he1, a, rfl⟩
      obtain ⟨hP, hP1⟩ := prod_zpow_mem_localRing_and_valuation_eq_one C' ex hexR hex1 a
      have heK : e * ∏ i, ex i ^ a i ∈ K := by
        have : e * ∏ i, ex i ^ a i = (e * ∏ i, C'.x i ^ a i) / ∏ i, x1 i ^ a i := by
          rw [hprod a]; field_simp [hx1p0 a]
        rw [this]; exact div_mem hf (hxK a)
      refine ⟨e * ∏ i, ex i ^ a i, hdesc _ heK (mul_mem he hP), ?_, a, ?_⟩
      · rw [map_mul, he1, hP1, one_mul]
      · show _ = e * (∏ i, ex i ^ a i) * ∏ i, x1 i ^ a i
        rw [hprod a, mul_assoc]
  have hpe : (∏ i, ex i) ∈ C'.R ∧ w (∏ i, ex i) = 1 :=
    ⟨prod_mem fun i _ => hexR i, by rw [map_prod]; exact Finset.prod_eq_one fun i _ => hex1 i⟩
  have hpe0 : (∏ i, ex i) ≠ 0 := fun h => by have := hpe.2; rw [h, map_zero] at this; exact zero_ne_one this
  have hprod1 : ∏ i, C'.x i = (∏ i, ex i) * ∏ i, x1 i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => hxe i
  have hx1p : (∏ i, x1 i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hx10 i
  have hInT : ∀ f ∈ K, (C.IsMultipleOfFullMonomial f ↔ C'.IsMultipleOfFullMonomial f) := by
    intro f hf
    constructor
    · intro h
      show f / ∏ i, C'.x i ∈ C'.R
      have : f / ∏ i, C'.x i = f / (∏ i, x1 i) * (∏ i, ex i)⁻¹ := by rw [hprod1]; field_simp
      rw [this]; exact mul_mem (hctrR h) (C'.inv_mem hpe.1 hpe.2)
    · intro h
      show f / ∏ i, x1 i ∈ localizationAtCenterSubalgebra w B1
      have : f / ∏ i, x1 i = f / (∏ i, C'.x i) * ∏ i, ex i := by rw [hprod1]; field_simp
      refine hdesc _ (div_mem hf (prod_mem fun i _ => hctrK (hx1B i))) ?_
      rw [this]; exact mul_mem h hpe.1
  refine ⟨C, ?_, fun f hf => ⟨⟨fun h => hctrR h, hdesc f hf⟩, hMonoT f hf, hInT f hf⟩,
    ⟨rfl, fun i => ⟨ex i, hexR i, hex1 i, hxe i⟩⟩, ?_, ?_⟩
  · refine MonomialChart.hasMonomialDenominatorsOver_of_localRing_eq (C := C) (B := B1) rfl (fun f hf => hdesc f (hAK hf) (hAR hf))
      fun g hg => ?_
    obtain ⟨b, hbA, hbm, hgb⟩ := hDenB g hg
    exact ⟨b, hbA, (hMonoT b (hAK hbA)).2 hbm, hgb⟩
  · rintro β ⟨e, he, he1, a, rfl⟩
    obtain ⟨hP, hP1⟩ := prod_zpow_mem_localRing_and_valuation_eq_one C' ex hexR hex1 a
    refine ⟨∏ i, x1 i ^ a i, hxK a, ⟨1, one_mem _, map_one w, a, (one_mul _).symm⟩, ?_, ?_⟩
    · rw [hprod a, map_mul, map_mul, he1, hP1]; simp
    · have : (e * ∏ i, C'.x i ^ a i) / ∏ i, x1 i ^ a i = e * ∏ i, ex i ^ a i := by
        rw [hprod a]; field_simp [hx1p0 a]
      rw [this]; exact mul_mem he hP
  · exact hRE.trans (localizationAtCenterSubalgebra_sup_left B1 _).symm

end Desingularization.SemistableReduction.Charts
