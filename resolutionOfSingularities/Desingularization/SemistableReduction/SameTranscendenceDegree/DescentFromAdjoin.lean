import Desingularization.SemistableReduction.SameTranscendenceDegree.CenterSubalgebraCoefficients
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization

theorem descentFromAdjoin_of_descendChart_of_toricRefinement {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hD : DescendChart k Ω w) (hR : ToricRefinement k Ω w) :
    DescentFromAdjoin k Ω w := by
  classical
  intro l U a q ρ f ψ hE hSt hψ hf hρ hFar hUa hOut h hS K hK A hA Ψ hΨ
  subst hK
  obtain ⟨hfa, hf'a, hfar⟩ := hFar
  obtain ⟨d, -, hd0, hdf⟩ := ChartDescent.exists_ne_zero_mul_coeff_mem_of_isAffineModel hA f hf
  set f1 := d • f with hf1
  have hc1 : ∀ i, f1.coeff i ∈ A := fun i => by rw [hf1, Polynomial.coeff_smul, smul_eq_mul]; exact hdf i
  have hf1a : f1.eval a = 0 := by rw [hf1, eval_smul, hfa, smul_zero]
  have hder : (derivative f1).eval a = d * (derivative f).eval a := by
    rw [hf1, derivative_smul, eval_smul, smul_eq_mul]
  have hhas : ∀ i, (hasseDeriv i f1).eval a = d * (hasseDeriv i f).eval a := fun i => by
    rw [hf1, LinearMap.map_smul, eval_smul, smul_eq_mul]
  have hd1 : (derivative f1).eval a ≠ 0 := by rw [hder]; exact mul_ne_zero hd0 hf'a
  have hfar1 : ∀ i, 2 ≤ i →
      w ((hasseDeriv i f1).eval a) * ρ ^ (i - 1) ≤ w ((derivative f1).eval a) := by
    intro i hi
    rw [hhas, hder, map_mul, map_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hfar i hi) zero_le
  have hU1 : w U ≤ 1 := by
    rcases hSt.2.2.2 with h1 | ⟨h1, -⟩
    exacts [h1.le, h1.le]
  have ha1 : w a ≤ 1 := by
    have e : a = U ^ q - (U ^ q - a) := by ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ (hUa.le.trans hρ))
    rw [map_pow]
    exact pow_le_one' hU1 q
  obtain ⟨S, hSA, hSΨ⟩ := hE A hA Ψ hΨ
  obtain ⟨B, hB, hLocalRingEq⟩ := S.exists_isAffineModel_localRing_eq
  have hA' : IsAffineModel w (l ⊔ k⟮a⟯) (B ⊔ Algebra.adjoin k {a}) := by
    have := hB.sup_adjoin hw {a} (by simpa using ha1)
    rw [Finset.coe_singleton] at this
    exact this
  set L := l ⊔ k⟮a⟯ with hL
  have hlL : l ≤ L := le_sup_left
  have haL : a ∈ L := (le_sup_right : k⟮a⟯ ≤ L) (mem_adjoin_simple_self k a)
  have hf1L : ∀ i, f1.coeff i ∈ L := fun i => hlL (hA.le_toSubalgebra (hc1 i))
  let N := f1.natDegree
  let Ψ' : Finset Ω := Finset.univ.image S.x ∪ insert ((derivative f1).eval a)
      (((Finset.range (N + 1)).image fun i => (hasseDeriv i f1).eval a).filter (· ≠ 0))
  have hΨ' : ∀ z ∈ Ψ', z ∈ L ∧ z ≠ 0 := by
    intro z hz
    simp only [Ψ', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with ⟨i, rfl⟩ | rfl | ⟨⟨i, -, rfl⟩, hz0⟩
    · exact ⟨hlL (S.mem_field_of_mem_localRing (S.x_mem i).1), S.monomialCoordinates_ne_zero i⟩
    · exact ⟨ChartDescent.eval_mem_of_coeff_mem L (ChartDescent.coeff_derivative_mem_of_coeff_mem L hf1L) haL, hd1⟩
    · exact ⟨ChartDescent.eval_mem_of_coeff_mem L (ChartDescent.coeff_hasseDeriv_mem_of_coeff_mem L hf1L i) haL, hz0⟩
  have hSm : IsSmallIntegralAt w L U h := ⟨fun i => ⟨hlL (hS.1 i).1, (hS.1 i).2⟩, hS.2⟩
  obtain ⟨C', ⟨hC'D, hC'S, hC'ψ, hC'β⟩, ⟨β', hβ'm, hβ'w, hβ'R⟩, hC'h⟩ :=
    hOut h hSm (L ⊔ k⟮U⟯) rfl _ hA' Ψ' hΨ'
  have hxC' : ∀ i, C'.IsMonomial (S.x i) := fun i =>
    (hC'S _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1
  have hBC' : B ≤ C'.R := fun x hx => hC'D.1
    ((le_sup_left.trans le_sup_left : B ≤ (B ⊔ Algebra.adjoin k {a}) ⊔ Algebra.adjoin k {U}) hx)
  have hSC' : S.R ≤ C'.R := by rw [hLocalRingEq]; exact ChartDescent.centerSubalgebra_le_localRing C' hBC'
  have hUC' : U ∈ C'.R :=
    hC'D.1 (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton U)))
  have haC' : a ∈ C'.R := hC'D.1 (Algebra.mem_sup_left
    (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton a))))
  let m : ℕ → Ω := fun i => β' ^ (i - 1) * (hasseDeriv i f1).eval a / (derivative f1).eval a
  let M : Finset Ω :=
    ((Finset.range (N + 1)).filter fun i => 2 ≤ i ∧ (hasseDeriv i f1).eval a ≠ 0).image m
  have hd1Ψ' : (derivative f1).eval a ∈ Ψ' :=
    Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hiN : ∀ i, (hasseDeriv i f1).eval a ≠ 0 → i < N + 1 := by
    intro i hi
    by_contra hlt
    exact hi (by rw [hasseDeriv_eq_zero_of_lt_natDegree f1 i (by omega)]; simp)
  have hhΨ' : ∀ i, (hasseDeriv i f1).eval a ≠ 0 → (hasseDeriv i f1).eval a ∈ Ψ' := by
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨i, Finset.mem_range.2 (hiN i hi), rfl⟩, hi⟩))
  have hMmono : ∀ z ∈ M, C'.IsMonomial z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi0 := (Finset.mem_filter.1 hi).2.2
    exact ((hβ'm.pow _).mul (hC'S _ (hhΨ' i hi0)).1).div (hC'S _ hd1Ψ').1
  obtain ⟨C'', hRR, hSees'', hMo'', hIF'', -, hDO''⟩ := hR _ C' M hMmono
  have hβ'0 : β' ≠ 0 := hβ'm.ne_zero
  have hhasse : ∀ i, 2 ≤ i →
      C''.IsMultipleOfFullMonomial ((U ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a / (derivative f1).eval a) ∧
      w ((U ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a / (derivative f1).eval a) < 1 := by
    intro i hi
    by_cases h0 : (hasseDeriv i f1).eval a = 0
    · rw [h0, mul_zero, zero_div]
      exact ⟨MonomialChart.isMultipleOfFullMonomial_zero, by simp⟩
    have hmM : m i ∈ M :=
      Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hiN i h0), hi, h0⟩, rfl⟩
    obtain ⟨-, -, hm2⟩ := hSees'' _ hmM
    have hwm : w (m i) < 1 := by
      simp only [m]
      rw [map_div₀, map_mul, map_pow]
      exact ChartDescent.pow_mul_div_lt_one_of_mul_pow_le hβ'w (by omega : i - 1 ≠ 0)
        (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0))
        (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hd1)) (hfar1 i hi)
    have he : (U ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a / (derivative f1).eval a =
        ((U ^ q - a) / β') ^ (i - 1) * m i := by
      simp only [m]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ'0)]
    rw [he]
    have hq : (U ^ q - a) / β' ∈ C''.R := hRR hβ'R
    refine ⟨(hm2 hwm).mul_left (pow_mem hq _), ?_⟩
    rw [map_mul, map_pow]
    calc w ((U ^ q - a) / β') ^ (i - 1) * w (m i) ≤ 1 * w (m i) :=
          mul_le_mul_of_nonneg_right (pow_le_one' (C''.valuation_le_one hq) _) zero_le
      _ < 1 := by rwa [one_mul]
  have hBS : B ≤ S.R := by rw [hLocalRingEq]; exact ChartDescent.le_centerSubalgebra B
  have hDO : C''.HasMonomialDenominatorsOver ((S.R ⊔ Algebra.adjoin k {U}) ⊔ Algebra.adjoin k {a}) := by
    refine (hDO'' _ hC'D).mono ?_ ?_
    · exact sup_le (sup_le (hBS.trans (le_sup_left.trans le_sup_left)) le_sup_right)
        (le_sup_right.trans le_sup_left)
    · refine sup_le (sup_le (hSC'.trans hRR) ?_) ?_
      · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (hRR hUC'))
      · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (hRR haC'))
  have hUK : U ∈ l ⊔ k⟮U⟯ := (le_sup_right : k⟮U⟯ ≤ l ⊔ k⟮U⟯) (mem_adjoin_simple_self k U)
  have hlK : l ≤ l ⊔ k⟮U⟯ := le_sup_left
  have hKK' : l ⊔ k⟮U⟯ ≤ L ⊔ k⟮U⟯ := sup_le_sup_right hlL _
  have hDK : A ⊔ Algebra.adjoin k {U} ≤ (l ⊔ k⟮U⟯ : IntermediateField k Ω).toSubalgebra :=
    sup_le (fun x hx => hlK (hA.le_toSubalgebra hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUK))
  have hDsub : A ⊔ Algebra.adjoin k {U} ≤ C'.R :=
    sup_le (hSA.1.trans hSC') (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUC'))
  obtain ⟨D', hDD', hD'⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C'' (A ⊔ Algebra.adjoin k {U})
  have hSD' : S.R ⊔ Algebra.adjoin k {U} ≤ D' := by
    refine sup_le ?_ ?_
    · intro g hg
      obtain ⟨b, hb, hbm, hgb⟩ := hSA.2 g hg
      exact (hD' g).2 ⟨b, Algebra.mem_sup_left hb, hMo'' _ (MonomialChart.IsMonomial.of_localRing_le hSC' hxC' hbm),
        Algebra.mem_sup_left hgb⟩
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.2
        (hDD' (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton U)))))
  have hden : ∀ g ∈ S.R ⊔ Algebra.adjoin k {U}, C''.HasMonomialDenominator (A ⊔ Algebra.adjoin k {U}) g :=
    fun g hg => (hD' g).1 (hSD' hg)
  have hΨD : ∀ z ∈ Ψ, z ∈ l ⊔ k⟮U⟯ ∧ C''.IsMonomial z := fun z hz =>
    ⟨hlK (hΨ z hz).1, hMo'' _ (MonomialChart.IsMonomial.of_localRing_le hSC' hxC' (hSΨ z hz).1)⟩
  have hτ : U ^ q ∈ S.R ⊔ Algebra.adjoin k {U} :=
    pow_mem (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton U))) q
  obtain ⟨C, hCD, hCΨ, htr, hβtr⟩ := hD l (l ⊔ k⟮U⟯) (L ⊔ k⟮U⟯) S U (A ⊔ Algebra.adjoin k {U}) f1
    (U ^ q) a C'' Ψ rfl hSt.2.1 hKK' hDK (hDsub.trans hRR) hden
    (fun i => Algebra.mem_sup_left (hSA.1 (hc1 i))) hτ hf1a hDO (hMo'' _ (hC'S _ hd1Ψ').1) hhasse hΨD
  have hψK : ψ.eval U ∈ l ⊔ k⟮U⟯ := ChartDescent.eval_mem_of_coeff_mem _ (fun n => hlK (hψ n)) hUK
  have hhK : h.eval U ∈ l ⊔ k⟮U⟯ := ChartDescent.eval_mem_of_coeff_mem _ (fun n => hlK (hS.1 n).1) hUK
  refine ⟨C, ⟨hCD, hCΨ, (htr _ hψK).2.1 (hMo'' _ hC'ψ), fun hU => ?_⟩,
    (htr _ hhK).2.2 (hIF'' _ hC'h)⟩
  obtain ⟨β, hβm, hβw, hβR⟩ := hC'β hU
  obtain ⟨β₀, h1, h2, h3⟩ := hβtr U hUK β (hMo'' _ hβm) (hRR hβR)
  exact ⟨β₀, h1, h2.trans hβw, h3⟩

end Desingularization.SemistableReduction.GoodCharts
