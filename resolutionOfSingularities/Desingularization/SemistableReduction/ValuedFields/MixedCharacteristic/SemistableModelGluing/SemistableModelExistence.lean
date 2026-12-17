import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.CommonDenominator
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.AlgebraicallyClosedValued
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.ModelExistenceReductions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
open Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ChartExpansion

theorem exists_semistableModel {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    {w : Valuation Ω ℝ≥0} (hD : Descends k Ω w) (hR : IsRefinement k Ω w) :
    ReductionImplications.ReductionSteps.DescendsAlongFiniteExtension k Ω w := by
  classical
  intro l U c a q ρ f ψ hE hSt hψ hf hcl hcw hρ hFar hUa hOut h hS K hK A hA Ψ hΨ
  subst hK
  obtain ⟨hfa, hf'a, hfar⟩ := hFar
  obtain ⟨d, -, hd0, hdf⟩ := CoefficientDescent.exists_common_denom hA f hf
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
    have e : a = (U - c) ^ q - ((U - c) ^ q - a) := by ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ (hUa.le.trans hρ))
    rw [map_pow]
    exact pow_le_one' ((Valuation.map_sub w _ _).trans (max_le hU1 hcw)) q
  have hS0 : ∃ S : MonomialChart w l, S.HasDenominatorsOver A ∧ (∀ ψ ∈ Ψ, S.HasCenterOn ψ) ∧ c ∈ S.R := by
    by_cases h0 : c = 0
    · obtain ⟨S, h1, h2⟩ := hE A hA Ψ hΨ
      exact ⟨S, h1, h2, h0 ▸ S.R.zero_mem⟩
    · obtain ⟨S, h1, h2⟩ := hE A hA (insert c Ψ) (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        exacts [⟨hcl, h0⟩, hΨ z hz])
      exact ⟨S, h1, fun z hz => h2 z (Finset.mem_insert_of_mem hz),
        (h2 c (Finset.mem_insert_self _ _)).2.1 hcw⟩
  obtain ⟨S, hSA, hSΨ, hcS⟩ := hS0
  obtain ⟨B, hB, hSB⟩ := S.exists_isAffine
  have hA' : IsAffine w (l ⊔ k⟮a⟯) (B ⊔ Algebra.adjoin (valuationRing k w) {a}) := by
    have := hB.sup_adjoin {a} (by simpa using ha1)
    rw [Finset.coe_singleton] at this
    exact this
  set L := l ⊔ k⟮a⟯ with hL
  have hlL : l ≤ L := le_sup_left
  have haL : a ∈ L := (le_sup_right : k⟮a⟯ ≤ L) (mem_adjoin_simple_self k a)
  have hf1L : ∀ i, f1.coeff i ∈ L := fun i => hlL (hA.le (hc1 i))
  let N := f1.natDegree
  let Ψ' : Finset Ω := Finset.univ.image S.x ∪ insert ((derivative f1).eval a)
      (((Finset.range (N + 1)).image fun i => (hasseDeriv i f1).eval a).filter (· ≠ 0))
  have hΨ' : ∀ z ∈ Ψ', z ∈ L ∧ z ≠ 0 := by
    intro z hz
    simp only [Ψ', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_filter] at hz
    rcases hz with ⟨i, rfl⟩ | rfl | ⟨⟨i, -, rfl⟩, hz0⟩
    · exact ⟨hlL (S.mem_field (S.x_mem i).1), S.x_ne_zero i⟩
    · exact ⟨CoefficientDescent.eval_mem L (CoefficientDescent.derivative_coeff_mem L hf1L) haL, hd1⟩
    · exact ⟨CoefficientDescent.eval_mem L (CoefficientDescent.hasseDeriv_coeff_mem L hf1L i) haL, hz0⟩
  have hSm : HasSmallValuation w L U h := ⟨fun i => ⟨hlL (hS.1 i).1, (hS.1 i).2⟩, hS.2⟩
  obtain ⟨C', ⟨hC'D, hC'S, hC'ψ, hC'β⟩, ⟨β', hβ'm, hβ'w, hβ'R⟩, hC'h⟩ :=
    hOut h hSm (L ⊔ k⟮U⟯) rfl _ hA' Ψ' hΨ'
  have hxC' : ∀ i, C'.monomial (S.x i) := fun i =>
    (hC'S _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).1
  have hBC' : B ≤ C'.R := fun x hx => hC'D.1
    ((le_sup_left.trans le_sup_left : B ≤ (B ⊔ Algebra.adjoin (valuationRing k w) {a}) ⊔
      Algebra.adjoin (valuationRing k w) {U}) hx)
  have hSC' : S.R ≤ C'.R := by rw [hSB]; exact CoefficientDescent.bound_le C' hBC'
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
  have hMmono : ∀ z ∈ M, C'.monomial z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    have hi0 := (Finset.mem_filter.1 hi).2.2
    exact ((hβ'm.pow _).mul (hC'S _ (hhΨ' i hi0)).1).div (hC'S _ hd1Ψ').1
  obtain ⟨C'', hRR, hSees'', hMo'', hIF'', -, hDO'', -⟩ := hR _ C' M hMmono 0 zero_lt_one
  have hβ'0 : β' ≠ 0 := hβ'm.ne_zero
  have hhasse : ∀ i, 2 ≤ i →
      C''.IsContainedInFull (((U - c) ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a /
        (derivative f1).eval a) ∧
      w (((U - c) ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a /
        (derivative f1).eval a) < 1 := by
    intro i hi
    by_cases h0 : (hasseDeriv i f1).eval a = 0
    · rw [h0, mul_zero, zero_div]
      exact ⟨MonomialChart.zero_mem_fullIdeal, by simp⟩
    have hmM : m i ∈ M :=
      Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 (hiN i h0), hi, h0⟩, rfl⟩
    obtain ⟨-, -, hm2⟩ := hSees'' _ hmM
    have hwm : w (m i) < 1 := by
      simp only [m]
      rw [map_div₀, map_mul, map_pow]
      exact CoefficientDescent.valuation_estimate hβ'w (by omega : i - 1 ≠ 0)
        (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 h0))
        (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hd1)) (hfar1 i hi)
    have he : ((U - c) ^ q - a) ^ (i - 1) * (hasseDeriv i f1).eval a / (derivative f1).eval a =
        (((U - c) ^ q - a) / β') ^ (i - 1) * m i := by
      simp only [m]
      field_simp
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hβ'0)]
    rw [he]
    have hq : ((U - c) ^ q - a) / β' ∈ C''.R := hRR hβ'R
    refine ⟨(hm2 hwm).mul_left (pow_mem hq _), ?_⟩
    rw [map_mul, map_pow]
    calc w (((U - c) ^ q - a) / β') ^ (i - 1) * w (m i) ≤ 1 * w (m i) :=
          mul_le_mul_of_nonneg_right (pow_le_one' (C''.le_one hq) _) zero_le
      _ < 1 := by rwa [one_mul]
  have hBS : B ≤ S.R := by rw [hSB]; exact CoefficientDescent.le_bound B
  have hDO : C''.HasDenominatorsOver ((S.R ⊔ Algebra.adjoin (valuationRing k w) {U}) ⊔
      Algebra.adjoin (valuationRing k w) {a}) := by
    refine (hDO'' _ hC'D).mono ?_ ?_
    · exact sup_le (sup_le (hBS.trans (le_sup_left.trans le_sup_left)) le_sup_right)
        (le_sup_right.trans le_sup_left)
    · refine sup_le (sup_le (hSC'.trans hRR) ?_) ?_
      · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (hRR hUC'))
      · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 (hRR haC'))
  have hUK : U ∈ l ⊔ k⟮U⟯ := (le_sup_right : k⟮U⟯ ≤ l ⊔ k⟮U⟯) (mem_adjoin_simple_self k U)
  have hlK : l ≤ l ⊔ k⟮U⟯ := le_sup_left
  have hKK' : l ⊔ k⟮U⟯ ≤ L ⊔ k⟮U⟯ := sup_le_sup_right hlL _
  have hDK : ∀ g ∈ A ⊔ Algebra.adjoin (valuationRing k w) {U}, g ∈ l ⊔ k⟮U⟯ := by
    have hle : A ⊔ Algebra.adjoin (valuationRing k w) {U} ≤
        (l ⊔ k⟮U⟯ : IntermediateField k Ω).toSubalgebra.restrictScalars (valuationRing k w) :=
      sup_le (fun x hx => hlK (hA.le hx)) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUK))
    exact fun g hg => hle hg
  have hDsub : A ⊔ Algebra.adjoin (valuationRing k w) {U} ≤ C'.R :=
    sup_le (hSA.1.trans hSC') (Algebra.adjoin_le (Set.singleton_subset_iff.2 hUC'))
  obtain ⟨D', hDD', hD'⟩ := MonomialChart.exists_denominatorAlgebra C'' (A ⊔ Algebra.adjoin (valuationRing k w) {U})
  have hSD' : S.R ⊔ Algebra.adjoin (valuationRing k w) {U} ≤ D' := by
    refine sup_le ?_ ?_
    · intro g hg
      obtain ⟨b, hb, hbm, hgb⟩ := hSA.2 g hg
      exact (hD' g).2 ⟨b, Algebra.mem_sup_left hb, hMo'' _ (MonomialChart.monomial.of_le hSC' hxC' hbm),
        Algebra.mem_sup_left hgb⟩
    · exact Algebra.adjoin_le (Set.singleton_subset_iff.2
        (hDD' (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton U)))))
  have hden : ∀ g ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {U},
      C''.HasDenominatorsIn (A ⊔ Algebra.adjoin (valuationRing k w) {U}) g :=
    fun g hg => (hD' g).1 (hSD' hg)
  have hΨD : ∀ z ∈ Ψ, z ∈ l ⊔ k⟮U⟯ ∧ C''.monomial z := fun z hz =>
    ⟨hlK (hΨ z hz).1, hMo'' _ (MonomialChart.monomial.of_le hSC' hxC' (hSΨ z hz).1)⟩
  have hτ : (U - c) ^ q ∈ S.R ⊔ Algebra.adjoin (valuationRing k w) {U} :=
    pow_mem (sub_mem (Algebra.mem_sup_right (Algebra.subset_adjoin (Set.mem_singleton U)))
      (Algebra.mem_sup_left hcS)) q
  obtain ⟨C, hCD, hCΨ, htr, hβtr⟩ := hD l (l ⊔ k⟮U⟯) (L ⊔ k⟮U⟯) S U
    (A ⊔ Algebra.adjoin (valuationRing k w) {U}) f1
    ((U - c) ^ q) a C'' Ψ rfl hSt.2.1 hKK' hDK (hDsub.trans hRR) hden
    (fun i => Algebra.mem_sup_left (hSA.1 (hc1 i))) hτ hf1a hDO (hMo'' _ (hC'S _ hd1Ψ').1)
    hhasse hΨD
  have hψK : ∀ P ∈ ψ, P.eval U ∈ l ⊔ k⟮U⟯ := fun P hP =>
    CoefficientDescent.eval_mem _ (fun n => hlK (hψ P hP n)) hUK
  have hhK : h.eval U ∈ l ⊔ k⟮U⟯ := CoefficientDescent.eval_mem _ (fun n => hlK (hS.1 n).1) hUK
  refine ⟨C, ⟨hCD, hCΨ, fun P hP => (htr _ (hψK P hP)).2.1 (hMo'' _ (hC'ψ P hP)),
    fun hU => ?_⟩, (htr _ hhK).2.2 (hIF'' _ hC'h)⟩
  obtain ⟨β, hβm, hβw, hβR⟩ := hC'β hU
  obtain ⟨β₀, h1, h2, h3⟩ := hβtr U hUK β (hMo'' _ hβm) (hRR hβR)
  exact ⟨β₀, h1, h2.trans hβw, h3⟩

theorem semistableReduction_of_forall : ReductionImplications.ReductionSteps.DescendsAlongFiniteExtensionForAll.{u} := fun _ _ k _ _ _ _ _ _ _ _ hG _ => by
  have : Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k := InfinitePerfectField.of_perfectField k
  exact exists_semistableModel (Desingularization.SemistableReduction.RegularModels.ChartExpansion.SemistableModelExistence.descent_semistableModel hG) (ValuationCharts.ChartConstruction.refine hG)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GlobalSemistableModel
