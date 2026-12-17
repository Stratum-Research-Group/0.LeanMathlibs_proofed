import Desingularization.SemistableReduction.StableCharts.UniquePointOfGaussTuple
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {M : ℕ}

theorem mem_adjoinTuple (b : Fin M → Ω) (i : Fin M) : b i ∈ adjoinTuple K b :=
  (le_sup_right : adjoin k (range b) ≤ adjoinTuple K b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_extension_restrictQ_of_isGaussTuple (Y : PushedEmbedding X) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (restrictQ Y) b' 1) :
    ∃ Qb : adjoinTuple K b →ₐ[k] Ω, (∀ f : K, Qb (IntermediateField.inclusion le_sup_left f) = restrictQ Y f) ∧
      (∀ i, Qb ⟨b i, mem_adjoinTuple b i⟩ = b' i) ∧
      ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleInto le_sup_left (mem_adjoinTuple b) q) = eval₂ (restrictQ Y : K →+* Ω) b' q :=
  exists_algHom_extend_of_isGaussTuple le_sup_left (mem_adjoinTuple b) le_rfl (fun _ => zero_lt_one) hgb hgb'

theorem norm_apply_le_one_of_mem_secondChart_sup_adjoin (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (restrictQ Y) b' 1) (Qb : adjoinTuple K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleInto le_sup_left (mem_adjoinTuple b) q) = eval₂ (restrictQ Y : K →+* Ω) b' q)
    (g : adjoinTuple K b) (hg : (g : Ω) ∈ X.C₂.R ⊔ Algebra.adjoin k (range b)) :
    ‖Qb g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖Qb g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖Qb g‖ = 1) := by
  obtain ⟨q, hq, hgq⟩ := exists_mvPolynomial_eval₂_of_mem_sup_adjoin X.C₂ b hg
  have hg' : g = evalTupleInto le_sup_left (mem_adjoinTuple b) q := Subtype.ext (by rw [coe_evalTupleInto, hgq])
  have hb1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => ((norm_eq_and_norm_coeff_le_of_isGaussTuple hgb').1 i).le
  have hb1K : ∀ i, ‖b i‖ ≤ 1 := fun i => ((norm_eq_and_norm_coeff_le_of_isGaussTuple hgb).1 i).le
  have hc := fun d => norm_restrictQ_of_mem_thirdChart Y hY (q.coeff d) (secondChart_localRing_le_thirdChart_localRing X (hq d))
  have hGK := (norm_eq_and_norm_coeff_le_of_isGaussTuple hgb).2 q
  have hGQ := (norm_eq_and_norm_coeff_le_of_isGaussTuple hgb').2 q
  have hmon : ∀ d : Fin M →₀ ℕ, ‖∏ i, b i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_norm_coeff_le_of_isGaussTuple hgb).1 i]; simp
  have hmon' : ∀ d : Fin M →₀ ℕ, ‖∏ i, b' i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_norm_coeff_le_of_isGaussTuple hgb').1 i]; simp
  rw [hg', hQb]
  have hgv : ((evalTupleInto le_sup_left (mem_adjoinTuple b) q : adjoinTuple K b) : Ω) = eval₂ (K.val : K →+* Ω) b q := by
    rw [coe_evalTupleInto]
  rw [hgv]
  refine ⟨norm_eval₂_le_one_of_norm_coeff_le_one _ hb1 q fun d => (hc d).1, fun hlt => ?_, fun h1 => ?_⟩
  · refine norm_eval₂_lt_one_of_norm_coeff_lt_one _ hb1 q fun d => (hc d).2.1 ?_
    have := hGK d; rw [hmon, mul_one] at this; exact lt_of_le_of_lt this hlt
  · refine le_antisymm (norm_eval₂_le_one_of_norm_coeff_le_one _ hb1 q fun d => (hc d).1) ?_
    by_contra hcon
    push Not at hcon
    have : ∃ d, ‖((q.coeff d : K) : Ω)‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ d, ‖K.val (q.coeff d)‖ < 1 := fun d => by
        have h2 := hGK d; rw [hmon, mul_one] at h2
        exact lt_of_le_of_ne (h2.trans h1.le) (hno d)
      have := norm_eval₂_lt_one_of_norm_coeff_lt_one K.val hb1K q hlt
      rw [h1] at this; exact lt_irrefl _ this
    obtain ⟨d, hd⟩ := this
    have hQd : ‖restrictQ Y (q.coeff d)‖ = 1 := by
      rw [← hd]; exact norm_eq_of_norm_sub_lt (by rw [hd]; exact (hc d).2.2)
    have := hGQ d
    rw [hmon', mul_one, hQd] at this
    exact absurd this (not_le.2 hcon)

theorem secondChart_sup_adjoin_le_adjoinTuple (X : ChartTowerData p K a FF ℓA) (b : Fin M → Ω) :
    X.C₂.R ⊔ Algebra.adjoin k (range b) ≤ (adjoinTuple K b).toSubalgebra :=
  sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K b) (mem_of_mem_localRing X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact mem_adjoinTuple b i))

theorem productChartRing_le_adjoinTuple (X : ChartTowerData p K a FF ℓA) (b : Fin M → Ω) : productChartRing X.C₂ b ≤ (adjoinTuple K b).toSubalgebra := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinTuple K b).div_mem (secondChart_sup_adjoin_le_adjoinTuple X b hg) (secondChart_sup_adjoin_le_adjoinTuple X b hh)

theorem isCentredPoint_productChartRing_comp (Y : PushedEmbedding X) (hY : PushedEmbeddingSpec Y) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (restrictQ Y) b' 1) (Qb : adjoinTuple K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleInto le_sup_left (mem_adjoinTuple b) q) = eval₂ (restrictQ Y : K →+* Ω) b' q) :
    IsCentredPoint (productChartRing X.C₂ b) ![] (Qb.comp (Subalgebra.inclusion (productChartRing_le_adjoinTuple X b))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := secondChart_sup_adjoin_le_adjoinTuple X b hg
  have hhA := secondChart_sup_adjoin_le_adjoinTuple X b hh
  have e : (Subalgebra.inclusion (productChartRing_le_adjoinTuple X b) f : adjoinTuple K b) = (⟨g, hgA⟩ : adjoinTuple K b) / (⟨h, hhA⟩ : adjoinTuple K b) :=
    Subtype.ext (by simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := norm_apply_le_one_of_mem_secondChart_sup_adjoin Y hY hgb hgb' Qb hQb ⟨g, hgA⟩ hg
  have Nh := norm_apply_le_one_of_mem_secondChart_sup_adjoin Y hY hgb hgb' Qb hQb ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qb ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  simp only [AlgHom.comp_apply, e, map_div₀, norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

end
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw
