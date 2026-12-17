import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LaurentMonomialNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.LaurentMonomials.LaurentMonomialValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldToricCharts
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem laurentMonomial_sum_eq_prod_mul_prod {r c : ℕ} (v : Fin r ⊕ Fin c → Ω) (e : Fin r ⊕ Fin c → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial v e = (∏ j, v (Sum.inl j) ^ e (Sum.inl j)) * ∏ l, v (Sum.inr l) ^ e (Sum.inr l) := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, Fintype.prod_sum_type]

theorem laurentMonomial_algebraMap_mul {ι : Type} [Fintype ι] (c : ι → k) (X : ι → Ω) (α : ι → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun j => algebraMap k Ω (c j) * X j) α = algebraMap k Ω (∏ j, c j ^ α j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial X α := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, mul_zpow, Finset.prod_mul_distrib, map_prod, map_zpow₀]

structure MonomialBasisChange (k : Type u) [Field k] [Algebra k Ω] (w : Valuation Ω ℝ≥0) {r₀ jT : ℕ} (x : Fin r₀ → Ω)
    (T : Fin jT → Ω) where
  r' : ℕ
  c' : ℕ
  b : Module.Basis (Fin r' ⊕ Fin c') ℤ (Fin r₀ ⊕ Fin jT → ℤ)
  hrc : r' + c' = r₀ + jT
  sc : Fin r' → k
  sz : Fin c' → k
  π' : k
  ϖ : k
  hsc : ∀ j, sc j ≠ 0
  hsz : ∀ l, sz l ≠ 0
  hπ' : π' ≠ 0
  hϖ : ϖ ≠ 0
  hϖ1 : w (algebraMap k Ω ϖ) < 1
  valuesMulIndependent : Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k w (fun j => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j)))
  hlt : ∀ j, w (algebraMap k Ω (sc j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j))) < 1
  heq1 : ∀ l, w (algebraMap k Ω (sz l) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inr l))) = 1
  hπlt : w (algebraMap k Ω π') < ∏ j, w (algebraMap k Ω (sc j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j)))
  hker : ∀ a, (∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a) = w (algebraMap k Ω γ)) → ∀ j, b.repr a (Sum.inl j) = 0
  hmon : ∀ a, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun o => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b o)) (b.repr a)

namespace MonomialBasisChange
variable {w : Valuation Ω ℝ≥0} {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k w x T)

noncomputable def unitVar (l : Fin D.c') : Ω := algebraMap k Ω (D.sz l) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))
noncomputable def boundaryVar (j : Fin D.r') : Ω := algebraMap k Ω (D.sc j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))
noncomputable def complementaryVar : Ω := algebraMap k Ω D.π' / ∏ j, D.boundaryVar j
noncomputable def boundaryExponents (a : Fin r₀ ⊕ Fin jT → ℤ) (j : Fin D.r') : ℤ := D.b.repr a (Sum.inl j)
noncomputable def unitExponents (a : Fin r₀ ⊕ Fin jT → ℤ) (l : Fin D.c') : ℤ := D.b.repr a (Sum.inr l)
noncomputable def monomialConstant (a : Fin r₀ ⊕ Fin jT → ℤ) : k :=
  (∏ j, D.sc j ^ D.boundaryExponents a j)⁻¹ * (∏ l, D.sz l ^ D.unitExponents a l)⁻¹
noncomputable def prodUnitVars : Ω := ∏ l, D.unitVar l

def IsUniformizerMultiple (γ : k) (a : Fin r₀ ⊕ Fin jT → ℤ) : Prop :=
  ∃ g ∈ Desingularization.SemistableReduction.TerminalPresentations.ChartDescent.modelSubalgebra (k := k) w D.complementaryVar D.boundaryVar, algebraMap k Ω (γ * D.monomialConstant a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.boundaryVar (D.boundaryExponents a) = algebraMap k Ω D.ϖ * g

theorem monomialConstant_ne_zero (a : Fin r₀ ⊕ Fin jT → ℤ) : D.monomialConstant a ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (D.hsc j)))
    (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (D.hsz l)))

theorem valuation_unitVar (l) : w (D.unitVar l) = 1 := D.heq1 l
theorem valuation_boundaryVar_apply_lt_one (j) : w (D.boundaryVar j) < 1 := D.hlt j

theorem unitVar_ne_zero (l) : D.unitVar l ≠ 0 := fun h => by have := D.valuation_unitVar l; rw [h, map_zero] at this; exact zero_ne_one this

theorem valuation_prodUnitVars : w D.prodUnitVars = 1 := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.prodUnitVars, map_prod]; exact Finset.prod_eq_one fun l _ => D.valuation_unitVar l

theorem prodUnitVars_ne_zero : D.prodUnitVars ≠ 0 := fun h => by have := D.valuation_prodUnitVars; rw [h, map_zero] at this; exact zero_ne_one this

theorem valuation_laurentMonomial_unitVar (β : Fin D.c' → ℤ) : w (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar β) = 1 := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, map_prod]; exact Finset.prod_eq_one fun l _ => by rw [map_zpow₀, D.valuation_unitVar l, one_zpow]

theorem valuesMulIndependent_boundaryVar : Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k w D.boundaryVar := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.valuesMulIndependent_algebraMap_mul D.valuesMulIndependent D.hsc

theorem boundaryVar_ne_zero (j) : D.boundaryVar j ≠ 0 := D.valuesMulIndependent_boundaryVar.1 j

theorem prod_boundaryVar_ne_zero : ∏ j, D.boundaryVar j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => D.boundaryVar_ne_zero j

theorem complementaryVar_mul_prod_boundaryVar : D.complementaryVar * ∏ j, D.boundaryVar j = algebraMap k Ω D.π' := div_mul_cancel₀ _ D.prod_boundaryVar_ne_zero

theorem valuation_complementaryVar_lt_one : w D.complementaryVar < 1 := by
  have hP : 0 < w (∏ j, D.boundaryVar j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 D.prod_boundaryVar_ne_zero)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.complementaryVar, map_div₀, div_lt_one hP, map_prod]
  exact D.hπlt

theorem valuation_refinedPi_lt_one : w (algebraMap k Ω D.π') < 1 :=
  D.hπlt.trans_le (Finset.prod_le_one₀ (fun _ _ => zero_le) fun j _ => (D.hlt j).le)

theorem laurentMonomial_eq (a : Fin r₀ ⊕ Fin jT → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a = algebraMap k Ω (D.monomialConstant a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.boundaryVar (D.boundaryExponents a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a) := by
  have h1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.boundaryVar (D.boundaryExponents a) = algebraMap k Ω (∏ j, D.sc j ^ D.boundaryExponents a j) *
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun j => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))) (D.boundaryExponents a) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_algebraMap_mul _ _ _
  have h2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.unitVar (D.unitExponents a) = algebraMap k Ω (∏ l, D.sz l ^ D.unitExponents a l) *
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun l => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))) (D.unitExponents a) := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_algebraMap_mul _ _ _
  have hA : algebraMap k Ω (∏ j, D.sc j ^ D.boundaryExponents a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (D.hsc j))
  have hB : algebraMap k Ω (∏ l, D.sz l ^ D.unitExponents a l) ≠ 0 :=
    (_root_.map_ne_zero _).2 (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (D.hsz l))
  have h3 : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun j => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inl j))) (D.boundaryExponents a) *
      Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun l => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (D.b (Sum.inr l))) (D.unitExponents a) := by
    rw [D.hmon a, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.laurentMonomial_sum_eq_prod_mul_prod]; rfl
  rw [h1, h2, h3, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.monomialConstant, map_mul, map_inv₀, map_inv₀]
  field_simp

theorem valuation_boundaryExponents_monomial_eq (γ : k) (a : Fin r₀ ⊕ Fin jT → ℤ) :
    w (algebraMap k Ω (γ * D.monomialConstant a) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial D.boundaryVar (D.boundaryExponents a)) = w (algebraMap k Ω γ * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a) := by
  rw [D.laurentMonomial_eq a]
  simp only [map_mul, D.valuation_laurentMonomial_unitVar, mul_one, mul_assoc]

theorem boundaryExponents_eq_zero {a : Fin r₀ ⊕ Fin jT → ℤ} (h : ∃ γ : k, γ ≠ 0 ∧ w (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a) = w (algebraMap k Ω γ)) :
    D.boundaryExponents a = 0 := funext fun j => D.hker a h j

theorem laurentMonomial_mem {L : IntermediateField k Ω} (hL : ∀ o, Sum.elim x T o ∈ L) (a : Fin r₀ ⊕ Fin jT → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) a ∈ L := prod_mem fun o _ => zpow_mem (hL o) _

theorem unitVar_mem {L : IntermediateField k Ω} (hL : ∀ o, Sum.elim x T o ∈ L) (l) : D.unitVar l ∈ L :=
  mul_mem (L.algebraMap_mem _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.laurentMonomial_mem hL _)

theorem boundaryVar_mem {L : IntermediateField k Ω} (hL : ∀ o, Sum.elim x T o ∈ L) (j) : D.boundaryVar j ∈ L :=
  mul_mem (L.algebraMap_mem _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.laurentMonomial_mem hL _)

end MonomialBasisChange

theorem exists_monomialBasisChange_isUniformizerMultiple {w : Valuation Ω ℝ≥0} (hg : _) {r₀ jT : ℕ}
    (x : (Fin r₀ → Ω : (fun (_ : True) => Type u) (by
      first
      | exact (fun _ => trivial) (fun (a b : ℝ≥0) (ha : 0 < a) (hab : a < b) =>
          (Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo hg ha hab : ∃ c : k, c ≠ 0 ∧ a < w (algebraMap k Ω c) ∧ w (algebraMap k Ω c) < b))
      | exact (fun _ => trivial) (fun (a b : ℝ≥0) (ha : 0 < a) (hab : a < b) =>
          (_root_.Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo hg ha hab : ∃ c : k, c ≠ 0 ∧ a < (w.comap (algebraMap k Ω)) c ∧
            (w.comap (algebraMap k Ω)) c < b))
      | exact (fun _ => trivial) (fun (a b : ℝ≥0) (ha : 0 < a) (hab : a < b) =>
          _root_.Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo (k := k) (w := w) hg ha hab)
      | exact (fun _ => trivial) (fun (a b : ℝ≥0) (ha : 0 < a) (hab : a < b) =>
          _root_.Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo (v := w.comap (algebraMap k Ω)) hg ha hab))))
    (T : Fin jT → Ω) (hu : ∀ o, Sum.elim x T o ≠ 0) (Λ : Finset (k × (Fin r₀ ⊕ Fin jT → ℤ)))
    (hΛ : ∀ m ∈ Λ, m.1 ≠ 0 ∧ w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) m.2) < 1) :
    ∃ D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k w x T, ∀ m ∈ Λ, D.IsUniformizerMultiple m.1 m.2 := by
  classical
  obtain ⟨r', c', b, hrc, hind, hone, hker, hfac⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.perronMultiplicative_of_isAdmissibleBase (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.perronWithKernel_of_existsPositiveBasis Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.existsPositiveBasis) (Or.inr hg) (Fin r₀ ⊕ Fin jT) (Sum.elim x T) hu
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hrc
  have hM : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) m.2) < s := fun m hm => by
    obtain ⟨t, h1, h2⟩ := exists_between (hΛ m hm).2
    exact ⟨t, h2, fun s hs => h1.trans_le hs⟩
  obtain ⟨t1, ht1, ht1', hΛt⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.exists_lt_one_forall_mem_finset Λ hM (1 / 2) (by norm_num)
  have ht1pos : 0 < t1 := lt_of_lt_of_le (by norm_num) ht1
  obtain ⟨ϖ, hϖ, hϖ1, hϖ2⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo hg ht1pos ht1'
  have hM2 : ∀ m ∈ Λ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s →
      w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) m.2) <
        w (algebraMap k Ω ϖ) * s ^ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.shiftedMonomialDegree (fun j => b.repr m.2 (Sum.inl j)) := by
    intro m hm
    have hϖ0 : 0 < w (algebraMap k Ω ϖ) := ht1pos.trans hϖ1
    have hc : w (algebraMap k Ω m.1 * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) m.2) / w (algebraMap k Ω ϖ) < 1 :=
      (div_lt_one hϖ0).2 ((hΛt t1 le_rfl m hm).trans hϖ1)
    obtain ⟨t, htl, htc⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.exists_lt_one_lt_pow hc (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.shiftedMonomialDegree (fun j => b.repr m.2 (Sum.inl j)))
    refine ⟨t, htl, fun s hs => ?_⟩
    have h1 := (div_lt_iff₀ hϖ0).1 (htc.trans_le (pow_le_pow_left₀ zero_le hs _))
    exact h1.trans_eq (mul_comm _ _)
  obtain ⟨s0, hs0, hs0', hΛs⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement.exists_lt_one_forall_mem_finset Λ hM2 (1 / 2) (by norm_num)
  have hs0pos : 0 < s0 := lt_of_lt_of_le (by norm_num) hs0
  have hX0 : ∀ v, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) v ≠ 0 := fun v => Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial_ne_zero hu _
  have hXw : ∀ v, 0 < w (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) v) := fun v => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hX0 v))
  have hsc : ∀ j : Fin r', ∃ c : k, c ≠ 0 ∧ s0 < w (algebraMap k Ω c * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j))) ∧
      w (algebraMap k Ω c * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j))) < 1 := by
    intro j
    obtain ⟨c, hc, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo hg (div_pos hs0pos (hXw (b (Sum.inl j))))
      ((div_lt_div_iff_of_pos_right (hXw (b (Sum.inl j)))).2 hs0')
    refine ⟨c, hc, ?_, ?_⟩
    · rw [map_mul]; exact (div_lt_iff₀ (hXw _)).1 h1
    · rw [map_mul]; exact (lt_div_iff₀ (hXw _)).1 h2
  choose sc hsc0 hsc1 hsc2 using hsc
  have hsz : ∀ l : Fin c', ∃ c : k, c ≠ 0 ∧ w (algebraMap k Ω c * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inr l))) = 1 := by
    intro l
    obtain ⟨γ, hγ, h⟩ := hone l
    refine ⟨γ⁻¹, inv_ne_zero hγ, ?_⟩
    rw [map_mul, h, map_inv₀, map_inv₀]
    exact inv_mul_cancel₀ ((Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 hγ))
  choose sz hsz0 hsz1 using hsz
  have hP0 : 0 < ∏ j, w (algebraMap k Ω (sc j) * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (Sum.elim x T) (b (Sum.inl j))) :=
    Finset.prod_pos fun j _ => hs0pos.trans (hsc1 j)
  obtain ⟨π', hπ', hπ1, hπ2⟩ := Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_valuation_algebraMap_mem_Ioo hg (mul_pos hs0pos hP0) (mul_lt_of_lt_one_left hP0 hs0')
  let D : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange k w x T := ⟨r', c', b, hrc, sc, sz, π', ϖ, hsc0, hsz0, hπ', hϖ, hϖ2, hind, hsc2, hsz1, hπ2, hker, hfac⟩
  refine ⟨D, fun m hm => ?_⟩
  have hx0w1 : s0 ≤ w D.complementaryVar := by
    have hP : 0 < w (∏ j, D.boundaryVar j) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 D.prod_boundaryVar_ne_zero)
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.MonomialBasisChange.complementaryVar, map_div₀, le_div_iff₀ hP, map_prod]
    exact hπ1.le
  refine Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.LaurentMonomialValuation.exists_mem_modelSubalgebra_of_valuation_lt D.boundaryVar_ne_zero hπ' D.complementaryVar_mul_prod_boundaryVar hx0w1 (fun i => (hsc1 i).le) hϖ _ ?_
  rw [D.valuation_boundaryExponents_monomial_eq]
  exact hΛs s0 le_rfl _ hm

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement
