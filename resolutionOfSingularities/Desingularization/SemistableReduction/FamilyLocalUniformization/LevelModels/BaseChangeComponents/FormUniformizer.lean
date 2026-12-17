import Desingularization.SemistableReduction.LevelModels.BaseChangeComponents.ValuationCenters
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedValuation
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenter
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LinearDisjointSymm
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BaseChangeLocalization
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FreeBasisExtension
open scoped NNReal

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter

open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

universe u

noncomputable def rpowValuation {F : Type u} [Field F] {v : F → ℝ} (hv : Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) {t : ℝ} (ht : 0 < t) : Valuation F ℝ≥0 where
  toFun x := ⟨v x ^ t, Real.rpow_nonneg (hv.nonneg x) t⟩
  map_zero' := by
    apply NNReal.eq
    show v 0 ^ t = 0
    rw [(hv.zero 0).2 rfl, Real.zero_rpow ht.ne']
  map_one' := by
    apply NNReal.eq
    show v 1 ^ t = 1
    rw [hv.one, Real.one_rpow]
  map_mul' x y := by
    apply NNReal.eq
    show v (x * y) ^ t = v x ^ t * v y ^ t
    rw [hv.mul, Real.mul_rpow (hv.nonneg x) (hv.nonneg y)]
  map_add_le_max' x y := by
    rcases le_total (v x) (v y) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1
        (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_right h).le) ht.le))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1
        (Real.rpow_le_rpow (hv.nonneg _) ((hv.add x y).trans (max_eq_left h).le) ht.le))

theorem rpowValuation_apply {F : Type u} [Field F] {v : F → ℝ} (hv : Desingularization.SemistableReduction.SchemeModels.ValuationCenters.IsRealValuation v) {t : ℝ} (ht : 0 < t) (x : F) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation hv ht x : ℝ≥0) : ℝ) = v x ^ t := rfl

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem exists_eq_uniformizer_pow_mul_unit_of_lt_pow (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ∀ (N : ℕ) (x : g.Eb), x ∈ L.E → g.vE x ≤ 1 → g.vE (L.ϖ ^ N) < g.vE x →
    ∃ (n : ℕ) (u : g.Eb), u ∈ L.E ∧ g.vE u = 1 ∧ x = L.ϖ ^ n * u := by
  intro N
  induction N with
  | zero =>
    intro x _ h1 h2
    rw [pow_zero, map_one] at h2
    exact absurd h1 (not_le.2 h2)
  | succ N ih =>
    intro x hx h1 h2
    rcases h1.lt_or_eq with h | h
    · obtain ⟨y, hy, hy1, rfl⟩ := L.unif x hx h
      have h3 : g.vE (L.ϖ ^ N) < g.vE y := by
        rw [pow_succ', map_mul, map_mul] at h2
        exact lt_of_mul_lt_mul_left h2 zero_le
      obtain ⟨n, u, hu, hu1, rfl⟩ := ih y hy hy1 h3
      exact ⟨n + 1, u, hu, hu1, by rw [pow_succ']; ring⟩
    · exact ⟨0, x, hx, h, by simp⟩

theorem exists_eq_uniformizer_pow_mul_unit (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) {x : g.Eb} (hx : x ∈ L.E) (h1 : g.vE x ≤ 1) (h0 : x ≠ 0) :
    ∃ (n : ℕ) (u : g.Eb), u ∈ L.E ∧ g.vE u = 1 ∧ x = L.ϖ ^ n * u := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one ((Valuation.pos_iff _).2 h0) L.lt
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.exists_eq_uniformizer_pow_mul_unit_of_lt_pow L N x hx h1 (by rw [map_pow]; exact hN)

variable {K : Type u} [Field K] [Algebra g.Eb K]

theorem algebraMap_mem_of_valuation_le_one (R : Subalgebra g.vE.integer K) {c : g.Eb} (hc : g.vE c ≤ 1) : algebraMap g.Eb K c ∈ R :=
  R.algebraMap_mem (⟨c, hc⟩ : g.vE.integer)

theorem embedding_formUniformizer (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.incl L.formUniformizer = algebraMap g.Eb K L.ϖ := (L.base L.ϖ L.mem).choose_spec

theorem formUniformizer_ne_zero (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) : L.formUniformizer ≠ 0 := fun h => by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.embedding_formUniformizer L
  rw [h, map_zero] at this
  exact L.ne ((map_eq_zero (algebraMap g.Eb K)).1 this.symm)

theorem formUniformizer_mem_nonUnits (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hR : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
  have hm : L.formUniformizer ∈ L.comapSubalgebra R := by
    show L.incl L.formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.algebraMap_mem_of_valuation_le_one R L.lt.le
  refine ⟨hm, fun hu => hR.2 ?_⟩
  have hinv : (algebraMap g.Eb K L.ϖ)⁻¹ ∈ R := by
    have : L.incl (L.formUniformizer)⁻¹ ∈ R := hu.2.2
    rwa [map_inv₀, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.embedding_formUniformizer] at this
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one ((Valuation.pos_iff _).2 g.π_ne) L.lt
  have he : g.vE (L.ϖ ^ N / g.π) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hN.le zero_le
  refine ⟨hR.1, (map_ne_zero _).2 g.π_ne, ?_⟩
  have h1 : (algebraMap g.Eb K g.π)⁻¹ = algebraMap g.Eb K (L.ϖ ^ N / g.π) * ((algebraMap g.Eb K L.ϖ)⁻¹) ^ N := by
    have hϖ : algebraMap g.Eb K L.ϖ ≠ 0 := (map_ne_zero _).2 L.ne
    have hπ : algebraMap g.Eb K g.π ≠ 0 := (map_ne_zero _).2 g.π_ne
    rw [map_div₀, map_pow, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (pow_ne_zero N hϖ), one_div]
  rw [h1]
  exact R.mul_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.algebraMap_mem_of_valuation_le_one R he) (R.pow_mem hinv N)

theorem valuation_eq_of_embedding_eq_algebraMap (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (v' : Valuation L.formField ℝ≥0) (hp : v' L.formUniformizer = g.vE L.ϖ)
    (hU : ∀ y, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) y → v' y = 1) (y : L.formField) (x : g.Eb) (hx : x ∈ L.E)
    (hy : L.incl y = algebraMap g.Eb K x) : v' y = g.vE x := by
  have key : ∀ (y : L.formField) (x : g.Eb), x ∈ L.E → L.incl y = algebraMap g.Eb K x → g.vE x ≤ 1 → x ≠ 0 → v' y = g.vE x := by
    intro y x hx hy h1 h0
    obtain ⟨n, u, hu, hu1, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.exists_eq_uniformizer_pow_mul_unit L.toDiscretelyValuedSubfield hx h1 h0
    obtain ⟨yu, hyu⟩ := L.base u hu
    have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
    have hyu0 : yu ≠ 0 := fun h => by
      rw [h, map_zero] at hyu
      exact hu0 ((map_eq_zero (algebraMap g.Eb K)).1 hyu.symm)
    have e : y = L.formUniformizer ^ n * yu := L.incl.injective (by
      rw [hy, map_mul, map_pow, map_mul, map_pow, Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.embedding_formUniformizer, hyu])
    have hUy : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) yu := by
      refine ⟨?_, hyu0, ?_⟩
      · show L.incl yu ∈ R
        rw [hyu]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.algebraMap_mem_of_valuation_le_one R hu1.le
      · show L.incl yu⁻¹ ∈ R
        rw [map_inv₀, hyu, ← map_inv₀]
        exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.algebraMap_mem_of_valuation_le_one R (by rw [map_inv₀, hu1, inv_one])
    rw [e, map_mul, map_pow, hp, hU yu hUy, map_mul, map_pow, hu1]
  by_cases h0 : x = 0
  · subst h0
    rw [map_zero] at hy
    rw [(map_eq_zero L.incl).1 hy, map_zero, map_zero]
  rcases le_total (g.vE x) 1 with h1 | h1
  · exact key y x hx hy h1 h0
  · have := key y⁻¹ x⁻¹ (inv_mem hx) (by rw [map_inv₀, hy, map_inv₀]) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1)
      (inv_ne_zero h0)
    rw [map_inv₀, map_inv₀] at this
    exact inv_injective this

theorem le_one_and_lt_one_iff_on_baseChangeLocalization (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (S : Subalgebra kk L.formField) (hmax : (L.extendedMaximalIdeal S).IsMaximal) (w : Valuation K ℝ≥0)
    (hw : ∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) (hS : ∀ y ∈ S, w (L.incl y) ≤ 1)
    (hN : ∀ y ∈ Desingularization.LogRegularModels.nonUnits S, w (L.incl y) < 1) :
    ∀ x ∈ L.baseChangeLocalization S, w x ≤ 1 ∧ (w x < 1 ↔ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) x) := by
  have hA1 : ∀ x ∈ L.baseChangeSubalgebra S, w x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact hS y hy
    | algebraMap c => exact (hw (c : g.Eb)).le.trans c.2
    | add x y _ _ a b => exact (w.map_add x y).trans (max_le a b)
    | mul x y _ _ a b => rw [map_mul]; exact mul_le_one' a b
  let P : Ideal (L.baseChangeSubalgebra S) :=
    { carrier := {x | w (x : K) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add (a : K) b) (max_lt ha hb)
      zero_mem' := by show w ((0 : L.baseChangeSubalgebra S) : K) < 1; simp
      smul_mem' := fun c x hx => by
        show w ((c * x : L.baseChangeSubalgebra S) : K) < 1
        rw [Subalgebra.coe_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hA1 c c.2)) hx }
  have hmemP : ∀ x : L.baseChangeSubalgebra S, x ∈ P ↔ w (x : K) < 1 := fun _ => Iff.rfl
  have hle : L.extendedMaximalIdeal S ≤ P := by
    refine Ideal.span_le.2 ?_
    rintro x (⟨y, hy, e⟩ | ⟨c, hc, e⟩)
    · show w (x : K) < 1
      rw [← e]; exact hN y hy
    · show w (x : K) < 1
      rw [e, hw]; exact hc
  have hPt : P ≠ ⊤ := fun h => by
    have : (1 : L.baseChangeSubalgebra S) ∈ P := h ▸ Submodule.mem_top
    rw [hmemP] at this
    simp at this
  have hPe : L.extendedMaximalIdeal S = P := hmax.eq_of_le hPt hle
  have hp := hmax.isPrime
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_localizationAt_iff hp).1 hx
  have hwb : w (b : K) = 1 := le_antisymm (hA1 b b.2) (not_lt.1 fun h => hb (by rw [hPe, hmemP]; exact h))
  have hUb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (L.baseChangeLocalization S) (b : K) := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.isUnitIn_localizationAt hb
  have hwx : w ((a : K) / b) = w (a : K) := by rw [map_div₀, hwb, div_one]
  rw [hwx]
  refine ⟨hA1 a a.2, ?_⟩
  rw [← hmemP, ← hPe, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp]
  refine not_congr ⟨fun h => ?_, fun h => ?_⟩
  · rw [div_eq_mul_inv]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul h (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.inv hUb)
  · have := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsUnitIn.mul h hUb
    rwa [div_mul_cancel₀ _ hUb.2.1] at this

theorem exists_valuation_le_one_of_isVertical {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L W) {R : Subalgebra g.vE.integer K}
    (hR : R ∈ W) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) :
    ∃ w : Valuation K ℝ≥0, (∀ c : g.Eb, w (algebraMap g.Eb K c) = g.vE c) ∧
      ∀ x ∈ R, w x ≤ 1 ∧ (w x < 1 ↔ ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R x) := by
  obtain ⟨A', hA', hSA', -⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_chart_of_mem s.var (s.sub R hR)
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L.comapSubalgebra R) := ⟨A', hA', hSA'⟩
  have hloc := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint hpt).1
  have hpn : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.formUniformizer_mem_nonUnits L hV
  obtain ⟨v, hv, hvS⟩ := Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_realValuation_of_isPoint hpt hpn (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.formUniformizer_ne_zero L)
  have hp0 : 0 < v L.formUniformizer := (hv.nonneg _).lt_of_ne fun e => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.formUniformizer_ne_zero L ((hv.zero _).1 e.symm)
  have hp1 : v L.formUniformizer < 1 := (hvS _ hpn.1).2.2 hpn.2
  have hϖ0 : 0 < ((g.vE L.ϖ : ℝ≥0) : ℝ) := NNReal.coe_pos.2 ((Valuation.pos_iff _).2 L.ne)
  have hϖ1 : ((g.vE L.ϖ : ℝ≥0) : ℝ) < 1 := by exact_mod_cast L.lt
  have hlog : Real.log (v L.formUniformizer) < 0 := Real.log_neg hp0 hp1
  have ht : 0 < Real.log (g.vE L.ϖ) / Real.log (v L.formUniformizer) := div_pos_of_neg_of_neg (Real.log_neg hϖ0 hϖ1) hlog
  have hpw : v L.formUniformizer ^ (Real.log (g.vE L.ϖ) / Real.log (v L.formUniformizer)) = g.vE L.ϖ := by
    rw [Real.rpow_def_of_pos hp0, mul_div_cancel₀ _ hlog.ne, Real.exp_log hϖ0]
  let v' : Valuation L.formField ℝ≥0 := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation hv ht
  have hv'le : ∀ y ∈ L.comapSubalgebra R, v' y ≤ 1 := fun y hy => NNReal.coe_le_coe.1 (by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation_apply]; exact Real.rpow_le_one (hv.nonneg y) (hvS y hy).1 ht.le)
  have hv'lt : ∀ y ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), v' y < 1 := fun y hy => NNReal.coe_lt_coe.1 (by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation_apply]; exact Real.rpow_lt_one (hv.nonneg y) ((hvS y hy.1).2.2 hy.2) ht)
  have hv'U : ∀ y, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) y → v' y = 1 := fun y hy => NNReal.eq (by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation_apply, le_antisymm (hvS y hy.1).1 (not_lt.1 fun h => (hvS y hy.1).2.1 h hy), Real.one_rpow]; rfl)
  have hv'p : v' L.formUniformizer = g.vE L.ϖ := NNReal.eq (by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.rpowValuation_apply]; exact hpw)
  obtain ⟨w, hw, hwv⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rankOneValuationExtends kk g K L v' (fun y x hx hy => Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.valuation_eq_of_embedding_eq_algebraMap L R v' hv'p hv'U y x hx hy)
  have hOst : L.subfieldIntegers ⊆ (L.comapSubalgebra R : Set L.formField) := by
    rintro y ⟨x, -, hx1, hy⟩
    show L.incl y ∈ R
    rw [hy]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.algebraMap_mem_of_valuation_le_one R hx1
  have hadd : ∀ a ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), ∀ b ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R), a + b ∈ Desingularization.LogRegularModels.nonUnits (L.comapSubalgebra R) := by
    intro a ha b hb
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.Localizations.spanIn_nonUnits_eq hloc]
    exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  obtain ⟨hmax, -, -, -⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.extendedMaximalIdealIsMaximal_of_linearDisjointSymm _root_.Desingularization.SemistableReduction.LevelSubrings.existsFreeBasisStartingWithOne _root_.Desingularization.SemistableReduction.LevelSubrings.linearDisjoint_symm kk g K L (L.comapSubalgebra R) hOst hpn hadd
  have hRL : R = L.baseChangeLocalization (L.comapSubalgebra R) := s.lev R hR hV
  refine ⟨w, hw, ?_⟩
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter.le_one_and_lt_one_iff_on_baseChangeLocalization L (L.comapSubalgebra R) hmax w hw (fun y hy => by rw [hwv]; exact hv'le y hy)
    (fun y hy => by rw [hwv]; exact hv'lt y hy)
  rwa [← hRL] at this

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ValuationCenter
