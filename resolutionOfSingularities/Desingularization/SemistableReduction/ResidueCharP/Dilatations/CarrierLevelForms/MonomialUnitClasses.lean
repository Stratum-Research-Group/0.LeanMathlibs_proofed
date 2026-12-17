import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UniformizerFormFactorization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdmissibleMonomialData
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.GordanLemma
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
open scoped NNReal
universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

section
variable (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField)

open Classical in
def constUnit (c : L.E) : L.FormFieldˣ := if h : c = 0 then 1 else Units.mk0 (algebraMap L.E L.FormField c) ((map_ne_zero _).2 h)

theorem coe_constUnit {c : L.E} (hc : c ≠ 0) : ((constUnit L c : L.FormFieldˣ) : L.FormField) = algebraMap L.E L.FormField c := by
  simp [constUnit, hc]

theorem unitClass_constUnit_mul {a b : L.E} (ha : a ≠ 0) (hb : b ≠ 0) :
    unitClass ξ (constUnit L (a * b)) = unitClass ξ (constUnit L a) + unitClass ξ (constUnit L b) := by
  rw [← unitClass_mul]; congr 1; ext
  rw [Units.val_mul, coe_constUnit L (mul_ne_zero ha hb), coe_constUnit L ha, coe_constUnit L hb, map_mul]

theorem unitClass_constUnit_pow {a : L.E} (ha : a ≠ 0) (n : ℕ) :
    unitClass ξ (constUnit L (a ^ n)) = n • unitClass ξ (constUnit L a) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_smul, show constUnit L (1 : L.E) = 1 from by ext; rw [coe_constUnit L one_ne_zero, map_one, Units.val_one]]
    exact unitClass_one ξ
  | succ n ih => rw [pow_succ, unitClass_constUnit_mul L ξ (pow_ne_zero _ ha) ha, ih, succ_nsmul]

theorem unitClass_constUnit_prod {ι : Type*} (s : Finset ι) (f : ι → L.E) (hf : ∀ i ∈ s, f i ≠ 0) :
    unitClass ξ (constUnit L (∏ i ∈ s, f i)) = ∑ i ∈ s, unitClass ξ (constUnit L (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, show constUnit L (1 : L.E) = 1 from by ext; rw [coe_constUnit L one_ne_zero, map_one, Units.val_one]]
    exact unitClass_one ξ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      unitClass_constUnit_mul L ξ (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.2 fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

theorem exists_unitClass_constUnit_eq_zsmul (hpi0 : L.uniformizerForm ≠ 0) (c : L.E) (hc : c ≠ 0) :
    ∃ n : ℤ, L.valuation c = L.valuation L.subfieldUniformizer ^ n ∧ unitClass ξ (constUnit L c) = n • unitClass ξ (Units.mk0 L.uniformizerForm hpi0) := by
  obtain ⟨n, hn⟩ := BlowupCharts.ScaledExponents.exists_valuation_eq_uniformizer_zpow L.toDiscreteSubfieldOver c hc
  refine ⟨n, hn, ?_⟩
  have hpiE : L.subfieldUniformizer ≠ 0 := fun h => hpi0 (by simp [FunctionFieldFormOver.uniformizerForm, h])
  have hvpi : L.valuation L.subfieldUniformizer ≠ 0 := (map_ne_zero _).2 hpiE
  set w : L.E := c * L.subfieldUniformizer ^ (-n) with hw
  have hvw : L.valuation w = 1 := by
    rw [hw, map_mul, map_zpow₀, hn, ← zpow_add₀ hvpi, add_neg_cancel, zpow_zero]
  have hw0 : w ≠ 0 := mul_ne_zero hc (zpow_ne_zero _ hpiE)
  have hwU : IsUnitIn ξ (algebraMap L.E L.FormField w) := by
    refine ⟨ξ.algebraMap_mem (⟨w, hvw.le⟩ : L.valuation.integer), (map_ne_zero _).2 hw0, ?_⟩
    rw [← map_inv₀]
    exact ξ.algebraMap_mem (⟨w⁻¹, (Valuation.mem_integer_iff _ _).2 (by rw [map_inv₀, hvw, inv_one])⟩ : L.valuation.integer)
  have hcw : c = L.subfieldUniformizer ^ n * w := by
    rw [hw, mul_comm c, ← mul_assoc, ← zpow_add₀ hpiE, add_neg_cancel, zpow_zero, one_mul]
  have hunit : constUnit L c = Units.mk0 L.uniformizerForm hpi0 ^ n * Units.mk0 (algebraMap L.E L.FormField w) ((map_ne_zero _).2 hw0) := by
    ext
    rw [coe_constUnit L hc, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0, hcw, map_mul, map_zpow₀]
    rfl
  rw [hunit, unitClass_mul, unitClass_zpow, (unitClass_eq_zero_iff ξ (Units.mk0 (algebraMap L.E L.FormField w) ((map_ne_zero _).2 hw0))).2 hwU, add_zero]

def termUnit {r : ℕ} (e : Fin r → L.FormFieldˣ) (q : L.E × (Fin r → ℤ)) : L.FormFieldˣ := constUnit L q.1 * ∏ i, e i ^ q.2 i

theorem coe_termUnit {r : ℕ} (e : Fin r → L.FormFieldˣ) {q : L.E × (Fin r → ℤ)} (hq : q.1 ≠ 0) :
    ((termUnit L e q : L.FormFieldˣ) : L.FormField) = monomialTerm e q := by
  rw [termUnit, Units.val_mul, coe_constUnit L hq]; rfl

theorem unitClass_termUnit {r : ℕ} (e : Fin r → L.FormFieldˣ) (q : L.E × (Fin r → ℤ)) :
    unitClass ξ (termUnit L e q) = unitClass ξ (constUnit L q.1) + ∑ i, q.2 i • unitClass ξ (e i) := by
  rw [termUnit, unitClass_mul, unitClass_prod]
  simp only [unitClass_zpow]

theorem nonneg_of_unitClass_eq_zsmul (hv : L.uniformizerForm ∈ nonunitsIn ξ) (hpi0 : L.uniformizerForm ≠ 0) (x : L.FormFieldˣ) (hx : (x : L.FormField) ∈ ξ) (n : ℤ)
    (h : unitClass ξ x = n • unitClass ξ (Units.mk0 L.uniformizerForm hpi0)) : 0 ≤ n := by
  by_contra hneg
  push Not at hneg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n).toNat - 1, by omega⟩
  have h0 : unitClass ξ (x * Units.mk0 L.uniformizerForm hpi0 ^ (k + 1)) = 0 := by
    rw [unitClass_mul, ← zpow_natCast, unitClass_zpow, h, hk, ← add_smul]; simp
  rw [unitClass_eq_zero_iff, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0] at h0
  apply hv.2
  refine ⟨hv.1, hpi0, ?_⟩
  have : L.uniformizerForm⁻¹ = (x : L.FormField) * L.uniformizerForm ^ k * ((x : L.FormField) * L.uniformizerForm ^ (k + 1))⁻¹ := by
    have hx0 : (x : L.FormField) ≠ 0 := Units.ne_zero _
    field_simp
    ring
  rw [this]
  exact ξ.mul_mem (ξ.mul_mem hx (ξ.pow_mem hv.1 _)) h0.2.2

theorem monomialTerm_inv_neg_mul_self {r : ℕ} (e : Fin r → L.FormFieldˣ) (c : L.E) (hc : c ≠ 0) (a : Fin r → ℤ) :
    monomialTerm e (c⁻¹, -a) * monomialTerm e (c, a) = 1 := by
  show algebraMap L.E L.FormField c⁻¹ * ((∏ i, e i ^ (-a) i : L.FormFieldˣ) : L.FormField) * (algebraMap L.E L.FormField c * ((∏ i, e i ^ a i : L.FormFieldˣ) : L.FormField)) = 1
  have h1 : ((∏ i, e i ^ (-a) i : L.FormFieldˣ) : L.FormField) * ((∏ i, e i ^ a i : L.FormFieldˣ) : L.FormField) = 1 := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp [zpow_neg]
  have h2 : algebraMap L.E L.FormField c⁻¹ * algebraMap L.E L.FormField c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  calc _ = (algebraMap L.E L.FormField c⁻¹ * algebraMap L.E L.FormField c) *
        (((∏ i, e i ^ (-a) i : L.FormFieldˣ) : L.FormField) * ((∏ i, e i ^ a i : L.FormFieldˣ) : L.FormField)) := by ring
    _ = 1 := by rw [h1, h2, one_mul]
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
