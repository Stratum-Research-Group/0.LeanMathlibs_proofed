import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalPointConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DominatingGeneratorMonomials
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ValuationOfMonomialProducts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.TranscendenceDegreeBound
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents

section
variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Field K] [Algebra k K] {R : Subalgebra vk.integer K}

theorem isUnitIn_one : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_inv {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

variable {n : ℕ} (e : Fin n → Kˣ)

theorem monomialTerm_mul (c c' : k) (a a' : Fin n → ℤ) :
    monomialTerm e (c * c', a + a') = monomialTerm e (c, a) * monomialTerm e (c', a') := by
  simp only [monomialTerm, map_mul, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring

theorem monomialTerm_inv (c : k) (a : Fin n → ℤ) : monomialTerm e (c⁻¹, -a) = (monomialTerm e (c, a))⁻¹ := by
  simp only [monomialTerm, map_inv₀, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib,
    Units.val_inv_eq_inv_val, mul_inv]

theorem monomialTerm_const (c : k) : monomialTerm e (c, (0 : Fin n → ℤ)) = algebraMap k K c := by simp [monomialTerm]

theorem monomialTerm_one : monomialTerm e ((1 : k), (0 : Fin n → ℤ)) = 1 := by simp [monomialTerm]

theorem monomialTerm_eq_algebraMap_div_mul (c c' : k) (hc' : c' ≠ 0) (a : Fin n → ℤ) :
    monomialTerm e (c, a) = algebraMap k K (c / c') * monomialTerm e (c', a) := by
  have : (c, a) = ((c / c') * c', (0 : Fin n → ℤ) + a) := by
    rw [div_mul_cancel₀ _ hc', zero_add]
  rw [this, monomialTerm_mul, monomialTerm_const]

def unitExponents (R : Subalgebra vk.integer K) (e : Fin n → Kˣ) : AddSubgroup (Fin n → ℤ) where
  carrier := {a | ∃ c : k, IsUnitIn R (monomialTerm e (c, a))}
  zero_mem' := ⟨1, by rw [monomialTerm_one]; exact isUnitIn_one⟩
  add_mem' := fun ⟨c, h⟩ ⟨c', h'⟩ => ⟨c * c', by rw [monomialTerm_mul]; exact isUnitIn_mul h h'⟩
  neg_mem' := fun ⟨c, h⟩ => ⟨c⁻¹, by rw [monomialTerm_inv]; exact isUnitIn_inv h⟩

def unitRelationGraph (R : Subalgebra vk.integer K) (e : Fin n → Kˣ) {r : ℕ} (p : K) (γ : Fin r → K) (hp : p ≠ 0) (hγ : ∀ i, γ i ≠ 0) :
    AddSubgroup ((ℤ × (Fin r → ℤ)) × (Fin n → ℤ)) where
  carrier := {x | ∃ (c : k) (u : K), IsUnitIn R u ∧ Dilatation.laurentMonomial p γ x.1 = u * monomialTerm e (c, x.2)}
  zero_mem' := ⟨1, 1, isUnitIn_one, by rw [Prod.fst_zero, Prod.snd_zero, Dilatation.laurentMonomial_zero, monomialTerm_one, mul_one]⟩
  add_mem' := fun {x y} ⟨c, u, hu, h⟩ ⟨c', u', hu', h'⟩ => ⟨c * c', u * u', isUnitIn_mul hu hu', by
    rw [Prod.fst_add, Prod.snd_add, Dilatation.laurentMonomial_add hp hγ, h, h', monomialTerm_mul]; ring⟩
  neg_mem' := fun {x} ⟨c, u, hu, h⟩ => ⟨c⁻¹, u⁻¹, isUnitIn_inv hu, by
    have h1 := Dilatation.laurentMonomial_zsmul (p := p) (γ := γ) (-1) x.1
    rw [neg_one_zsmul, zpow_neg_one] at h1
    rw [Prod.fst_neg, Prod.snd_neg, h1, h, monomialTerm_inv, mul_inv]⟩
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField}

theorem isUnitIn_algebraMap_of_valuation_eq_one {w : L.E} (h : g.vE (w : g.Eb) = 1) : IsUnitIn ξ (algebraMap L.E L.FormField w) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at h
  refine ⟨ξ.algebraMap_mem ⟨w, h.le⟩, (map_ne_zero _).2 hw0, ?_⟩
  rw [← map_inv₀]
  refine ξ.algebraMap_mem ⟨w⁻¹, ?_⟩
  show g.vE ((w⁻¹ : L.E) : g.Eb) ≤ 1
  rw [Subfield.coe_inv, map_inv₀, h, inv_one]

theorem exists_zpow_uniformizer_mul_isUnitIn (d : L.E) (hd : d ≠ 0) : ∃ N : ℤ, IsUnitIn ξ (L.uniformizerForm ^ N * algebraMap L.E L.FormField d) := by
  obtain ⟨N, hN⟩ := exists_valuation_subfield_eq_uniformizer_zpow L.toDiscreteSubfieldOver d hd
  refine ⟨-N, ?_⟩
  have h1 : L.uniformizerForm ^ (-N) * algebraMap L.E L.FormField d = algebraMap L.E L.FormField (L.subfieldUniformizer ^ (-N) * d) := by
    rw [map_mul, map_zpow₀]; rfl
  rw [h1]
  apply isUnitIn_algebraMap_of_valuation_eq_one
  have h0 : g.vE L.ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 L.ne
  have h2 : ((L.subfieldUniformizer ^ (-N) * d : L.E) : g.Eb) = L.ϖ ^ (-N) * (d : g.Eb) := by
    push_cast; rfl
  rw [h2, map_mul, map_zpow₀, hN, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ h0)]
end

end Desingularization.SemistableReduction.LevelIdeals.LogChartUnitExponents
