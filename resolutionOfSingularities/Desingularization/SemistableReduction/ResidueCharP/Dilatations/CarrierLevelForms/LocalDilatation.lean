import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ToroidalPointConditions
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PolytopeCut
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatedAlgebra
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NonunitsInAdjoin
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {X : DilatationContext g} {P : LocalData X}

theorem monomialTerm_append_eq_levelMonomial_mul (D : MonomialData X.L) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) (ε : Fin (D.r + co.C.r) → X.L.FormFieldˣ)
    (hε1 : ∀ i, (ε (Fin.castAdd _ i) : X.L.FormField) = latticeGenerator D h i) (hε2 : ∀ i, (ε (Fin.natAdd _ i) : X.L.FormField) = co.e i)
    (n : ℤ) (a : Fin D.r → ℤ) (w : Fin co.C.r → ℤ) :
    monomialTerm ε ((X.L.subfieldUniformizer ^ n, Fin.append a w) : X.L.E × (Fin (D.r + co.C.r) → ℤ)) = levelMonomial D h (n, a) * co.monomial w := by
  unfold monomialTerm levelMonomial laurentMonomial LogCoordChoice.monomial
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, map_zpow₀, Units.val_mul,
    Units.coe_prod, Units.val_zpow_eq_zpow_val, hε1, hε2]
  rw [mul_assoc]
  rfl

theorem monomial_sub_smul_multiplicity (co : LogCoordChoice P) (he : ∀ i, co.e i ≠ 0) (a : Fin co.C.r → ℤ) (N : ℕ) :
    co.monomial (fun i => a i - (N : ℤ) * (co.μ i : ℤ)) = co.monomial a * ((co.monomial fun i => (co.μ i : ℤ)) ^ N)⁻¹ := by
  unfold LogCoordChoice.monomial
  rw [← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ (he i), div_eq_mul_inv, mul_comm (N : ℤ), zpow_mul, zpow_natCast]

theorem exists_unit_div_generator_pow_eq {D : MonomialData X.L} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} {M' : ℕ} {ν : Fin D.l → Fin co.C.r → ℤ} (hS : LocalBlowupConditions D co h M' ν) (k : Fin D.l) (N : ℕ) :
    ∃ u, IsUnitIn P.centerDilatedAlgebra u ∧ h (D.generatorMonomial k) / P.j ^ N = u * (levelMonomial D h (D.q k) * co.monomial (fun i => ν k i - (N : ℤ) * (co.μ i : ℤ))) := by
  obtain ⟨M₁, s1⟩ := hS.s1
  have h1 := hS.s3.hu k
  have h2 := s1.j_eq
  refine ⟨h (D.generatorMonomial k) / (levelMonomial D h (D.q k) * co.monomial (ν k)) * ((P.j / co.monomial fun i => (co.μ i : ℤ))⁻¹) ^ N,
    LocalSubalgebras.IsUnitIn.mul h1 (isUnitIn_pow (LocalSubalgebras.IsUnitIn.inv h2) N), ?_⟩
  rw [monomial_sub_smul_multiplicity co hS.boundaryCoords_ne_zero]
  have hEV : levelMonomial D h (D.q k) * co.monomial (ν k) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h1
    exact h1.2.1 rfl
  have hMu : (co.monomial fun i => (co.μ i : ℤ)) ≠ 0 := fun h0 => by
    rw [h0, div_zero] at h2
    exact h2.2.1 rfl
  have hE := left_ne_zero_of_mul hEV
  have hVn := right_ne_zero_of_mul hEV
  have hj : P.j ≠ 0 := hS.loc.ju.2.1
  field_simp
  rw [div_pow]
  field_simp
end

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
