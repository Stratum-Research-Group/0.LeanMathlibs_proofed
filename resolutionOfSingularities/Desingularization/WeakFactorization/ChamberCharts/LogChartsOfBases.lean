import Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis.InvariantBasis
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.Existence
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood Desingularization.WeakFactorization.ToricTowers Desingularization.WeakFactorization.WallCharts.ToricLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity IsLocalRing
  Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood

universe u

section
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_log_chart_of_basis {K : Type u} [Field K] [Algebra k K] {X : ToricChart k K} {x : Subalgebra k K} (hO : X.center = x)
    (hsm : X.IsSmoothAt x) (T : ToricBasis X) (hP0 : ∀ m ∈ X.exponentCone, X.weight m = 0 → m ∈ T.exponentSet) {R : Subalgebra k K}
    (hloc : R ∈ _root_.Desingularization.LogRegularModels.spec (X.adjoinMonomials T.exponentSet)) :
    ∃ (A : Subalgebra k K) (d : ℕ) (W : Fin d → K) (hC : Desingularization.SemistableReduction.BallFamilies.IsCharacterSystem k (fun m : X.weightHom.ker => X.monomial m) W),
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => ({Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC (basisEquiv T)) 0} : Set K)) A (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charUnitOnBasisFst hC (basisEquiv T)) ⊤
        (Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.charValueOnBasisSnd (fun m : X.weightHom.ker => X.monomial m) (basisEquiv T)) W 0 ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A := by
  classical
  obtain ⟨A0, d, W, hA0, hx, hC, hU⟩ := hsm
  have hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k :=
    Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hwt : ∀ q ∈ T.exponentSet, X.weight q = 0 := fun q hq => hq.1
  have hsat : IsSaturated (⊤ : AddSubmonoid (Fin T.numExtra → ℤ)) := by
    intro a _ _ _
    exact AddSubmonoid.mem_top a
  have hcl : AddSubgroup.closure ((⊤ : AddSubmonoid (Fin T.numExtra → ℤ)) : Set (Fin T.numExtra → ℤ)) = ⊤ := by
    rw [AddSubmonoid.coe_top, AddSubgroup.closure_univ]
  have hsplit : IsSplitWithOrderUnit {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} 0 :=
    ⟨_, _, basisEquiv T, ⊤, top_addSubmonoid_fg _, hsat, hcl, mem_exponents_iff T, by simp,
      AddSubmonoid.mem_top _, fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩⟩
  let A : Subalgebra k K := adjoinMapCharacters (AlgHom.id k K) A0 (fun m : X.weightHom.ker => X.monomial m)
      {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet}
  have hle : ∀ a ∈ A0, a ∈ A := fun a ha => map_mem_adjoinMapCharacters (AlgHom.id k K) _ _ ha
  have hfrac : SpansFractionField A := by
    intro y
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA0.2.1 y
    exact ⟨a, hle a ha, b, hle b hb, hb0, rfl⟩
  have hfg : A.FG := adjoinMapCharacters_fg (AlgHom.id k K) hC.1 hC.2.1 hA0.1 hsplit
  have hunr : IsFormallyUnramifiedInclusion (monoidSubalgebra k (fun m : X.weightHom.ker => X.monomial m)
      {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} W) A :=
    isFormallyUnramifiedInclusion_adjoinMapCharacters (AlgHom.id k K)
      (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ X.exponentCone}
      (fun m : X.weightHom.ker => X.monomial m) {m : X.weightHom.ker | (m : Fin X.dim → ℤ) ∈ T.exponentSet} W A0 hU
      (fun m hm => ⟨m, hP0 m hm ((mem_weight_ker_iff _).1 m.2), rfl⟩)
  have hR : R ∈ _root_.Desingularization.LogRegularModels.spec A := mem_spec_adjoin hB hO hx T.exponentSet hwt hloc
  exact ⟨A, d, W, hC, isLogChart_of_character k hC (basisEquiv T) _ ⊤ (top_addSubmonoid_fg _) hsat hcl
    (mem_exponents_iff T) A hfg hfrac hunr 0 (AddSubmonoid.mem_top _) (fun _ _ => ⟨0, AddSubmonoid.mem_top _⟩), hR⟩

end

theorem monomial_finset_sum {k K : Type u} [Field k] [Field K] [Algebra k K] (Ch : ToricChart k K) {ι : Type*} (s : Finset ι)
    (f : ι → (Fin Ch.dim → ℤ)) : Ch.monomial (∑ i ∈ s, f i) = ∏ i ∈ s, Ch.monomial (f i) := by
  simp only [ToricChart.monomial, ofAdd_sum, map_prod, Units.coe_prod]

theorem liftedMonomial_zsmul {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Ch : ToricChart k K) (m : Fin Ch.dim → ℤ) (c : ℤ) : gradedMonomial F Ch (c • m) = gradedMonomial F Ch m ^ c := by
  have hne := gradedMonomial_ne_zero F Ch m
  have h0 : gradedMonomial F Ch 0 = 1 := by
    have h := gradedMonomial_add F Ch 0 0
    rw [add_zero] at h
    exact mul_left_cancel₀ (gradedMonomial_ne_zero F Ch 0) (by rw [mul_one]; exact h.symm)
  induction c using Int.induction_on with
  | zero => rw [zero_smul, zpow_zero, h0]
  | succ n ih => rw [add_smul, one_smul, gradedMonomial_add, ih, zpow_add_one₀ hne]
  | pred n ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, gradedMonomial_add, gradedMonomial_neg, ih, zpow_sub_one₀ hne]

end Desingularization.WeakFactorization.ChamberCharts
