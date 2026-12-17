import Desingularization.WeakFactorization.ToricTowers.Domination
import Desingularization.WeakFactorization.ToricTowers.TowerAppend
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def toricCongrDivisor {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (W : ToricChartData X N sg R D)
    (h : _root_.Desingularization.LogRegularModels.radical R (D' R) = _root_.Desingularization.LogRegularModels.radical R (D R)) : ToricChartData X N sg R D' :=
  { W with boundary := h.trans W.boundary }

theorem radical_congr_of_span_eq {R : Subalgebra k K} {A B : Set K} (h : _root_.Desingularization.LogRegularModels.spanIn R A = _root_.Desingularization.LogRegularModels.spanIn R B) : _root_.Desingularization.LogRegularModels.radical R A = _root_.Desingularization.LogRegularModels.radical R B := by
  ext f
  simp only [_root_.Desingularization.LogRegularModels.radical, h]

theorem pullback_eq_of_unique_dominated {X : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (hR : R ∈ X)
    (hu : ∀ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : _root_.Desingularization.LogRegularModels.pullback X J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) := by
  show _root_.Desingularization.LogRegularModels.spanIn R' {f | ∃ R1 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R1 ∧ f ∈ J R1} = _
  congr 1
  ext f
  constructor
  · rintro ⟨R1, hR1, hd1, hf⟩
    rwa [hu R1 hR1 hd1] at hf
  · intro hf
    exact ⟨R, hR, hd, hf⟩

theorem pullback_singleton {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R R' : Subalgebra k K} (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) :
    _root_.Desingularization.LogRegularModels.pullback {R} J R' = _root_.Desingularization.LogRegularModels.spanIn R' (J R) := by
  exact pullback_eq_of_unique_dominated (Set.mem_singleton R) (fun R1 h _ => h) hd

theorem span_mul_ideal_of_one_mem {R : Subalgebra k K} {D C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h1 : (1 : K) ∈ C R) (hC : C R ⊆ R) :
    _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.BallPresentations.mulIdeal D C R) = _root_.Desingularization.LogRegularModels.spanIn R (D R) := by
  have key : Submodule.span R ((Submodule.span R {f | ∃ a ∈ D R, ∃ b ∈ C R, f = a * b} : Submodule R K) : Set K) =
      Submodule.span R (D R) := by
    rw [Submodule.span_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f ⟨a, ha, b, hb, rfl⟩
      have hab : a * b = (⟨b, hC hb⟩ : R) • a := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
      rw [hab]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
    · rw [Submodule.span_le]
      intro a ha
      exact Submodule.subset_span ⟨a, ha, 1, h1, (mul_one a).symm⟩
  show ((Submodule.span R ((Submodule.span R {f | ∃ a ∈ D R, ∃ b ∈ C R, f = a * b} : Submodule R K) : Set K)) : Set K) =
    (Submodule.span R (D R) : Set K)
  rw [key]

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def AnchoredKeyCondition (S : WallSideData k K L) (T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor) (r : ℕ) (Xq : _root_.Desingularization.LogRegularModels.Model k K) (Dq C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : Prop :=
  ∀ x ∈ S.wallSpace.space, ∀ R ∈ Xq, _root_.Desingularization.LogRegularModels.Dominates R x → (1 : K) ∉ C R → ∀ R0 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R0 → _root_.Desingularization.LogRegularModels.Dominates R0 x →
    ∀ a, anchorOf S T r x R0 = some a → ∀ W : ToricChartData (S.chamberIndex x) S.bound S.sign R Dq, W.UnitIndex ⊆ a.toric.UnitIndex →
      (∃ cf : CoefficientFamily W, cf.coefficient = a.characterFamily.coefficient) →
      (∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → ∀ w, IsLogMonomialWrtBasis W.toToricBasis (coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w) R) →
      ∃ Tc, CoordinatesWithCenter W.toToricBasis Tc C R ∧ KeyCondition W.toToricBasis Tc

end

section
variable (k : Type u) [Field k] [PerfectField k]

theorem isOpen_self {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) : _root_.Desingularization.LogRegularModels.IsOpenSubspace X X := by
  refine ⟨subset_rfl, fun R hR => ?_⟩
  obtain ⟨⟨s, -, -, hA, hXeq⟩, -⟩ := hX
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hR
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
  refine ⟨A, hA A hAs, hRA, fun R1 hR1 => ?_⟩
  rw [hXeq]
  exact Set.mem_biUnion hAs hR1

private theorem ideal_subset_of_coherent {K : Type u} [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K}
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : J R ⊆ R := by
  obtain ⟨⟨s, -, -, hA, hXeq⟩, -⟩ := hX
  have hR' : R ∈ ⋃ A ∈ s, _root_.Desingularization.LogRegularModels.spec A := hXeq ▸ hR
  obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
  have hsub : _root_.Desingularization.LogRegularModels.spec A ⊆ X := by
    intro R1 hR1
    rw [hXeq]
    exact Set.mem_biUnion hAs hR1
  obtain ⟨S0, -, hS0A, -, hJeq⟩ := hJ A (hA A hAs) hsub
  rw [hJeq R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  have hAR : ∀ y ∈ A, y ∈ _root_.Desingularization.LogRegularModels.localizationAt A p :=
    fun y hy => Algebra.subset_adjoin (Or.inl hy)
  intro f hf
  have hf' : f ∈ Submodule.span (_root_.Desingularization.LogRegularModels.localizationAt A p) S0 := hf
  show f ∈ _root_.Desingularization.LogRegularModels.localizationAt A p
  refine Submodule.span_induction (p := fun y _ => y ∈ _root_.Desingularization.LogRegularModels.localizationAt A p)
    (fun y hy => hAR y (hS0A hy)) (Subalgebra.zero_mem _) (fun y z _ _ hy hz => Subalgebra.add_mem _ hy hz)
    (fun c y _ hy => ?_) hf'
  rw [Subalgebra.smul_def, smul_eq_mul]
  exact Subalgebra.mul_mem _ c.2 hy

private theorem track_finish (hHP : LevelPersists k) (hCF : CoefficientFamilyLift k) (hLU : LogMonomialLift k)
    {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {S : WallSideData k K L}
    {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {x R0 R R' : Subalgebra k K}
    {D D' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hgood : GoodChart (S.chamberIndex x))
    (a : ToricAnchor S T r x R0) (W : ToricChartData (S.chamberIndex x) S.bound S.sign R D)
    (W' : ToricChartData (S.chamberIndex x) S.bound S.sign R' D') (hR'R : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (hsub : W'.UnitIndex ⊆ W.UnitIndex) (hw : W'.weightMap = W.weightMap) (hWU : W.UnitIndex ⊆ a.toric.UnitIndex)
    (hWw : W.weightMap = a.toric.weightMap) (hWl : LevelCondition W S.weights r)
    (hWcf : ∃ cf : CoefficientFamily W, cf.coefficient = a.characterFamily.coefficient)
    (hWlm : ∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → ∀ w,
      IsLogMonomialWrtBasis W.toToricBasis (coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w) R) :
    W'.UnitIndex ⊆ a.toric.UnitIndex ∧ W'.weightMap = a.toric.weightMap ∧ LevelCondition W' S.weights r ∧
      (∃ cf : CoefficientFamily W', cf.coefficient = a.characterFamily.coefficient) ∧
      ∀ Sg ⊆ S.weights, Sg.card + r = S.weights.card → ∀ w,
        IsLogMonomialWrtBasis W'.toToricBasis (coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w) R' := by
  refine ⟨hsub.trans hWU, hw.trans hWw, hHP K _ _ _ R R' D D' W W' _ _ hgood hR'R hsub hWl, ?_, ?_⟩
  · obtain ⟨cf, hcf⟩ := hWcf
    obtain ⟨cf', hcf'⟩ := hCF K _ _ _ R R' D D' W W' hgood (side_index_pos S) hR'R hsub cf
    exact ⟨cf', hcf'.trans hcf⟩
  · intro Sg hSg hc w
    refine hLU K _ _ _ R R' D D' _ _ W W' hgood hR'R hsub (hWlm Sg hSg hc w) ?_
    show _root_.Desingularization.LogRegularModels.spanIn R' _ =
      _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R _)
    rw [span_span_of_le hR'R.1]

theorem track_step (hInv : InvariantStep' k) (hHP : LevelPersists k) (hKU : KappaLifts k) (hCF : CoefficientFamilyLift k) (hLU : LogMonomialLift k)
    (hPB : haveI := Desingularization.PerfectBaseField.of_perfectField k; MonomialTowers.PermissibleBlowup k) (hC : GoodChartOfIsChartAt k)
    {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] {S : WallSideData k K L}
    {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} (hy : TowerHypotheses S T r) {Xq : _root_.Desingularization.LogRegularModels.Model k K} {Dq C : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hsnc : MonomialTowers.SncSpace Xq Dq) (hperm : IsPermissibleCenter Xq Dq C) (hOv : S.LiesOver Xq) (htr : TrackedAlongTower S T r Xq Dq)
    (hkey : AnchoredKeyCondition S T r Xq Dq C) :
    TrackedAlongTower S T r (_root_.Desingularization.LogRegularModels.normalizedBlowup Xq C) (_root_.Desingularization.LogRegularModels.pullback Xq (Desingularization.SemistableReduction.BallPresentations.mulIdeal Dq C)) ∧ S.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup Xq C) := by
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety Xq := hsnc.1
  obtain ⟨hsnc', hone⟩ := hPB K Xq Dq C hsnc hperm
  have hX'n : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup Xq C) := hsnc'.1
  have hWn : _root_.Desingularization.LogRegularModels.IsNormalVariety S.wallSpace.space := S.wallSpace.9
  have hbl : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Xq C, ∃ R ∈ Xq,
      _root_.Desingularization.LogRegularModels.Dominates R' R ∧ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup {R} C := by
    rintro R' ⟨R, hR, j, hj, hj0, A, hA, hRA, hd⟩
    exact ⟨R, hR, hd, R, rfl, j, hj, hj0, A, hA, hRA, hd⟩
  refine ⟨?_, ?_⟩
  · intro x hx R' hR' hR'x
    obtain ⟨R, hR, hR'R, hR'1⟩ := hbl R' hR'
    obtain ⟨x', hx', hRx'⟩ := hOv R hR
    have hxx : x = x' := dominated_point_unique k K S.wallSpace.space _ R' x x' hWn hX'n hR' hx hx' hR'x
      (dominates_comp hR'R hRx')
    subst hxx
    obtain ⟨R0, hR0, hRR0, hR0x, a, ha, W, hWU, hWw, hWl, hWcf, hWlm⟩ := htr x hx R hR hRx'
    have hgood : GoodChart (S.chamberIndex x) :=
      hC K L S.fieldMap S.baseSpace S.centerIdeal S.wallSpace x (S.chamberIndex x) hx (chart_at_of_side_ok hy.1 hx).1
    have hu : ∀ R1 ∈ Xq, _root_.Desingularization.LogRegularModels.Dominates R' R1 → R1 = R :=
      fun R1 hR1 hd1 => dominated_point_unique k K Xq _ R' R1 R hXn hX'n hR' hR1 hR hd1 hR'R
    by_cases h1 : (1 : K) ∈ C R
    · have hRR' : R' = R := (hone R hR h1).2 R' hR' hR'R
      subst hRR'
      have hCR : C R' ⊆ R' := (hperm.1.2 R' hR).1
      have hspan : _root_.Desingularization.LogRegularModels.spanIn R'
          (_root_.Desingularization.LogRegularModels.pullback Xq (Desingularization.SemistableReduction.BallPresentations.mulIdeal Dq C) R') =
          _root_.Desingularization.LogRegularModels.spanIn R' (Dq R') := by
        rw [pullback_eq_of_unique_dominated hR hu (dominates_refl R'), span_span_of_le le_rfl,
          span_mul_ideal_of_one_mem h1 hCR]
      exact ⟨R0, hR0, hRR0, hR0x, a, ha, toricCongrDivisor W (radical_congr_of_span_eq hspan),
        track_finish k hHP hCF hLU hgood a W _ (dominates_refl R') (fun _ h => h) rfl hWU hWw hWl hWcf hWlm⟩
    · obtain ⟨Tc, hTc, hK⟩ := hkey x hx R hR hRx' h1 R0 hR0 hRR0 hR0x a ha W hWU hWcf hWlm
      obtain ⟨T', hT'⟩ := hInv K _ _ _ R Dq C W Tc hgood (ideal_subset_of_coherent k hXn hsnc.2 hR) hTc hK R' hR'1
      obtain ⟨T'', hb, hw⟩ := hKU K _ _ _ R R' Dq _ W T' hgood hR'R hT'
      have hrad : _root_.Desingularization.LogRegularModels.radical R'
          (_root_.Desingularization.LogRegularModels.pullback Xq (Desingularization.SemistableReduction.BallPresentations.mulIdeal Dq C) R') =
          _root_.Desingularization.LogRegularModels.radical R'
          (_root_.Desingularization.LogRegularModels.pullback {R} (Desingularization.SemistableReduction.BallPresentations.mulIdeal Dq C) R') := by
        rw [pullback_eq_of_unique_dominated hR hu hR'R, pullback_singleton hR'R]
      have hsub : T''.UnitIndex ⊆ W.UnitIndex := by
        show T''.toToricBasis.UnitIndex ⊆ _
        rw [hb]
        exact hT'
      exact ⟨R0, hR0, dominates_comp hR'R hRR0, hR0x, a, ha, toricCongrDivisor T'' hrad,
        track_finish k hHP hCF hLU hgood a W _ hR'R hsub hw hWU hWw hWl hWcf hWlm⟩
  · intro R' hR'
    obtain ⟨R, hR, hR'R, -⟩ := hbl R' hR'
    obtain ⟨x, hx, hRx⟩ := hOv R hR
    exact ⟨x, hx, dominates_comp hR'R hRx⟩

end

end Desingularization.WeakFactorization.ToricTowers
