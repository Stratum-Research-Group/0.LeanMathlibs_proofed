import Foliation.AllRanks.Local.TowerCharts.AdjoinBoundaryLocEssEtale
import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationOfLocalMap
import Foliation.Curves.Local.Derivations.ExtendedPartialDerivs

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists CodimOne.CurvesInputs IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem exists_mem_chartCoordField_ev_eq (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {a : Ω}
    (ha : a ∈ IntermediateField.adjoin k (Set.range c.coord)) : ∃ f ∈ chartCoordField S c, S.residueEval f = a := by
  have hO : ∀ {f}, f ∈ chartCoordField S c → f ∈ S.strictHenselization := fun hf => mem_Osh_of_mem_chartCoordField hS h7 hc hf
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    exact ⟨chartCoordLift S c e, IntermediateField.subset_adjoin _ _ ⟨e, rfl⟩,
      (up_mem_liftFieldAlgClosure_and_ev_up_of_isStdRg hS (chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS h7 hc e)).2⟩
  | algebraMap r => exact ⟨algebraMap k E r, (chartCoordField S c).algebraMap_mem r, hS.residueEval_algebraMap r⟩
  | add x y _ _ hx hy =>
    obtain ⟨f1, hf1, e1⟩ := hx
    obtain ⟨f2, hf2, e2⟩ := hy
    exact ⟨f1 + f2, add_mem hf1 hf2, by rw [hS.residueEval_add _ (hO hf1) _ (hO hf2), e1, e2]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f1, hf1, e1⟩ := hx
    obtain ⟨f2, hf2, e2⟩ := hy
    exact ⟨f1 * f2, mul_mem hf1 hf2, by rw [hS.residueEval_mul _ (hO hf1) _ (hO hf2), e1, e2]⟩
  | inv x _ hx =>
    obtain ⟨f, hf, e⟩ := hx
    refine ⟨f⁻¹, inv_mem hf, ?_⟩
    by_cases h0 : f = 0
    · rw [h0, inv_zero, StrictHenselianSetting.ev_zero_of_isStdRg hS, ← e, h0, StrictHenselianSetting.ev_zero_of_isStdRg hS, inv_zero]
    · have e1 := hS.residueEval_mul _ (hO hf) _ (hO (inv_mem hf))
      rw [mul_inv_cancel₀ h0, StrictHenselianSetting.ev_one_of_isStdRg hS] at e1
      rw [← e]
      exact eq_inv_of_mul_eq_one_right e1.symm

theorem up_mem_chartCoordField (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {a : Ω}
    (ha : a ∈ IntermediateField.adjoin k (Set.range c.coord)) : S.residueEvalInv a ∈ chartCoordField S c := by
  obtain ⟨f, hf, rfl⟩ := exists_mem_chartCoordField_ev_eq hS h7 hc ha
  rw [StrictHenselianSetting.up_ev_of_mem_liftFieldAlgClosure_of_coefficientFieldLifts_of_isStdRg h1 hS (chartCoordField_le_liftFieldAlgClosure hS h7 hc hf)]
  exact hf

theorem X_mem_chartCoordField_of_mem_lat (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) {γ : ℝ}
    (hγ : γ ∈ c.lattice) : S.liftedMonomial γ ∈ chartCoordField S c := by
  refine up_mem_chartCoordField hS h1 h7 hc ?_
  refine (IntermediateField.adjoin.mono _ _ _ ?_) (xpow_mem_adjoin_xp_of_mem_lat hS.frame_standard.2 c.toBaseChart hc.isBaseChart hγ)
  rintro _ ⟨i, rfl⟩
  exact ⟨.inl i, rfl⟩

theorem omega_mem_adjoinBoundary (hS : S.IsStandardRings) (h1 : CoefficientFieldLifts S) {F : IntermediateField k E} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hX : ∀ i, S.liftedMonomial (M i) ∈ F) (i : Fin S.dim) : S.scaledParam M i ∈ adjoinBoundary S F := by
  show S.regularParams i / S.liftedMonomial (M i) ∈ adjoinBoundary S F
  rw [div_eq_mul_inv]
  exact mul_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)) (Algebra.subset_adjoin (Or.inl (inv_mem (hX i))))

noncomputable def chartCoordFieldWithKT (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range (Sum.elim (chartCoordLift S c) S.residueCoordLift))

theorem chartCoordFieldWithKT_le_liftFieldAlgClosure (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) : chartCoordFieldWithKT S c ≤ FTaField_of_isStdRg hS :=
  IntermediateField.adjoin_le_iff.2 (by
    rintro _ ⟨e | p, rfl⟩
    · exact chartCoordLift_mem_liftFieldAlgClosure hS h7 hc e
    · exact ft_le_FTaField_of_isStdRg hS (IntermediateField.subset_adjoin k _ ⟨p, rfl⟩))

theorem chartCoordField_le_chartCoordFieldWithKT : chartCoordField S c ≤ chartCoordFieldWithKT S c :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨e, rfl⟩; exact ⟨.inl e, rfl⟩)

theorem liftField_le_chartCoordFieldWithKT : S.liftField ≤ chartCoordFieldWithKT S c :=
  IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨p, rfl⟩; exact ⟨.inr p, rfl⟩)

theorem isAlgebraic_liftField_chartCoordFieldWithKT_gen (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) :
    ∀ j, IsAlgebraic S.liftField (Sum.elim (chartCoordLift S c) S.residueCoordLift j) := by
  rintro (e | p)
  · exact (chartCoordLift_mem_liftFieldAlgClosure hS h7 hc e).2
  · have : IsAlgebraic S.liftField (S.residueCoordLift p) :=
      isAlgebraic_algebraMap (⟨S.residueCoordLift p, IntermediateField.subset_adjoin k _ ⟨p, rfl⟩⟩ : S.liftField)
    exact this

set_option maxHeartbeats 1000000 in

theorem C0_adjoinBoundaryLoc_chartCoordFieldWithKT_essentiallyEtale (hS : S.IsStandardRings) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (hc : c.IsTowerChart) :
    IsLocalHom (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) (liftField_le_chartCoordFieldWithKT (c := c)))).toRingHom ∧
      @EssentiallyEtale (adjoinBoundaryLoc S S.liftField) (adjoinBoundaryLoc S (chartCoordFieldWithKT S c)) _ _
        (Subalgebra.inclusion (adjoinBoundaryLoc_mono (S := S) (liftField_le_chartCoordFieldWithKT (c := c)))).toRingHom.toAlgebra := by
  have hgen : chartCoordFieldWithKT S c = IntermediateField.adjoin k (Set.range (Sum.elim (chartCoordLift S c) S.residueCoordLift)) := rfl
  have halg := isAlgebraic_liftField_chartCoordFieldWithKT_gen hS h7 hc
  classical
  have hgen2 : chartCoordFieldWithKT S c = IntermediateField.adjoin k
      ((Finset.univ.image (Sum.elim (chartCoordLift S c) S.residueCoordLift) : Finset E) : Set E) := by
    rw [hgen, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine adjoinBoundaryLoc_essentiallyEtale_of_finset (F1 := S.liftField) (F2 := chartCoordFieldWithKT S c) hS (chartCoordFieldWithKT_le_liftFieldAlgClosure hS h7 hc) liftField_le_chartCoordFieldWithKT _ hgen2 ?_
  intro x hx
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
  exact halg j

end Foliation.AllRanks.Local.TowerCharts
