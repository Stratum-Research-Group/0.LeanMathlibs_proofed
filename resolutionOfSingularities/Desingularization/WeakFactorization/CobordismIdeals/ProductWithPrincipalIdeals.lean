import Desingularization.WeakFactorization.CobordismIdeals.ConditionsWithBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable (k : Type u) [Field k]

theorem normalizedBlowup_scale_eq {K : Type u} [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, ∃ g : K, g ≠ 0 ∧ J' R = (fun x => g * x) '' J R) : _root_.Desingularization.LogRegularModels.normalizedBlowup W J' = _root_.Desingularization.LogRegularModels.normalizedBlowup W J := by
  ext R'
  simp only [_root_.Desingularization.LogRegularModels.normalizedBlowup, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hRA, hdom⟩
    obtain ⟨g, hg, hJ⟩ := h R hR
    rw [hJ] at hj
    obtain ⟨i, hi, rfl⟩ := hj
    have hfun : (fun x => g * x / (g * i)) = (fun x => x / i) := funext fun x => mul_div_mul_left x i hg
    refine ⟨R, hR, i, hi, fun hi0 => hj0 (by simp [hi0]), A, ?_, hRA, hdom⟩
    rw [hA, hJ, Set.image_image]
    simp only [hfun]
  · rintro ⟨R, hR, j, hj, hj0, A, hA, hRA, hdom⟩
    obtain ⟨g, hg, hJ⟩ := h R hR
    have hfun : (fun x => g * x / (g * j)) = (fun x => x / j) := funext fun x => mul_div_mul_left x j hg
    refine ⟨R, hR, g * j, by rw [hJ]; exact ⟨j, hj, rfl⟩, mul_ne_zero hg hj0, A, ?_, hRA, hdom⟩
    rw [hA, hJ, Set.image_image]
    simp only [hfun]

theorem mul_eq_image_of_principal {K : Type u} [Field K] [Algebra k K] (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (S : Set K)
    (g : K) (hI : I R = _root_.Desingularization.LogRegularModels.spanIn R S) (hD : D₂ R = _root_.Desingularization.LogRegularModels.spanIn R {g}) :
    Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂ R = (fun x => g * x) '' I R := by
  unfold Desingularization.SemistableReduction.BallPresentations.mulIdeal
  rw [hI, hD]
  simp only [_root_.Desingularization.LogRegularModels.spanIn]
  have himg : (fun x => g * x) '' (Submodule.span R S : Set K) = ((Submodule.span R S).map (LinearMap.mulLeft R g) : Set K) := by
    rw [Submodule.map_coe]
    rfl
  apply Set.Subset.antisymm
  · rw [himg]
    refine SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr ?_)
    rintro f ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    refine ⟨r • a, Submodule.smul_mem _ r ha, ?_⟩
    simp only [LinearMap.mulLeft_apply, Subalgebra.smul_def]
    ring
  · rintro _ ⟨a, ha, rfl⟩
    apply Submodule.subset_span
    exact ⟨a, ha, g, Submodule.mem_span_singleton_self g, mul_comm g a⟩

theorem normalizedBlowup_mul_principal : NormalizedBlowupMulPrincipal k := by
  intro K _ _ Y I D₂ hY hI hD hP
  apply normalizedBlowup_scale_eq k
  intro R hR
  obtain ⟨⟨s, -, -, hs, hYs⟩, -⟩ := hY
  have hR' := hR
  rw [hYs] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAY : _root_.Desingularization.LogRegularModels.spec A ⊆ Y := by
    rw [hYs]
    exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, -, -, -, hS⟩ := hI A (hs A hA) hAY
  obtain ⟨S₂, -, -, ⟨f, hfS, hf0⟩, hS₂⟩ := hD A (hs A hA) hAY
  obtain ⟨g, hg⟩ := hP R hR
  refine ⟨g, ?_, mul_eq_image_of_principal k I D₂ R S g (hS R hRA) hg⟩
  rintro rfl
  have hf : f ∈ D₂ R := by
    rw [hS₂ R hRA]
    exact Submodule.subset_span hfS
  rw [hg] at hf
  simp [_root_.Desingularization.LogRegularModels.spanIn] at hf
  exact hf0 hf

private theorem quotientAtWeight_subset_blowup {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L]
    (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (a₀ b₀ : ℕ)
    (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (x : ℚ) :
    quotientAtWeight k F Y a₀ b₀ J0 Jinf x ⊆
      _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y)
        (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
  intro R hR
  unfold quotientAtWeight weightSliceSpace at hR
  exact hR.1

private theorem isCoherentIdeal_of_subset {L : Type u} [Field L] [Algebra k L]
    {X X' : _root_.Desingularization.LogRegularModels.Model k L} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hX : X ⊆ X') (hD : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X' D) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal X D := by
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hD ⊢
  intro A hA hAX
  exact hD A hA (hAX.trans hX)

private theorem isInvariantIdeal_of_subset {L : Type u} [Field L] [Algebra k L] (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1)
    {X X' : _root_.Desingularization.LogRegularModels.Model k L} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}
    (hX : X ⊆ X') (hD : G.IsInvariantIdeal X' D) : G.IsInvariantIdeal X D := by
  unfold _root_.Desingularization.LogRegularModels.TorusGrading.IsInvariantIdeal at hD ⊢
  intro A hA hG hAX
  exact hD A hA hG (hAX.trans hX)

theorem chambersOutside_of_second_boundary : ChambersWithBoundaryOfCobordism k := by
  unfold ChambersWithBoundaryOfCobordism
  intro hField hCob hLinks hRefine hSwapC hSwapW hUnit hMul
  unfold CobordismFieldExists at hField
  unfold CobordismWithBoundaryExists at hCob
  unfold LinksBetweenChambers at hLinks
  unfold DegreeOneUnitRefinement at hRefine
  unfold ChamberBoundarySwap at hSwapC
  unfold WallBoundarySwap at hSwapW
  unfold UnitOfProductPullback at hUnit
  unfold NormalizedBlowupMulPrincipal at hMul
  unfold ChambersWithBoundaryExist
  intro _ p _ _ K _ _ Y I D₂ hY hYr hI hD hDn hP hBr hBn
  obtain ⟨L, _, _, ⟨F⟩⟩ := hField K
  obtain ⟨a₀, b₀, J0, Jinf, Dβ, D, hW⟩ := hCob p K L F Y I D₂ hY hYr hI hD hDn hP hBr hBn
  have hC := hW.cobordism
  obtain ⟨hCh, hWall⟩ := hLinks K L F Y (mulIdeal I D₂) a₀ b₀ J0 Jinf Dβ
  unfold ChambersOfCobordism at hCh
  unfold WallCrossing at hWall
  have hsub := quotientAtWeight_subset_blowup k F Y a₀ b₀ J0 Jinf
  have hC0 := fun i : Fin (a₀ + b₀ + 1) => hCh hC i i.2
  choose C0 hbase hbd hmod hd0 hzero hlast using hC0
  
  have hR1 : ∀ i, ∃ C : Chamber F, C.base = (C0 i).base ∧ C.boundary = (C0 i).boundary ∧
      C.space = (C0 i).space ∧
      ((∀ R ∈ (C0 i).base, ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t) →
        ∀ A ∈ C.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) := by
    intro i
    by_cases h : ∀ R ∈ (C0 i).base, ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t
    · obtain ⟨C', h1, h2, h3, h4⟩ := hRefine F (C0 i) h
      exact ⟨C', h1, h2, h3, fun _ => h4⟩
    · exact ⟨C0 i, rfl, rfl, rfl, fun h' => absurd h' h⟩
  choose C1 hb1 hd1 hs1 hc1 using hR1
  have hbX : ∀ i, (C1 i).base ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
    intro i
    rw [hb1, hbase]
    exact hsub _
  
  have hR2 : ∀ i, ∃ C : Chamber F, C.base = (C1 i).base ∧ C.boundary = D ∧ C.space = (C1 i).space ∧
      C.charts = (C1 i).charts := by
    intro i
    refine hSwapC F (C1 i) D (isCoherentIdeal_of_subset k (hbX i) hW.isIdeal_boundary)
      (isInvariantIdeal_of_subset k _ (hbX i) hW.invariant_boundary) (fun R hR => hW.snc_boundary R (hbX i hR)) ?_
    intro R hR h1
    rw [hd1, hbd]
    exact ((hW.one_mem_boundary_iff R (hbX i hR)).1 h1).1
  choose C2 hb2 hd2 hs2 hc2 using hR2
  
  have hW0 : ∀ j : Fin (a₀ + b₀), ∃ w : Wall F Y (mulIdeal I D₂), w.minus = C1 j.castSucc ∧ w.plus = C1 j.succ ∧
      w.base = quotientAtWeight k F Y a₀ b₀ J0 Jinf (((j : ℕ) + 1 : ℕ) : ℚ) ∧ w.boundary = Dβ := by
    intro j
    have ha2 : (j : ℕ) + 1 < a₀ + b₀ + 1 := by omega
    obtain ⟨dm, hdm, hm⟩ := hd0 j.castSucc
    obtain ⟨dp, hdp, hp⟩ := hd0 j.succ
    refine hWall hC ((j : ℕ) + 1) (Nat.le_add_left 1 _) ha2 (C1 j.castSucc) (C1 j.succ) ?_ ?_ ?_ ?_ ?_ ?_
      ⟨dm, hdm, fun d e h1 h2 h3 => ?_⟩ ⟨dp, hdp, fun d e h1 h2 h3 => ?_⟩
    · rw [hb1, hbase]
      congr 1
      simp only [Fin.val_castSucc]
      push_cast
      ring
    · rw [hb1, hbase]
      congr 1
    · rw [hd1, hbd]
    · rw [hd1, hbd]
    · rw [hs1]
      exact hmod _
    · rw [hs1]
      exact hmod _
    · rw [hs1]
      refine hm d e h1 h2 ?_
      rw [h3, Fin.val_castSucc]
      push_cast
      ring
    · rw [hs1]
      refine hp d e h1 h2 ?_
      rw [h3, Fin.val_succ]
  choose w0 hwm hwp hwb hwd using hW0
  have hwX : ∀ j, (w0 j).base ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf) := by
    intro j
    rw [hwb]
    exact hsub _
  
  have hW1 : ∀ j : Fin (a₀ + b₀), ∃ w : Wall F Y (mulIdeal I D₂), w.minus = C2 j.castSucc ∧ w.plus = C2 j.succ ∧
      w.boundary = D ∧ w.base = (w0 j).base := by
    intro j
    refine hSwapW F Y (mulIdeal I D₂) (mulIdeal I D₂) (w0 j) D (C2 j.castSucc) (C2 j.succ)
      (by rw [hb2, hwm]) (by rw [hs2, hwm]) (by rw [hc2, hwm]) (hd2 _)
      (by rw [hb2, hwp]) (by rw [hs2, hwp]) (by rw [hc2, hwp]) (hd2 _)
      (isCoherentIdeal_of_subset k (hwX j) hW.isIdeal_boundary)
      (isInvariantIdeal_of_subset k _ (hwX j) hW.invariant_boundary)
      (fun R hR => hW.snc_boundary R (hwX j hR)) ?_ ?_ (fun _ _ h => h) (fun _ h => h)
    · intro R hR h1
      rw [hwd]
      exact ((hW.one_mem_boundary_iff R (hwX j hR)).1 h1).1
    · intro R hR h1
      refine ⟨h1, (hW.one_mem_boundary_iff R (hwX j hR)).2 ⟨?_, (hUnit F Y I D₂ hY hI hD R h1).2⟩⟩
      rw [← hwd]
      exact ((w0 j).boundary_and_unit_of_pull R hR h1).1
  choose w1 hm1 hp1 hbd1 hbs1 using hW1
  refine ⟨L, inferInstance, inferInstance, F, a₀ + b₀, C2, w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs2, hs1, (hzero 0 (by simp)).1]
    exact hMul Y I D₂ hY hI hD hP
  · rw [hs2, hs1]
    exact (hlast (Fin.last _) (by simp)).1
  · intro j
    rw [hs2, hs1]
    exact hmod j
  · rw [hc2]
    refine hc1 0 fun R hR => (C0 0).exists_degree_one_unit_of_boundary R hR ?_
    rw [hbd]
    exact (hzero 0 (by simp)).2 R hR
  · rw [hc2]
    refine hc1 (Fin.last _) fun R hR => (C0 (Fin.last _)).exists_degree_one_unit_of_boundary R hR ?_
    rw [hbd]
    exact (hlast (Fin.last _) (by simp)).2 R hR
  · intro j R hR h1
    rw [hd2] at h1
    have hRX := hbX j (by rw [← hb2]; exact hR)
    exact ((hW.one_mem_boundary_iff R hRX).1 h1).2
  · intro j R hR h1
    rw [hbd1] at h1
    have hRX := hwX j (by rw [← hbs1]; exact hR)
    exact ((hW.one_mem_boundary_iff R hRX).1 h1).2
  · intro j
    exact ⟨hm1 j, hp1 j⟩

end Desingularization.WeakFactorization.CobordismIdeals
