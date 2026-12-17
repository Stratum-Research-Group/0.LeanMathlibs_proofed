import Foliation.AllRanks.Global.FieldCriterion.Statements
import Foliation.AllRanks.Global.FoliationFreePatching.PatchingLemmas
import Foliation.AllRanks.Global.JoinOfModels.GluingOfListedPiecesOfFrame
import Foliation.AllRanks.Global.LocalGoodness.ListedPieceBasics
import Foliation.AllRanks.Global.LocalGoodness.ListPullback
import Foliation.AllRanks.Global.LocalGoodness.ListNonVacuity

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section gen
variable {k K₀ : Type u} [Field k] [Field K₀] [Algebra k K₀]

theorem isNormalVariety_of_isNormalizedBlowupModel [Desingularization.PerfectBaseField k] {X W : Model k K₀} {π : IdealSheaf k K₀} (hX : IsNormalVariety X) (h : IsNormalizedBlowupModel X π W) :
    IsNormalVariety W := by
  obtain ⟨J, hJ, -, rfl, -⟩ := h
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).var hX hJ).1

theorem exists_dominated_of_mem_nbl {W : Model k K₀} {J : IdealSheaf k K₀} {R : Subalgebra k K₀} (hR : R ∈ normalizedBlowup W J) :
    ∃ R₀ ∈ W, Dominates R R₀ := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hdom⟩ := hR
  exact ⟨R₀, hR₀, hdom⟩

end gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem spanIn_eq_one_of_le {R'' R : Subalgebra k K} (hle : R'' ≤ R) {T : Set K}
    (h : spanIn R'' T = spanIn R'' {1}) : spanIn R T = spanIn R {1} := by
  rw [← spanIn_spanIn hle T, h, spanIn_spanIn hle]

theorem one_mem_pull_of_boundary_empty (ff : FrameData K F X π) (hB : ff.residualLocus = ∅) {R R₂ : Subalgebra k K}
    (hR₂ : R₂ ∈ ff.model) (hd : Dominates R R₂) : (1 : K) ∈ pullback ff.model ff.β R := by
  refine Submodule.subset_span ⟨R₂, hR₂, hd, R₂.one_mem, fun R' hR'W _ hξ hnV => ?_⟩
  have hmem : R' ∈ ff.residualLocus := ⟨⟨hR'W, hξ⟩, hnV⟩
  rw [hB] at hmem
  exact absurd hmem (Set.notMem_empty _)

theorem isFrameOpen_nbl [CharZero k] (ff : FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β) {V : Model k K}
    (hV : ff.IsFrameOpen V) {c : IdealSheaf k K} (hc : IsCoherentIdeal V c) (hcs : IsCosupportedIn V c (pullback ff.model ff.β)) :
    ff.IsFrameOpen (normalizedBlowup V c) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨W', h1, h2⟩ := hV
  rcases Set.eq_empty_or_nonempty ff.residualLocus with hB | hB
  · obtain ⟨rfl, hVo⟩ := h2 hB
    have hWB : IsFrameBlowupModel ff.model ff.β ff.model := ⟨Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal, ⟨Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.isIdeal_oneIdeal ff.model, fun R _ f hf =>
      ⟨hf.1, 1, by rw [pow_one]; exact Submodule.subset_span hf.1⟩⟩,
      (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k) (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) ff.isNormalVariety).symm⟩
    have hVW : IsOpenSubspace V ff.model := isOpenIn_trans' hVo ff.isOpenIn_adaptedNbhd
    obtain ⟨-, hiff, -⟩ := (FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ ff.model V hWB hVW c hc hcs).1
    have heq : normalizedBlowup V c = V := by
      ext R
      constructor
      · intro hR
        obtain ⟨R₀, hR₀, hd⟩ := exists_dominated_of_mem_nbl hR
        exact ((hiff R).1 ⟨hR, one_mem_pull_of_boundary_empty ff hB (hVW.1 hR₀) hd⟩).1
      · intro hR
        exact ((hiff R).2 ⟨hR, one_mem_pull_of_boundary_empty ff hB (hVW.1 hR) ⟨le_rfl, subset_rfl⟩⟩).1
    exact ⟨ff.model, fun h => absurd hB (Set.nonempty_iff_ne_empty.1 h), fun _ => ⟨rfl, by rw [heq]; exact hVo⟩⟩
  · obtain ⟨hW'B, hVo, hoff⟩ := h1 hB
    obtain ⟨⟨W'', hW''B, hopen⟩, hiff, -⟩ :=
      (FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' V hW'B hVo c hc hcs).1
    refine ⟨W'', fun _ => ⟨hW''B, hopen, fun R hR hnot => ?_⟩, fun h => absurd h hB.ne_empty⟩
    have h1R : (1 : K) ∈ pullback ff.model ff.β R := not_not.1 hnot
    have hRV := (hiff R).1 ⟨hR, h1R⟩
    exact hoff R hRV.1 (not_not.2 hRV.2)

theorem resolutionSequence_dominates (S : Stages.ResolutionSequence k E K) (h : ∀ i < S.length, S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i)) (i : ℕ) :
    ∀ d, i + d ≤ S.length → ∀ R ∈ S.coarseSpace (i + d), ∃ R'' ∈ S.coarseSpace i, Dominates R R''
  | 0, _, R, hR => ⟨R, hR, le_rfl, subset_rfl⟩
  | d + 1, hd, R, hR => by
    have hlt : i + d < S.length := by omega
    have hR' : R ∈ normalizedBlowup (S.coarseSpace (i + d)) (S.coarseIdeal (i + d)) := by rw [← h _ hlt]; exact hR
    obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_of_mem_nbl hR'
    obtain ⟨R'', hR'', hd₂⟩ := resolutionSequence_dominates S h i d (by omega) R₁ hR₁
    exact ⟨R'', hR'', LocalGoodness.dominates_trans hd₁ hd₂⟩

theorem eq_spanIn_one_of_one_mem [CharZero k] (ff : FrameData K F X π) {V : Model k K} (hV : ff.IsFrameOpen V)
    {aa : IdealSheaf k K} (hI : IsCoherentIdeal V aa) {R₀ : Subalgebra k K} (hR₀ : R₀ ∈ V) (h1 : (1 : K) ∈ aa R₀) :
    aa R₀ = spanIn R₀ {1} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hVV : IsOpenSubspace V V := ⟨subset_rfl, fun R hR => exists_chart_of_isFrameOpen ff hV hR⟩
  have hsub := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).at_pt hVV hI hR₀
  apply Set.Subset.antisymm
  · intro f hf
    have hfR : f ∈ R₀ := hsub.1 hf
    show f ∈ (Submodule.span R₀ {(1 : K)} : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨f, hfR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · rw [← hsub.2.1]
    show (Submodule.span R₀ {(1 : K)} : Set K) ⊆ (Submodule.span R₀ (aa R₀) : Set K)
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)

theorem resolvedList_member_natAdd (V : Model k K) (La Mb : DivisorList k K) (af : IdealSheaf k K) (S : Stages.ResolutionSequence k E K)
    (i : Fin (exceptionalList S).length) :
    (resolvedList V La Mb af S).divisor (Fin.natAdd ((listOnBlowup V La Mb).pullback (normalizedBlowup V af)).length i) = pullback (S.coarseSpace i.val) (S.coarseIdeal i.val) :=
  Fin.append_right _ _ i

variable (K F X π)

theorem resolutionAlongIdealIsPiece_of_frameReducedIdealIsIdeal (hβI : JoinOfModels.FrameReducedIdealIsIdeal.{u}) (h3 : ResolutionForLists K F X π) : ResolutionAlongIdealIsPiece K F X π := by
  intro hS ff V La aa hLP hI hC
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hβ : IsCoherentIdeal ff.model ff.β := hβI k E K F X π hS ff
  have hVt : ff.IsFrameOpen V := hLP.1.1
  have hY : ff.IsFrameOpen (normalizedBlowup V aa) := isFrameOpen_nbl ff hβ hVt hI hC
  have hD : ListedBlowupData K F X π ff V La aa DivisorList.empty :=
    ⟨hLP, hI, hC, isFrameList_empty ff hY, fun a => a.elim0⟩
  obtain ⟨hi, hrest⟩ := h3 hS ff V La aa DivisorList.empty hD
  obtain ⟨-, -, -, CS, hK, hCP, hNE⟩ := hi
  refine ⟨⟨CS, hK, hCP, fun R hR R₀ hR₀ hd => ⟨fun h1 => ?_, (hNE R hR R₀ hR₀ hd).2⟩⟩, ?_⟩
  · exact (hNE R hR R₀ hR₀ hd).1 ⟨hR₀, ⟨1, one_ne_zero, eq_spanIn_one_of_one_mem ff hVt hI hR₀ h1⟩,
      fun _ _ _ c => c.elim0⟩
  intro Y' La' hres
  obtain ⟨CS', S, hK', hCP', hS', rfl, rfl⟩ := hres
  obtain ⟨⟨hpc, ⟨a, ha1, ha2, -, -, ha4⟩, htube, hiso, hinv⟩, ⟨hX, hLPp, hEff⟩, -, -⟩ := hrest CS' hK' hCP' S hS'
  refine ⟨hpc, ⟨a, ha1, ha2, ha4⟩, htube, hinv, fun R hR hg => hiso R ⟨hR, hg, fun _ _ _ c => c.elim0⟩,
    hLPp, hEff, ?_⟩

  intro b hb R hR hOm
  obtain ⟨R₀, hR₀V, hg₀, hdR₀⟩ := hOm
  have h1p := hS'.2.2.2.2.1
  have hsteps : ∀ i < S.length, S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := fun i hi => (h1p.2 i hi).2.2.1
  have hX0 : IsNormalVariety X := hCP'.2.1
  have hvarOf : ∀ i ≤ S.length, ∃ W, IsNormalVariety W ∧ S.coarseSpace i ⊆ W := fun i hi => by
    obtain ⟨W, hWm, hWo⟩ := (h1p.1 i hi).1
    exact ⟨W, isNormalVariety_of_isNormalizedBlowupModel hX0 hWm, hWo.1⟩
  obtain ⟨WV, hWV, hVWV, -⟩ := exists_ambientVariety_of_isFrameOpen ff hVt
  obtain ⟨Wl, hWl, hYl⟩ := hvarOf S.length le_rfl
  have hRloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := isLocalSubalgebra_of_mem_variety hWl (hYl hR)

  refine Fin.addCases (m := ((listOnBlowup V La DivisorList.empty).pullback (normalizedBlowup V aa)).length) (n := (exceptionalList S).length)
    (motive := fun b => La.length ≤ b.val → IsDivisorZeroAt ((resolvedList V La DivisorList.empty aa S).divisor b) R)
    (fun j hj => ?_) (fun i _ => ?_) b hb
  · have hj' : j.val < La.length + 0 := j.isLt
    simp only [Fin.val_castAdd] at hj
    omega
  · rw [resolvedList_member_natAdd]
    have hi : i.val < S.length := i.isLt

    obtain ⟨R'', hR'', hdR''⟩ := resolutionSequence_dominates S hsteps (i.val + 1) (S.length - (i.val + 1)) (by omega) R
      (by rw [show i.val + 1 + (S.length - (i.val + 1)) = S.length by omega]; exact hR)

    have hR''n : R'' ∈ normalizedBlowup (S.coarseSpace i.val) (S.coarseIdeal i.val) := by rw [← hsteps _ hi]; exact hR''
    obtain ⟨R₁, hR₁, hd₁⟩ := exists_dominated_of_mem_nbl hR''n

    obtain ⟨R₃, hR₃, hd₃⟩ := resolutionSequence_dominates S hsteps 0 (i.val + 1) (by omega) R'' (by rw [Nat.zero_add]; exact hR'')
    have hR₃n : R₃ ∈ normalizedBlowup V aa := by rw [← hS'.1]; exact hR₃
    obtain ⟨R₄, hR₄, hd₄⟩ := exists_dominated_of_mem_nbl hR₃n
    have hR4eq : R₄ = R₀ := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).dom_eq hWV (hVWV.1 hR₄) (hVWV.1 hR₀V) hRloc
      (LocalGoodness.dominates_trans hdR'' (LocalGoodness.dominates_trans hd₃ hd₄)) hdR₀
    have hOm' : ∃ R₅ ∈ invertibleLocus V aa DivisorList.empty, Dominates R'' R₅ :=
      ⟨R₀, ⟨hR₀V, hg₀, fun _ _ _ c => c.elim0⟩, hR4eq ▸ LocalGoodness.dominates_trans hd₃ hd₄⟩
    have hz'' : IsDivisorZeroAt (pullback (S.coarseSpace i.val) (S.coarseIdeal i.val)) R'' := (hX i.val hi).2.2.2 R'' hR'' hOm'
    obtain ⟨Wi1, hWi1, hYi1⟩ := hvarOf (i.val + 1) (by omega)
    obtain ⟨Wi, hWi, hYi⟩ := hvarOf i.val (by omega)
    have hR''loc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R'' := isLocalSubalgebra_of_mem_variety hWi1 (hYi1 hR'')
    have e1 : pullback (S.coarseSpace i.val) (S.coarseIdeal i.val) R'' = spanIn R'' (S.coarseIdeal i.val R₁) :=
      pull_eq_of_dominates hWi hYi _ hR''loc hR₁ hd₁
    have e2 : pullback (S.coarseSpace i.val) (S.coarseIdeal i.val) R = spanIn R (S.coarseIdeal i.val R₁) :=
      pull_eq_of_dominates hWi hYi _ hRloc hR₁ (LocalGoodness.dominates_trans hdR'' hd₁)
    unfold IsDivisorZeroAt at hz'' ⊢
    rw [e1] at hz''
    rw [e2]
    exact spanIn_eq_one_of_le hdR''.1 hz''

end Foliation.AllRanks.Global.FieldCriterion
