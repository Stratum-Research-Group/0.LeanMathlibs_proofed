import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LocallyGeneratedIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem isCoherentIdealSheaf_of_locally_finitely_generated (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K}, (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ R ∈ spec A ∧ S.Finite ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) →
    IsCoherentIdealSheaf W J := by
  intro K _ _ W J h chart hA0 hW
  let Q : K → Prop := fun f => f ∈ chart ∧ f ≠ 0 ∧
    ∃ S : Set K, S.Finite ∧ S ⊆ away chart f ∧ ∀ R ∈ spec (away chart f), J R = span R S
  have hloc' : ∀ R ∈ spec chart, ∃ f, IsUnitIn R f ∧ Q f := fun R hR => by
    obtain ⟨A, S, hA, hRA, hSf, hGen, -⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hfu, hgu, heq⟩ := hB.refine hA0 hA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, S, hSf, ?_, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradedSubalgebraProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1
  have hQL : ∀ f, Q f → LocallyGeneratedOnAway chart J (fun _ => True) f := fun f hq => by
    obtain ⟨hfA, hf0, S, -, hSa, hS⟩ := hq
    exact ⟨hfA, hf0, trivial, S, hSa, fun _ _ => trivial, hS⟩
  have hgen := apply_eq_span_sections_of_locallyGeneratedOnAway hB (P := fun _ => True) hA0 (fun _ _ _ _ => trivial) trivial (fun R hR => by
    obtain ⟨f, hu, hq⟩ := hloc' R hR; exact ⟨f, hu, hQL f hq⟩)
  have hfin : ∃ T' : Set K, T'.Finite ∧ span chart T' = span chart {x | x ∈ sections chart J ∧ True} := by
    obtain ⟨T, hTsub, hT, hTc⟩ := hB.qc hA0 (show {f | Q f} ⊆ chart from fun f hf => hf.1)
    have hcov : ∀ R ∈ spec chart, ∃ f ∈ T, IsUnitIn R f := fun R hR => hTc R hR (by
      obtain ⟨f, hu, hf⟩ := hloc' R hR; exact ⟨f, hf, hu⟩)
    have hS : ∀ f : K, ∃ S : Set K, Q f →
        S.Finite ∧ S ⊆ away chart f ∧ ∀ R ∈ spec (away chart f), J R = span R S := fun f => by
      by_cases hq : Q f
      · obtain ⟨-, -, S, hS⟩ := hq; exact ⟨S, fun _ => hS⟩
      · exact ⟨∅, fun h => absurd h hq⟩
    choose Sf hSf using hS
    have hNs : ∀ f s : K, ∃ N : ℕ, f ∈ T → s ∈ Sf f → f ^ N * s ∈ sections chart J := fun f s => by
      by_cases hfs : f ∈ T ∧ s ∈ Sf f
      · have hq := hTsub hfs.1
        obtain ⟨N, hN⟩ := exists_pow_mul_mem_sections hB (P := fun _ => True) hA0 hT (fun g hg => hQL g (hTsub hg)) hcov hq.1 hq.2.1
          (hSf f hq).2.1 (hSf f hq).2.2 hfs.2
        exact ⟨N, fun _ _ => hN⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hfs⟩
    choose Nf hNf using hNs
    refine ⟨⋃ f ∈ T, (fun s => f ^ Nf f s * s) '' Sf f,
      hT.biUnion fun f hf => ((hSf f (hTsub hf)).1.image _), subset_antisymm ?_ ?_⟩
    · apply span_subset_span_of_subset_span
      intro x hx
      obtain ⟨f, hf, s, hs, rfl⟩ := by simpa using hx
      exact subset_span _ _ ⟨hNf f s hf hs, trivial⟩
    · apply span_subset_span_of_subset_span
      rintro x ⟨hx, -⟩
      rw [hB.span_local]
      intro R hR
      obtain ⟨f, hfT, hu⟩ := hcov R hR
      have hq := hTsub hfT
      have hRf : R ∈ spec (away chart f) := (mem_spec_away_iff hB hA0 hq.1 hq.2.1).2 ⟨hR, hu⟩
      have hxJ : x ∈ span R (Sf f) := by rw [← (hSf f hq).2.2 R hRf]; exact hx.2 R hR
      refine span_subset_span_of_subset_span (fun s hs => ?_) hxJ
      have hm : f ^ Nf f s * s ∈ span R (⋃ f ∈ T, (fun s => f ^ Nf f s * s) '' Sf f) :=
        subset_span _ _ (Set.mem_biUnion hfT ⟨s, hs, rfl⟩)
      have e : s = (f⁻¹) ^ Nf f s * (f ^ Nf f s * s) := by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq.2.1, one_pow, one_mul]
      rw [e]; exact mul_mem_span (R.pow_mem hu.2.2 _) hm
  obtain ⟨T, hTs, hTf, hTeq⟩ :=
    hB.fin_span hfin (show {x | x ∈ sections chart J ∧ True} ⊆ chart from fun x hx => hx.1.1)
  have hJ : ∀ R ∈ spec chart, J R = span R T := fun R hR => by
    rw [hgen R hR, ← span_span_of_le (le_of_mem_spec hB hR), ← hTeq, span_span_of_le (le_of_mem_spec hB hR)]
  refine ⟨T, hTf, fun x hx => (hTs hx).1.1, ?_, hJ⟩
  have htop : (⊤ : Subalgebra vk.integer K) ∈ spec chart := hB.top hA0.2.1
  obtain ⟨A, S, -, hRA, -, hGen, f, hfS, hf0⟩ := h ⊤ (hW htop)
  by_contra hne
  push Not at hne
  have hfJ : f ∈ J ⊤ := by rw [hGen.2 ⊤ hRA]; exact subset_span _ _ hfS
  rw [hJ ⊤ htop] at hfJ
  have e : Submodule.span (⊤ : Subalgebra vk.integer K) T = ⊥ := Submodule.span_eq_bot.2 hne
  have hfJ' : f ∈ Submodule.span (⊤ : Subalgebra vk.integer K) T := hfJ
  rw [e] at hfJ'
  exact hf0 ((Submodule.mem_bot _).1 hfJ')

theorem sections_eq_span_of_isGeneratedOn (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K]
    {A : Subalgebra vk.integer K} {J : IdealSheaf vk K} {S}, IsGeneratedOn A J S → sections A J = span A S ∧ IsGeneratedOn A J (sections A J) := by
  intro K _ _ A J S h
  have e : sections A J = span A S := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      rw [hB.span_local]; intro R hR; rw [← h.2 R hR]; exact hx R hR
    · intro hx
      refine ⟨span_subset_of_subset h.1 hx, fun R hR => ?_⟩
      rw [h.2 R hR]; exact span_subset_span_of_le (le_of_mem_spec hB hR) S hx
  refine ⟨e, ⟨?_, fun R hR => ?_⟩⟩
  · rw [e]; exact span_subset_of_subset h.1
  · rw [e, span_span_of_le (le_of_mem_spec hB hR)]; exact h.2 R hR

theorem exists_finite_span_eq_of_isCoherentIdealSheaf (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K} {R}, IsOpenSubspace W W → IsCoherentIdealSheaf W J → R ∈ W →
    J R ⊆ R ∧ span R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = span R T := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A hA hAW
  have hAR := le_of_mem_spec hB hRA
  rw [hS R hRA]
  exact ⟨span_subset_of_subset (fun x hx => hAR (hSA hx)), span_span_of_le le_rfl S, S, hSf, hS0, rfl⟩

theorem isHomogeneousIdeal_of_locally_homogeneous_generators (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K},
    (∀ R ∈ W, ∃ A S, IsAffineChart A ∧ G.IsHomogeneousSubalgebra A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J := by
  intro K _ _ j G W J h chart hA0 hGA0 hW
  have hgen := apply_eq_span_sections_of_locallyGeneratedOnAway hB (P := IsHomogeneous G) hA0 (fun _ _ => GradedSubalgebraProperties.isHomogeneous_mul) (GradedSubalgebraProperties.isHomogeneous_one G) (fun R hR => by
    obtain ⟨A, S, hA, hGA, hRA, hGen, hH⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hHf, -, hfu, hgu, heq, -⟩ := hG.refine hA0 hA hGA0 hGA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, hHf, S, ?_, hH, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradedSubalgebraProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  exact ⟨{x | x ∈ sections chart J ∧ IsHomogeneous G x}, fun x hx => hx.1.1, fun x hx => hx.2, hgen⟩

theorem exists_finite_homogeneous_generators (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading vk K j} {W : ModelSpace vk K} {J : IdealSheaf vk K} {A},
    IsCoherentIdealSheaf W J → G.IsHomogeneousIdeal W J → IsAffineChart A → G.IsHomogeneousSubalgebra A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro K _ _ j G W J A hJ hGJ hA hGA hW
  obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hW
  obtain ⟨S', hS'f, hS'A, ⟨f, hfS', hf0⟩, hS'⟩ := hJ A hA hW
  have hsec := (sections_eq_span_of_isGeneratedOn hB hG hV ⟨hSA, hS⟩).1
  have hsec' := (sections_eq_span_of_isGeneratedOn hB hG hV ⟨hS'A, hS'⟩).1
  obtain ⟨T, hTS, hTf, hTeq⟩ := hB.fin_span ⟨S', hS'f, hsec'.symm.trans hsec⟩ hSA
  have hfT : f ∈ span A T := by rw [hTeq, ← hsec, hsec']; exact subset_span _ _ hfS'
  refine ⟨T \ {0}, hTf.subset Set.sdiff_subset, ⟨fun x hx => hSA (hTS hx.1), fun R hR => ?_⟩,
    fun x hx => hSH x (hTS hx.1), fun x hx => hx.2, ?_⟩
  · rw [hS R hR, ← span_span_of_le (le_of_mem_spec hB hR), ← hTeq, span_span_of_le (le_of_mem_spec hB hR)]
    exact (congrArg (fun N : Submodule R K => (N : Set K)) Submodule.span_sdiff_singleton_zero).symm
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have e : Submodule.span A T = ⊥ := Submodule.span_eq_bot.2 fun x hx => Set.mem_singleton_iff.1 (hne hx)
    have hfT' : f ∈ Submodule.span A T := hfT
    rw [e] at hfT'
    exact hf0 ((Submodule.mem_bot _).1 hfT')

theorem apply_eq_span_of_le (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K} {R R'}, IsSeparatedVariety W → IsCoherentIdealSheaf W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = span R' (J R) := by
  intro K _ _ W J R R' hW hJ hR hR' hle
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  have hR'A := hV.chart_mem hW hAW hR' ((le_of_mem_spec hB hRA).trans hle)
  rw [hS R hRA, hS R' hR'A, span_span_of_le hle]

theorem isOpenSubspace_self (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W) :
    IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem pullback_eq_span_of_dominates (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K} {R S}, IsSeparatedVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = span S (J R) := by
  intro K _ _ W J R S hW hR hS hSR
  show span S _ = span S _
  congr 1
  ext f
  constructor
  · rintro ⟨R0, hR0, hd, hf⟩
    rw [hV.dom_eq hW hR0 hR hS hd hSR] at hf; exact hf
  · intro hf; exact ⟨R, hR, hSR, hf⟩

theorem pullback_apply_of_mem (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K} {R}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → R ∈ W → pullback W J R = J R := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  rw [pullback_eq_span_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) ⟨le_rfl, fun _ h => h⟩]
  exact (exists_finite_span_eq_of_isCoherentIdealSheaf hB hG hV (isOpenSubspace_self hV hW) hJ hR).2.1

theorem pullback_pullback (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : ModelSpace vk K} {J : IdealSheaf vk K} {S}, IsSeparatedVariety W → IsSeparatedVariety W' →
    IsOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S := by
  intro K _ _ W W' J S hW hW' hO hS ⟨R', hR', hSR'⟩
  obtain ⟨R, hR, hR'R⟩ := hO R' hR'
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW' hR'
  rw [pullback_eq_span_of_dominates hB hG hV hW' hR' hS hSR', pullback_eq_span_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) hR'R,
    pullback_eq_span_of_dominates hB hG hV hW hR hS (dominates_trans hSR' hR'R), span_span_of_le hSR'.1]

theorem pullback_idealMul_idealAdd_idealPow (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {I J : IdealSheaf vk K} {S}, IsSeparatedVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (idealMul I J) S = idealMul (pullback W I) (pullback W J) S ∧
    pullback W (idealAdd I J) S = idealAdd (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (idealPow I n) S = idealPow (pullback W I) n S := by
  intro K _ _ W I J S hW hS ⟨R, hR, hSR⟩
  have e : ∀ X : IdealSheaf vk K, pullback W X S = span S (X R) := fun X => pullback_eq_span_of_dominates hB hG hV hW hR hS hSR
  have hP : ∀ X : IdealSheaf vk K, Submodule.span S (pullback W X S) = Submodule.span S (X R) := fun X => by
    rw [e]; exact Submodule.span_eq _
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [idealMul_eq, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealMul hSR.1 I J)
  · rw [idealAdd_eq, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealAdd hSR.1 I J)
  · show pullback W (idealPow I n) S = ((Submodule.span S (pullback W I S) ^ n : Submodule S K) : Set K)
    rw [hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealPow hSR.1 I n)

theorem pullback_eq_span_of_le_of_spec_subset (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K} {A B : Subalgebra vk.integer K} {S : Set K} (hW : IsSeparatedVariety W) (hAW : spec A ⊆ W)
    (hS : ∀ Q ∈ spec A, J Q = span Q S) (hAB : A ≤ B) :
    ∀ P ∈ spec B, pullback W J P = span P S := by
  intro P hP
  have hPl := isLocalSubalgebra_of_mem_spec hB hP
  obtain ⟨Q, ⟨hQA, hPQ⟩, -⟩ := hB.centre hPl (hAB.trans (le_of_mem_spec hB hP))
  rw [pullback_eq_span_of_dominates hB hG hV hW (hAW hQA) hPl hPQ, hS Q hQA, span_span_of_le hPQ.1]

theorem isCoherentIdealSheaf_pullback (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : ModelSpace vk K} {J : IdealSheaf vk K}, IsSeparatedVariety W → IsOpenSubspace W' W' →
    IsOver W' W → IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J) := by
  intro K _ _ W W' J hW hW' hO hJ
  refine ⟨?_, fun π hπ => ?_, fun {j} G hGW hGW' hGJ => ?_⟩
  · apply isCoherentIdealSheaf_of_locally_finitely_generated hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A hA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨t, ht⟩ := hA.1
    have htA : (t : Set K) ⊆ A := fun x hx => by rw [← ht]; exact Algebra.subset_adjoin hx
    obtain ⟨f, hf, hfu, htf⟩ := hB.spread hR'A'' t.finite_toSet (fun x hx => hAR' (htA hx))
    have hAB : A ≤ away A'' f := by rw [← ht]; exact Algebra.adjoin_le htf
    exact ⟨away A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, (mem_spec_away_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      hSf, ⟨fun x hx => hAB (hSA hx), pullback_eq_span_of_le_of_spec_subset hB hG hV hW hAW hS hAB⟩, hS0⟩
  · intro R' hR'
    obtain ⟨A'', -, hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    have hl := isLocalSubalgebra_of_mem_spec hB hR'A''
    rw [pullback_eq_span_of_dominates hB hG hV hW hR hl hR'R, pullback_eq_span_of_dominates hB hG hV hW hR hl hR'R]
    have key : ∀ y ∈ π R, y ∈ R' ∧ ∃ n : ℕ, y ^ n ∈ Submodule.span R' (span R' (J R)) := fun y hy => by
      obtain ⟨hyR, n, hn⟩ := hπ R hR hy
      exact ⟨hR'R.1 hyR, n, subset_span R' _ (span_subset_span_of_le hR'R.1 _ hn)⟩
    intro x hx
    exact mem_and_exists_pow_mem_of_mem_span R' _ key x hx
  · apply isHomogeneousIdeal_of_locally_homogeneous_generators hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hGA'', hR'A'', -⟩ := hGW' R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hR
    obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨f, hf, hHf, hfu, hAB⟩ := hG.spread hGA'' hGA hA.1 hR'A'' hAR'
    exact ⟨away A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, GradedSubalgebraProperties.isHomogeneousSubalgebra_away G hGA'' hHf,
      (mem_spec_away_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pullback_eq_span_of_le_of_spec_subset hB hG hV hW hAW hS hAB⟩, hSH⟩
