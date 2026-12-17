import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdeals
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]

theorem isIdealSheaf_of_locally_generated (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K}, (∀ R ∈ W, ∃ A S, Desingularization.LogRegularModels.IsAffineChart A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → Desingularization.LogRegularModels.IsCoherentIdeal W J := by
  intro K _ _ W J h chart hA0 hW
  have hgen := eq_spanIn_sections_of_isLocallyGeneratedBy hB (P := fun _ => True) hA0 (fun _ _ _ _ => trivial) trivial (fun R hR => by
    obtain ⟨A, S, hA, hRA, hGen, -⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hfu, hgu, heq⟩ := hB.refine hA0 hA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, trivial, S, ?_, fun _ _ => trivial, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradingProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  obtain ⟨hN, -⟩ := hB.chart hA0
  obtain ⟨T, hTs, hTf, hTeq⟩ :=
    hB.fin_span hN (show {x | x ∈ sections chart J ∧ True} ⊆ chart from fun x hx => hx.1.1)
  have hJ : ∀ R ∈ Desingularization.LogRegularModels.spec chart, J R = Desingularization.LogRegularModels.spanIn R T := fun R hR => by
    rw [hgen R hR, ← spanIn_spanIn_of_le (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn_of_le (le_of_mem_spec hB hR)]
  refine ⟨T, hTf, fun x hx => (hTs hx).1.1, ?_, hJ⟩
  have htop : (⊤ : Subalgebra k K) ∈ Desingularization.LogRegularModels.spec chart := hB.top hA0.2.1
  obtain ⟨A, S, -, hRA, hGen, f, hfS, hf0⟩ := h ⊤ (hW htop)
  by_contra hne
  push Not at hne
  have hfJ : f ∈ J ⊤ := by rw [hGen.2 ⊤ hRA]; exact subset_spanIn _ _ hfS
  rw [hJ ⊤ htop] at hfJ
  have e : Submodule.span (⊤ : Subalgebra k K) T = ⊥ := Submodule.span_eq_bot.2 hne
  have hfJ' : f ∈ Submodule.span (⊤ : Subalgebra k K) T := hfJ
  rw [e] at hfJ'
  exact hf0 ((Submodule.mem_bot _).1 hfJ')

theorem sections_eq_spanIn_of_isGeneratedOn (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {A : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, IsGeneratedOn A J S → sections A J = Desingularization.LogRegularModels.spanIn A S ∧ IsGeneratedOn A J (sections A J) := by
  intro K _ _ A J S h
  have e : sections A J = Desingularization.LogRegularModels.spanIn A S := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      rw [hB.span_local]; intro R hR; rw [← h.2 R hR]; exact hx R hR
    · intro hx
      refine ⟨spanIn_subset_of_subset h.1 hx, fun R hR => ?_⟩
      rw [h.2 R hR]; exact spanIn_subset_spanIn_of_le (le_of_mem_spec hB hR) S hx
  refine ⟨e, ⟨?_, fun R hR => ?_⟩⟩
  · rw [e]; exact spanIn_subset_of_subset h.1
  · rw [e, spanIn_spanIn_of_le (le_of_mem_spec hB hR)]; exact h.2 R hR

theorem exists_finite_generators_at_mem (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {R}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ Desingularization.LogRegularModels.spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = Desingularization.LogRegularModels.spanIn R T := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A hA hAW
  have hAR := le_of_mem_spec hB hRA
  rw [hS R hRA]
  exact ⟨spanIn_subset_of_subset (fun x hx => hAR (hSA hx)), spanIn_spanIn_of_le le_rfl S, S, hSf, hS0, rfl⟩

theorem isInvariantIdeal_of_locally_generated_by_homogeneous (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, Desingularization.LogRegularModels.IsAffineChart A ∧ G.IsInvariant A ∧ R ∈ Desingularization.LogRegularModels.spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsInvariantIdeal W J := by
  intro K _ _ j G W J h chart hA0 hGA0 hW
  have hgen := eq_spanIn_sections_of_isLocallyGeneratedBy hB (P := IsHomogeneous G) hA0 (fun _ _ => GradingProperties.isHomogeneous_mul) (GradingProperties.isHomogeneous_one G) (fun R hR => by
    obtain ⟨A, S, hA, hGA, hRA, hGen, hH⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hHf, -, hfu, hgu, heq, -⟩ := hG.refine hA0 hA hGA0 hGA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, hHf, S, ?_, hH, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradingProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  exact ⟨{x | x ∈ sections chart J ∧ IsHomogeneous G x}, fun x hx => hx.1.1, fun x hx => hx.2, hgen⟩

theorem exists_finite_homogeneous_generators_of_inv (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {A},
    Desingularization.LogRegularModels.IsCoherentIdeal W J → G.IsInvariantIdeal W J → Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → Desingularization.LogRegularModels.spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro K _ _ j G W J A hJ hGJ hA hGA hW
  obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hW
  obtain ⟨S', -, hS'A, ⟨f, hfS', hf0⟩, hS'⟩ := hJ A hA hW
  obtain ⟨hN, -⟩ := hB.chart hA
  obtain ⟨T, hTS, hTf, hTeq⟩ := hB.fin_span hN hSA
  have hsec := (sections_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hSA, hS⟩).1
  have hsec' := (sections_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hS'A, hS'⟩).1
  have hfT : f ∈ Desingularization.LogRegularModels.spanIn A T := by rw [hTeq, ← hsec, hsec']; exact subset_spanIn _ _ hfS'
  refine ⟨T \ {0}, hTf.subset Set.sdiff_subset, ⟨fun x hx => hSA (hTS hx.1), fun R hR => ?_⟩,
    fun x hx => hSH x (hTS hx.1), fun x hx => hx.2, ?_⟩
  · rw [hS R hR, ← spanIn_spanIn_of_le (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn_of_le (le_of_mem_spec hB hR)]
    exact (congrArg (fun N : Submodule R K => (N : Set K)) Submodule.span_sdiff_singleton_zero).symm
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have e : Submodule.span A T = ⊥ := Submodule.span_eq_bot.2 fun x hx => Set.mem_singleton_iff.1 (hne hx)
    have hfT' : f ∈ Submodule.span A T := hfT
    rw [e] at hfT'
    exact hf0 ((Submodule.mem_bot _).1 hfT')

theorem eq_span_of_le (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {R R'}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = Desingularization.LogRegularModels.spanIn R' (J R) := by
  intro K _ _ W J R R' hW hJ hR hR' hle
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  have hR'A := hV.chart_mem hW hAW hR' ((le_of_mem_spec hB hRA).trans hle)
  rw [hS R hRA, hS R' hR'A, spanIn_spanIn_of_le hle]

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) :
    Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem pull_eq_spanIn_of_dominates (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {R S}, Desingularization.LogRegularModels.IsNormalVariety W → R ∈ W → IsLocalSubalgebra S →
    Desingularization.LogRegularModels.Dominates S R → Desingularization.LogRegularModels.pullback W J S = Desingularization.LogRegularModels.spanIn S (J R) := by
  intro K _ _ W J R S hW hR hS hSR
  show Desingularization.LogRegularModels.spanIn S _ = Desingularization.LogRegularModels.spanIn S _
  congr 1
  ext f
  constructor
  · rintro ⟨R0, hR0, hd, hf⟩
    rw [hV.dom_eq hW hR0 hR hS hd hSR] at hf; exact hf
  · intro hf; exact ⟨R, hR, hSR, hf⟩

theorem pull_eq_self_of_mem (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {R}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → R ∈ W → Desingularization.LogRegularModels.pullback W J R = J R := by
  intro K _ _ W J R hW hJ hR
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  rw [pull_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) ⟨le_rfl, fun _ h => h⟩]
  exact (exists_finite_generators_at_mem hB hG hV (isOpenSubspace_self hV hW) hJ hR).2.1

theorem pull_pull_of_liesOver (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsNormalVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Desingularization.LogRegularModels.Dominates S R') → Desingularization.LogRegularModels.pullback W' (Desingularization.LogRegularModels.pullback W J) S = Desingularization.LogRegularModels.pullback W J S := by
  intro K _ _ W W' J S hW hW' hO hS ⟨R', hR', hSR'⟩
  obtain ⟨R, hR, hR'R⟩ := hO R' hR'
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW' hR'
  rw [pull_eq_spanIn_of_dominates hB hG hV hW' hR' hS hSR', pull_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) hR'R,
    pull_eq_spanIn_of_dominates hB hG hV hW hR hS (dominates_trans hSR' hR'R), spanIn_spanIn_of_le hSR'.1]

theorem pull_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {I J : Desingularization.LogRegularModels.IdealSheaf k K} {S}, Desingularization.LogRegularModels.IsNormalVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Desingularization.LogRegularModels.Dominates S R) → Desingularization.LogRegularModels.pullback W (mulIdeal I J) S = mulIdeal (Desingularization.LogRegularModels.pullback W I) (Desingularization.LogRegularModels.pullback W J) S ∧
    Desingularization.LogRegularModels.pullback W (addIdeal I J) S = addIdeal (Desingularization.LogRegularModels.pullback W I) (Desingularization.LogRegularModels.pullback W J) S ∧ ∀ n, Desingularization.LogRegularModels.pullback W (powIdeal I n) S = powIdeal (Desingularization.LogRegularModels.pullback W I) n S := by
  intro K _ _ W I J S hW hS ⟨R, hR, hSR⟩
  have e : ∀ X : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.pullback W X S = Desingularization.LogRegularModels.spanIn S (X R) := fun X => pull_eq_spanIn_of_dominates hB hG hV hW hR hS hSR
  have hP : ∀ X : Desingularization.LogRegularModels.IdealSheaf k K, Submodule.span S (Desingularization.LogRegularModels.pullback W X S) = Submodule.span S (X R) := fun X => by
    rw [e]; exact Submodule.span_eq _
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [mulIdeal_eq_span_mul, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_mulIdeal hSR.1 I J)
  · rw [addIdeal_eq_span_sup, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_addIdeal hSR.1 I J)
  · show Desingularization.LogRegularModels.pullback W (powIdeal I n) S = ((Submodule.span S (Desingularization.LogRegularModels.pullback W I S) ^ n : Submodule S K) : Set K)
    rw [hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_powIdeal hSR.1 I n)

theorem pull_eq_spanIn_of_isGeneratedOn_chart (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K} {A B : Subalgebra k K} {S : Set K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hAW : Desingularization.LogRegularModels.spec A ⊆ W)
    (hS : ∀ Q ∈ Desingularization.LogRegularModels.spec A, J Q = Desingularization.LogRegularModels.spanIn Q S) (hAB : A ≤ B) :
    ∀ P ∈ Desingularization.LogRegularModels.spec B, Desingularization.LogRegularModels.pullback W J P = Desingularization.LogRegularModels.spanIn P S := by
  intro P hP
  have hPl := isLocalSubalgebra_of_mem_spec hB hP
  obtain ⟨Q, ⟨hQA, hPQ⟩, -⟩ := hB.centre hPl (hAB.trans (le_of_mem_spec hB hP))
  rw [pull_eq_spanIn_of_dominates hB hG hV hW (hAW hQA) hPl hPQ, hS Q hQA, spanIn_spanIn_of_le hPQ.1]

theorem isIdealSheaf_pull_of_liesOver (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K]
    {W W' : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace W' W' →
    LiesOver W' W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsCoherentIdeal W' (Desingularization.LogRegularModels.pullback W J) ∧ (∀ π, Desingularization.LogRegularModels.IsCosupportedIn W J π → Desingularization.LogRegularModels.IsCosupportedIn W' (Desingularization.LogRegularModels.pullback W J) (Desingularization.LogRegularModels.pullback W π)) ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsCoveredByInvariantCharts W' → G.IsInvariantIdeal W J → G.IsInvariantIdeal W' (Desingularization.LogRegularModels.pullback W J) := by
  intro K _ _ W W' J hW hW' hO hJ
  refine ⟨?_, fun π hπ => ?_, fun {j} G hGW hGW' hGJ => ?_⟩
  · apply isIdealSheaf_of_locally_generated hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
    obtain ⟨S, -, hSA, hS0, hS⟩ := hJ A hA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨t, ht⟩ := hA.1
    have htA : (t : Set K) ⊆ A := fun x hx => by rw [← ht]; exact Algebra.subset_adjoin hx
    obtain ⟨f, hf, hfu, htf⟩ := hB.spread hR'A'' t.finite_toSet (fun x hx => hAR' (htA hx))
    have hAB : A ≤ away A'' f := by rw [← ht]; exact Algebra.adjoin_le htf
    exact ⟨away A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, (mem_spec_away_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pull_eq_spanIn_of_isGeneratedOn_chart hB hG hV hW hAW hS hAB⟩, hS0⟩
  · intro R' hR'
    obtain ⟨A'', -, hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    have hl := isLocalSubalgebra_of_mem_spec hB hR'A''
    rw [pull_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R, pull_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R]
    have key : ∀ y ∈ π R, y ∈ R' ∧ ∃ n : ℕ, y ^ n ∈ Submodule.span R' (Desingularization.LogRegularModels.spanIn R' (J R)) := fun y hy => by
      obtain ⟨hyR, n, hn⟩ := hπ R hR hy
      exact ⟨hR'R.1 hyR, n, subset_spanIn R' _ (spanIn_subset_spanIn_of_le hR'R.1 _ hn)⟩
    intro x hx
    exact pow_mem_of_mem_span_of_forall_pow_mem R' _ key x hx
  · apply isInvariantIdeal_of_locally_generated_by_homogeneous hB hG hV
    intro R' hR'
    obtain ⟨A'', hA'', hGA'', hR'A'', -⟩ := hGW' R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hR
    obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hAW
    have hAR' : A ≤ R' := (le_of_mem_spec hB hRA).trans hR'R.1
    obtain ⟨f, hf, hHf, hfu, hAB⟩ := hG.spread hGA'' hGA hA.1 hR'A'' hAR'
    exact ⟨away A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, GradingProperties.inv_away_of_isHomogeneous G hGA'' hHf,
      (mem_spec_away_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pull_eq_spanIn_of_isGeneratedOn_chart hB hG hV hW hAW hS hAB⟩, hSH⟩

end Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
