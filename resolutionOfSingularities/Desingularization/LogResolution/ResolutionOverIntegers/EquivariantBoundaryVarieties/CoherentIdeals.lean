import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocallyGeneratedIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k]

theorem isCoherentIdeal_of_locally_generated (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K}, (∀ R ∈ W, ∃ A S, IsNormalAffineChart A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∃ f ∈ S, f ≠ 0) → IsCoherentIdeal W J := by
  intro K _ _ _ W J h chart hA0 hW
  have hgen := eq_spanIn_sections_of_isLocallyGeneratedAway hB (P := fun _ => True) hA0 (fun _ _ _ _ => trivial) trivial (fun R hR => by
    obtain ⟨A, S, hA, hRA, hGen, -⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hfu, hgu, heq⟩ := hB.refine hA0 hA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, trivial, S, ?_, fun _ _ => trivial, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradingProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  obtain ⟨hN, -⟩ := hB.chart hA0
  obtain ⟨T, hTs, hTf, hTeq⟩ :=
    hB.fin_span hN (show {x | x ∈ sections chart J ∧ True} ⊆ chart from fun x hx => hx.1.1)
  have hJ : ∀ R ∈ spec chart, J R = spanIn R T := fun R hR => by
    rw [hgen R hR, ← spanIn_spanIn (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn (le_of_mem_spec hB hR)]
  refine ⟨T, hTf, fun x hx => (hTs hx).1.1, ?_, hJ⟩
  have htop : (⊤ : Subalgebra k K) ∈ spec chart := hB.top hA0.2.1
  obtain ⟨A, S, -, hRA, hGen, f, hfS, hf0⟩ := h ⊤ (hW htop)
  by_contra hne
  push Not at hne
  have hfJ : f ∈ J ⊤ := by rw [hGen.2 ⊤ hRA]; exact subset_spanIn _ _ hfS
  rw [hJ ⊤ htop] at hfJ
  have e : Submodule.span (⊤ : Subalgebra k K) T = ⊥ := Submodule.span_eq_bot.2 hne
  have hfJ' : f ∈ Submodule.span (⊤ : Subalgebra k K) T := hfJ
  rw [e] at hfJ'
  exact hf0 ((Submodule.mem_bot _).1 hfJ')

theorem sections_eq_spanIn_of_isGeneratedOn (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {A : Subalgebra k K} {J : IdealSheaf k K} {S}, IsGeneratedOn A J S → sections A J = spanIn A S ∧ IsGeneratedOn A J (sections A J) := by
  intro K _ _ _ A J S h
  have e : sections A J = spanIn A S := by
    ext x
    constructor
    · rintro ⟨-, hx⟩
      rw [hB.span_local]; intro R hR; rw [← h.2 R hR]; exact hx R hR
    · intro hx
      refine ⟨spanIn_subset_of_subset h.1 hx, fun R hR => ?_⟩
      rw [h.2 R hR]; exact spanIn_subset_of_le (le_of_mem_spec hB hR) S hx
  refine ⟨e, ⟨?_, fun R hR => ?_⟩⟩
  · rw [e]; exact spanIn_subset_of_subset h.1
  · rw [e, spanIn_spanIn (le_of_mem_spec hB hR)]; exact h.2 R hR

theorem exists_finite_generators_of_isCoherentIdeal (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K} {R}, IsOpenSubspace W W → IsCoherentIdeal W J → R ∈ W →
    J R ⊆ R ∧ spanIn R (J R) = J R ∧ ∃ T : Set K, T.Finite ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  intro K _ _ _ W J R hW hJ hR
  obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hR
  obtain ⟨S, hSf, hSA, hS0, hS⟩ := hJ A hA hAW
  have hAR := le_of_mem_spec hB hRA
  rw [hS R hRA]
  exact ⟨spanIn_subset_of_subset (fun x hx => hAR (hSA hx)), spanIn_spanIn le_rfl S, S, hSf, hS0, rfl⟩

theorem isHomogeneousIdeal_of_locally_homogeneous_generators (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j}
    {G : TorusGrading k K j} {W : PointSpace k K} {J : IdealSheaf k K},
    (∀ R ∈ W, ∃ A S, IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ IsGeneratedOn A J S ∧ ∀ f ∈ S, IsHomogeneous G f) → G.IsHomogeneousIdeal W J := by
  intro K _ _ _ j G W J h chart hA0 hGA0 hW
  have hgen := eq_spanIn_sections_of_isLocallyGeneratedAway hB (P := IsHomogeneous G) hA0 (fun _ _ => GradingProperties.isHomogeneous_mul) (GradingProperties.isHomogeneous_one G) (fun R hR => by
    obtain ⟨A, S, hA, hGA, hRA, hGen, hH⟩ := h R (hW hR)
    obtain ⟨f, hf, g, hg, hHf, -, hfu, hgu, heq, -⟩ := hG.refine hA0 hA hGA0 hGA hR hRA
    refine ⟨f, hfu, hf, hfu.2.1, hHf, S, ?_, hH, fun R' hR' => ?_⟩
    · rw [heq]; exact fun x hx => GradingProperties.le_away A g (hGen.1 hx)
    · rw [heq, mem_spec_away_iff hB hA hg hgu.2.1] at hR'
      exact hGen.2 R' hR'.1)
  exact ⟨{x | x ∈ sections chart J ∧ IsHomogeneous G x}, fun x hx => hx.1.1, fun x hx => hx.2, hgen⟩

theorem exists_finite_homogeneous_generators (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j}
    {G : TorusGrading k K j} {W : PointSpace k K} {J : IdealSheaf k K} {A},
    IsCoherentIdeal W J → G.IsHomogeneousIdeal W J → IsNormalAffineChart A → G.IsHomogeneous A → spec A ⊆ W →
    ∃ S : Set K, S.Finite ∧ IsGeneratedOn A J S ∧ (∀ f ∈ S, IsHomogeneous G f) ∧ (∀ f ∈ S, f ≠ 0) ∧ S.Nonempty := by
  intro K _ _ _ j G W J A hJ hGJ hA hGA hW
  obtain ⟨S, hSA, hSH, hS⟩ := hGJ A hA hGA hW
  obtain ⟨S', -, hS'A, ⟨f, hfS', hf0⟩, hS'⟩ := hJ A hA hW
  obtain ⟨hN, -⟩ := hB.chart hA
  obtain ⟨T, hTS, hTf, hTeq⟩ := hB.fin_span hN hSA
  have hsec := (sections_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hSA, hS⟩).1
  have hsec' := (sections_eq_spanIn_of_isGeneratedOn hB hG hV ⟨hS'A, hS'⟩).1
  have hfT : f ∈ spanIn A T := by rw [hTeq, ← hsec, hsec']; exact subset_spanIn _ _ hfS'
  refine ⟨T \ {0}, hTf.subset Set.sdiff_subset, ⟨fun x hx => hSA (hTS hx.1), fun R hR => ?_⟩,
    fun x hx => hSH x (hTS hx.1), fun x hx => hx.2, ?_⟩
  · rw [hS R hR, ← spanIn_spanIn (le_of_mem_spec hB hR), ← hTeq, spanIn_spanIn (le_of_mem_spec hB hR)]
    exact (congrArg (fun N : Submodule R K => (N : Set K)) Submodule.span_sdiff_singleton_zero).symm
  · by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
    have e : Submodule.span A T = ⊥ := Submodule.span_eq_bot.2 fun x hx => Set.mem_singleton_iff.1 (hne hx)
    have hfT' : f ∈ Submodule.span A T := hfT
    rw [e] at hfT'
    exact hf0 ((Submodule.mem_bot _).1 hfT')

theorem eq_spanIn_of_le_of_isCoherentIdeal (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K} {R R'}, IsNormalVariety W → IsCoherentIdeal W J →
    R ∈ W → R' ∈ W → R ≤ R' → J R' = spanIn R' (J R) := by
  intro K _ _ _ W J R R' hW hJ hR hR' hle
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAW
  have hR'A := hV.chart_mem hW hAW hR' ((le_of_mem_spec hB hRA).trans hle)
  rw [hS R hRA, hS R' hR'A, spanIn_spanIn hle]

theorem isOpenSubspace_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K} (hW : IsNormalVariety W) :
    IsOpenSubspace W W := ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem pullback_eq_spanIn_of_dominates (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K} {R S}, IsNormalVariety W → R ∈ W → IsLocalSubalgebra S →
    Dominates S R → pullback W J S = spanIn S (J R) := by
  intro K _ _ _ W J R S hW hR hS hSR
  show spanIn S _ = spanIn S _
  congr 1
  ext f
  constructor
  · rintro ⟨R0, hR0, hd, hf⟩
    rw [hV.dom_eq hW hR0 hR hS hd hSR] at hf; exact hf
  · intro hf; exact ⟨R, hR, hSR, hf⟩

theorem pullback_self_eq (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K} {R}, IsNormalVariety W → IsCoherentIdeal W J → R ∈ W → pullback W J R = J R := by
  intro K _ _ _ W J R hW hJ hR
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW hR
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) ⟨le_rfl, fun _ h => h⟩]
  exact (exists_finite_generators_of_isCoherentIdeal hB hG hV (isOpenSubspace_self hV hW) hJ hR).2.1

theorem pullback_pullback (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {W W' : PointSpace k K} {J : IdealSheaf k K} {S}, IsNormalVariety W → IsNormalVariety W' →
    LiesOver W' W → IsLocalSubalgebra S → (∃ R' ∈ W', Dominates S R') → pullback W' (pullback W J) S = pullback W J S := by
  intro K _ _ _ W W' J S hW hW' hO hS ⟨R', hR', hSR'⟩
  obtain ⟨R, hR, hR'R⟩ := hO R' hR'
  obtain ⟨A, -, hRA, -⟩ := hV.pt hW' hR'
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW' hR' hS hSR', pullback_eq_spanIn_of_dominates hB hG hV hW hR (isLocalSubalgebra_of_mem_spec hB hRA) hR'R,
    pullback_eq_spanIn_of_dominates hB hG hV hW hR hS (dominates_trans hSR' hR'R), spanIn_spanIn hSR'.1]

theorem pullback_idealMul_idealAdd_idealPow (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {I J : IdealSheaf k K} {S}, IsNormalVariety W → IsLocalSubalgebra S →
    (∃ R ∈ W, Dominates S R) → pullback W (idealMul I J) S = idealMul (pullback W I) (pullback W J) S ∧
    pullback W (idealAdd I J) S = idealAdd (pullback W I) (pullback W J) S ∧ ∀ n, pullback W (idealPow I n) S = idealPow (pullback W I) n S := by
  intro K _ _ _ W I J S hW hS ⟨R, hR, hSR⟩
  have e : ∀ X : IdealSheaf k K, pullback W X S = spanIn S (X R) := fun X => pullback_eq_spanIn_of_dominates hB hG hV hW hR hS hSR
  have hP : ∀ X : IdealSheaf k K, Submodule.span S (pullback W X S) = Submodule.span S (X R) := fun X => by
    rw [e]; exact Submodule.span_eq _
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [idealMul_eq, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealMul hSR.1 I J)
  · rw [idealAdd_eq, hP, hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealAdd hSR.1 I J)
  · show pullback W (idealPow I n) S = ((Submodule.span S (pullback W I S) ^ n : Submodule S K) : Set K)
    rw [hP, e]
    exact congrArg (fun N : Submodule S K => (N : Set K)) (span_idealPow hSR.1 I n)

theorem pullback_eq_spanIn_of_le (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {W : PointSpace k K}
    {J : IdealSheaf k K} {A B : Subalgebra k K} {S : Set K} (hW : IsNormalVariety W) (hAW : spec A ⊆ W)
    (hS : ∀ Q ∈ spec A, J Q = spanIn Q S) (hAB : A ≤ B) :
    ∀ P ∈ spec B, pullback W J P = spanIn P S := by
  intro P hP
  have hPl := isLocalSubalgebra_of_mem_spec hB hP
  obtain ⟨Q, ⟨hQA, hPQ⟩, -⟩ := hB.centre hPl (hAB.trans (le_of_mem_spec hB hP))
  rw [pullback_eq_spanIn_of_dominates hB hG hV hW (hAW hQA) hPl hPQ, hS Q hQA, spanIn_spanIn hPQ.1]

theorem isCoherentIdeal_pullback (hB : ChartAxioms k) (hG : GradingProperties k) (hV : VarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
    {W W' : PointSpace k K} {J : IdealSheaf k K}, IsNormalVariety W → IsOpenSubspace W' W' →
    LiesOver W' W → IsCoherentIdeal W J → IsCoherentIdeal W' (pullback W J) ∧ (∀ π, IsCosupportedIn W J π → IsCosupportedIn W' (pullback W J) (pullback W π)) ∧
    ∀ {j} (G : TorusGrading k K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts W' → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W' (pullback W J) := by
  intro K _ _ _ W W' J hW hW' hO hJ
  refine ⟨?_, fun π hπ => ?_, fun {j} G hGW hGW' hGJ => ?_⟩
  · apply isCoherentIdeal_of_locally_generated hB hG hV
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
      ⟨fun x hx => hAB (hSA hx), pullback_eq_spanIn_of_le hB hG hV hW hAW hS hAB⟩, hS0⟩
  · intro R' hR'
    obtain ⟨A'', -, hR'A'', -⟩ := hW'.2 R' hR'
    obtain ⟨R, hR, hR'R⟩ := hO R' hR'
    have hl := isLocalSubalgebra_of_mem_spec hB hR'A''
    rw [pullback_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R, pullback_eq_spanIn_of_dominates hB hG hV hW hR hl hR'R]
    have key : ∀ y ∈ π R, y ∈ R' ∧ ∃ n : ℕ, y ^ n ∈ Submodule.span R' (spanIn R' (J R)) := fun y hy => by
      obtain ⟨hyR, n, hn⟩ := hπ R hR hy
      exact ⟨hR'R.1 hyR, n, subset_spanIn R' _ (spanIn_subset_of_le hR'R.1 _ hn)⟩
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
    exact ⟨away A'' f, S, (hB.away_chart hA'' hf hfu.2.1).1, GradingProperties.isHomogeneous_away G hGA'' hHf,
      (mem_spec_away_iff hB hA'' hf hfu.2.1).2 ⟨hR'A'', hfu⟩,
      ⟨fun x hx => hAB (hSA hx), pullback_eq_spanIn_of_le hB hG hV hW hAW hS hAB⟩, hSH⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CoherentIdeal
