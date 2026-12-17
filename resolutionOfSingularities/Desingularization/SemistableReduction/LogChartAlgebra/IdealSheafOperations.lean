import Desingularization.SemistableReduction.LogChartAlgebra.NonunitLocus
namespace Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings Submodule
open scoped Pointwise
universe u
variable (k : Type u) [Field k]

theorem isIdealSheaf_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsCoherentIdeal W (mulIdeal I J) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W (addIdeal I J) ∧ (∀ n, Desingularization.LogRegularModels.IsCoherentIdeal W (powIdeal I n)) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W (radicalIdeal I) ∧ Desingularization.LogRegularModels.IsCoherentIdeal W oneIdeal := by
  intro K _ _ W I J hI hJ
  refine ⟨fun A hA hAW => ?_, fun A hA hAW => ?_, fun n A hA hAW => ?_, fun A hA hAW => ?_, fun A hA hAW => ?_⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, ⟨b, hb, hb0⟩, e2⟩ := hJ A hA hAW
    exact ⟨S₁ * S₂, f1.mul f2, mul_subset_of_subset s1 s2, ⟨a * b, Set.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩,
      fun R hR => mulIdeal_eq_spanIn_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, -, e2⟩ := hJ A hA hAW
    exact ⟨S₁ ∪ S₂, f1.union f2, Set.union_subset s1 s2, ⟨a, Or.inl ha, ha0⟩, fun R hR => addIdeal_eq_spanIn_union (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    exact ⟨S₁ ^ n, finite_pow f1 n, pow_subset_of_subset s1 n, ⟨a ^ n, Set.pow_mem_pow ha, pow_ne_zero n ha0⟩,
      fun R hR => powIdeal_eq_spanIn_pow (e1 R hR) n⟩
  · obtain ⟨S₁, -, s1, nz, e1⟩ := hI A hA hAW
    obtain ⟨S, fS, sS, nzS, eS⟩ := exists_finite_generators_rad hB hA s1 nz
    exact ⟨S, fS, sS, nzS, fun R hR => by show Desingularization.LogRegularModels.radical R (I R) = _; rw [e1 R hR, eS R hR]⟩
  · exact ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
      fun R _ => (spanIn_singleton_one R).symm⟩

theorem isInvariantIdeal_mulIdeal_addIdeal_powIdeal (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : Desingularization.LogRegularModels.TorusGrading k K j} {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K},
    Desingularization.LogRegularModels.IsCoherentIdeal W I → G.IsInvariantIdeal W I → G.IsInvariantIdeal W J → G.IsInvariantIdeal W (mulIdeal I J) ∧ G.IsInvariantIdeal W (addIdeal I J) ∧ (∀ n, G.IsInvariantIdeal W (powIdeal I n)) ∧
    G.IsInvariantIdeal W (radicalIdeal I) ∧ G.IsInvariantIdeal W oneIdeal := by
  intro K _ _ j G W I J _ hI hJ
  refine ⟨fun A hA hGA hAW => ?_, fun A hA hGA hAW => ?_, fun n A hA hGA hAW => ?_, fun A hA hGA hAW => ?_,
    fun A hA hGA hAW => ?_⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    exact ⟨S₁ * S₂, mul_subset_of_subset s1 s2, isHomogeneous_of_mem_mul G h1 h2, fun R hR => mulIdeal_eq_spanIn_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    refine ⟨S₁ ∪ S₂, Set.union_subset s1 s2, fun f hf => ?_, fun R hR => addIdeal_eq_spanIn_union (e1 R hR) (e2 R hR)⟩
    rcases hf with hf | hf
    · exact h1 f hf
    · exact h2 f hf
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    exact ⟨S₁ ^ n, pow_subset_of_subset s1 n, isHomogeneous_of_mem_pow G h1 n, fun R hR => powIdeal_eq_spanIn_pow (e1 R hR) n⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    refine ⟨{y | y ∈ Desingularization.LogRegularModels.radical A S₁ ∧ IsHomogeneous G y}, fun y hy => hy.1.1, fun y hy => hy.2, fun R hR => ?_⟩
    show Desingularization.LogRegularModels.radical R (I R) = _
    rw [e1 R hR, rad_spanIn_eq_of_mem_spec hB hR s1]
    exact (congrArg (Desingularization.LogRegularModels.spanIn R) (rad_eq_spanIn_homogeneous hG hGA s1 h1)).trans (spanIn_spanIn_of_le (le_of_mem_spec hR) _)
  · exact ⟨{1}, Set.singleton_subset_iff.2 (one_mem A), fun f hf => ⟨0, (Set.mem_singleton_iff.1 hf) ▸ G.one⟩,
      fun R _ => (spanIn_singleton_one R).symm⟩

theorem isCosupportedIn_mulIdeal_addIdeal_powIdeal_radicalIdeal (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {I J π : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsCosupportedIn W I π → (Desingularization.LogRegularModels.IsCosupportedIn W J π → Desingularization.LogRegularModels.IsCosupportedIn W (mulIdeal I J) π) ∧ Desingularization.LogRegularModels.IsCosupportedIn W (addIdeal I J) π ∧ Desingularization.LogRegularModels.IsCosupportedIn W (addIdeal J I) π ∧
    (∀ n, Desingularization.LogRegularModels.IsCosupportedIn W (powIdeal I n) π) ∧ Desingularization.LogRegularModels.IsCosupportedIn W (radicalIdeal I) π ∧ Desingularization.LogRegularModels.IsCosupportedIn W I I := by
  intro K _ _ W I J π hW hI _ hc
  refine ⟨fun hc' R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun n R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    obtain ⟨-, b, hb⟩ := hc' R hR hf
    refine ⟨hfR, a + b, ?_⟩
    show f ^ (a + b) ∈ (span R (mulIdeal I J R) : Set K)
    rw [span_mulIdeal le_rfl, pow_add]
    exact Submodule.mul_mem_mul ha hb
  · exact (hc R hR).trans (rad_mono fun x hx => subset_spanIn _ _ (subset_spanIn _ _ (Or.inl hx)))
  · exact (hc R hR).trans (rad_mono fun x hx => subset_spanIn _ _ (subset_spanIn _ _ (Or.inr hx)))
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    refine ⟨hfR, a * n, ?_⟩
    rw [pow_mul]
    exact subset_spanIn _ _ (Submodule.pow_mem_pow _ ha n)
  · exact (hc R hR).trans (subset_rad fun x hx => hx.1)
  · exact subset_rad (subset_of_isIdealSheaf hW hI hR)

theorem exists_powIdeal_subset_of_isCosupportedIn (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J π : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsCoherentIdeal W J → Desingularization.LogRegularModels.IsCoherentIdeal W π →
    Desingularization.LogRegularModels.IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, powIdeal π M R ⊆ J R := by
  intro K _ _ W J π hWv hJ hπ hc
  obtain ⟨⟨s, hsf, -, hsc, hW⟩, -⟩ := hWv
  have key : ∀ A ∈ s, ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ Desingularization.LogRegularModels.spec A, powIdeal π M R ⊆ J R := by
    intro A hA
    have hAW : Desingularization.LogRegularModels.spec A ⊆ W := fun R hR => hW ▸ Set.mem_biUnion hA hR
    obtain ⟨Sπ, fπ, sπ, -, eπ⟩ := hπ A (hsc A hA) hAW
    obtain ⟨SJ, -, sJ, -, eJ⟩ := hJ A (hsc A hA) hAW
    obtain ⟨N, hN⟩ := exists_spanIn_pow_subset_of_subset_rad hB fπ sπ sJ fun R hR => by
      rw [← eπ R hR, ← eJ R hR]; exact hc R (hAW hR)
    exact ⟨N, fun M hM R hR => by rw [powIdeal_eq_spanIn_pow (eπ R hR), eJ R hR]; exact hN M hM R hR⟩
  choose! N hN using key
  refine ⟨hsf.toFinset.sup N, fun M hM R hR => ?_⟩
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hN A hA M ((Finset.le_sup (hsf.mem_toFinset.2 hA)).trans hM) R hRA

theorem isOpenIn_setOf_one_mem (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | (1 : K) ∈ J R} W ∧ Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts {R ∈ W | (1 : K) ∈ J R} := by
  intro K _ _ W J hW hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, h1⟩ => ?_⟩, ⟨fun R hR => hR.1, fun R ⟨hRW, g, hg⟩ => ?_⟩,
    fun G hGW hGJ R ⟨hRW, h1⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, -, -, -, e⟩ := hJ A hA hAW
    rw [e R hRA] at h1
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 h1
    obtain ⟨f1, f2, f3⟩ := prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le {1} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA f1 f2 (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]; exact f3 R' hle 1 (Finset.mem_singleton_self 1)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, hSf, -, -, e⟩ := hJ A hA hAW
    have hgS : g ∈ Desingularization.LogRegularModels.spanIn R S := by rw [← e R hRA, hg]; exact subset_spanIn _ _ rfl
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 hgS
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ Desingularization.LogRegularModels.IsUnitIn R c ∧ c * s ∈ Desingularization.LogRegularModels.spanIn A {g} := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by rw [← hg, e R hRA]; exact subset_spanIn _ _ (hSf.mem_toFinset.1 hs))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le {g} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨q1, q2, q3⟩ := prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le hSf.toFinset c {g} hc
    have le1 := away_le_away_mul (A := A) p2.2.1 q1 q2.2.1
    have le2 := away_le_away_mul (A := A) q2.2.1 p1 p2.2.1
    rw [mul_comm] at le2
    have hU : Desingularization.LogRegularModels.IsUnitIn R ((∏ t ∈ {g}, (fun _ => b) t) * ∏ t ∈ hSf.toFinset, c t) :=
      ⟨mul_mem p2.1 q2.1, mul_ne_zero p2.2.1 q2.2.1, by rw [mul_inv]; exact mul_mem p2.2.2 q2.2.2⟩
    obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA (mul_mem p1 q1) hU (fun R' => IsPrincipalAt J R')
      fun R' hR'A hle => ⟨g, by
        rw [e R' hR'A]
        apply Set.Subset.antisymm
        · exact spanIn_subset_spanIn_of_le le_rfl fun s hs => q3 R' (le2.trans hle) s (hSf.mem_toFinset.2 hs)
        · exact spanIn_subset_spanIn_of_le le_rfl (Set.singleton_subset_iff.2 (p3 R' (le1.trans hle) g (Finset.mem_singleton_self g)))⟩
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨S, -, hS, e⟩ := hGJ A hA hGA hAW
    rw [e R hRA] at h1
    obtain ⟨h, hh, hhom, hhU, hhS⟩ := hG.denom hGA hRA hS ⟨0, G.one⟩ h1
    obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA hh hhU (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]
      exact mem_spanIn_of_mul_mem hhU.2.1 (hle (Algebra.subset_adjoin (Or.inr rfl)))
        (spanIn_subset_spanIn_of_le ((le_away A h).trans hle) (subset_spanIn _ _) hhS)
    exact ⟨_, c1, inv_away_of_isHomogeneous hG hGA hhom, c2, c3⟩

theorem isOpenIn_setOf_subset (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K}
    {I J : Desingularization.LogRegularModels.IdealSheaf k K}, Desingularization.LogRegularModels.IsOpenSubspace W W → Desingularization.LogRegularModels.IsCoherentIdeal W I → Desingularization.LogRegularModels.IsCoherentIdeal W J →
    Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsInvariantIdeal W I → G.IsInvariantIdeal W J → G.IsCoveredByInvariantCharts {R ∈ W | I R ⊆ J R} := by
  intro K _ _ W I J hW hI hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, hle⟩ => ?_⟩, fun G hGW hGI hGJ R ⟨hRW, hle⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨SI, hSf, -, -, eI⟩ := hI A hA hAW
    obtain ⟨SJ, -, -, -, eJ⟩ := hJ A hA hAW
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ Desingularization.LogRegularModels.IsUnitIn R c ∧ c * s ∈ Desingularization.LogRegularModels.spanIn A SJ := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by
        rw [← eJ R hRA]; exact hle (by rw [eI R hRA]; exact subset_spanIn _ _ (hSf.mem_toFinset.1 hs)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le hSf.toFinset c SJ hc
    obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eI R' hR'A, eJ R' hR'A]; exact spanIn_subset_spanIn_of_le le_rfl fun s hs => p3 R' hle' s (hSf.mem_toFinset.2 hs)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨SI, sI, hI', eI⟩ := hGI A hA hGA hAW
    obtain ⟨SJ, -, hJ', eJ⟩ := hGJ A hA hGA hAW
    obtain ⟨T, hTS, hTf, hTspan⟩ := hB.fin_span (hB.chart hA).1 sI
    have eT : ∀ R' ∈ Desingularization.LogRegularModels.spec A, I R' = Desingularization.LogRegularModels.spanIn R' T := fun R' hR' => by
      rw [eI R' hR', ← spanIn_spanIn_of_le (le_of_mem_spec hR') SI, ← hTspan, spanIn_spanIn_of_le (le_of_mem_spec hR')]
    have hs : ∀ t ∈ hTf.toFinset, ∃ c, c ∈ A ∧ IsHomogeneous G c ∧ Desingularization.LogRegularModels.IsUnitIn R c ∧ c * t ∈ Desingularization.LogRegularModels.spanIn A SJ := fun t ht =>
      hG.denom hGA hRA hJ' (hI' t (hTS (hTf.mem_toFinset.1 ht))) (by
        rw [← eJ R hRA]; exact hle (by rw [eT R hRA]; exact subset_spanIn _ _ (hTf.mem_toFinset.1 ht)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_isUnitIn_prod_and_mem_spanIn_of_away_le hTf.toFinset c SJ fun t ht => ⟨(hc t ht).1, (hc t ht).2.2⟩
    obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eT R' hR'A, eJ R' hR'A]; exact spanIn_subset_spanIn_of_le le_rfl fun t ht => p3 R' hle' t (hTf.mem_toFinset.2 ht)
    exact ⟨_, c1, inv_away_of_isHomogeneous hG hGA (isHomogeneous_prod G _ c fun t ht => (hc t ht).2.1), c2, c3⟩

theorem isIdealSheaf_compl_of_isOpenIn (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {V W : Desingularization.LogRegularModels.Model k K},
    Desingularization.LogRegularModels.IsNormalVariety W → Desingularization.LogRegularModels.IsOpenSubspace V W → V.Nonempty →
    let I : Desingularization.LogRegularModels.IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ Desingularization.LogRegularModels.nonUnits R'}
    Desingularization.LogRegularModels.IsCoherentIdeal W I ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : Desingularization.LogRegularModels.TorusGrading k K j), G.IsCoveredByInvariantCharts W → G.IsCoveredByInvariantCharts V → G.IsInvariantIdeal W I := by
  intro K _ _ V W hW hVW hVne I
  have htop : (⊤ : Subalgebra k K) ∈ V := by
    obtain ⟨R₀, hR₀⟩ := hVne
    obtain ⟨A₀, hA₀, -, hA₀V⟩ := hVW.2 R₀ hR₀
    exact hA₀V (hB.top hA₀.2.1)
  refine ⟨fun A hA hAW => ?_, fun R hRW => ?_, fun G _ hGV A hA hGA hAW => ?_⟩
  · have hcov : ∀ R' ∈ Desingularization.LogRegularModels.spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V}, Desingularization.LogRegularModels.IsUnitIn R' h := fun R' hR' hV' => by
      obtain ⟨f, hf, hfU, hsub⟩ := hV.basis hVW hV' hA hR'
      exact ⟨f, ⟨hf, hsub⟩, hfU⟩
    obtain ⟨h, hhT, hhU⟩ := hcov ⊤ (hB.top hA.2.1) htop
    obtain ⟨S, fS, sS, nzS, eS⟩ := exists_finite_generators_rad hB hA (T := {h | h ∈ A ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V}) (fun x hx => hx.1)
      ⟨h, hhT, hhU.2.1⟩
    exact ⟨S, fS, sS, nzS, fun R hR => (setOf_mem_nonU_outside_eq_rad_spanIn hB hV hW hA hAW (fun x hx => hx) hcov hR).trans (eS R hR)⟩
  · have hiff : (1 : K) ∈ I R ↔ (1 : K) ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → (1 : K) ∈ Desingularization.LogRegularModels.nonUnits R' := Iff.rfl
    rw [hiff]
    constructor
    · rintro ⟨-, h1⟩
      by_contra hRV
      exact (h1 R hRW le_rfl hRV).2 (isU_one R)
    · intro hRV
      refine ⟨one_mem _, fun R' hR'W hRR' hR'V => absurd ?_ hR'V⟩
      obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hRV
      exact hAV (hV.chart_mem hW (hAV.trans hVW.1) hR'W ((le_of_mem_spec hRA).trans hRR'))
  · have hcov : ∀ R' ∈ Desingularization.LogRegularModels.spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V}, Desingularization.LogRegularModels.IsUnitIn R' h :=
      fun R' hR' hV' => by
        obtain ⟨f, hf, hfh, hfU, hsub, -⟩ := hV.basis_inv hGV hV' hA hGA hR'
        exact ⟨f, ⟨hf, hfh, hsub⟩, hfU⟩
    have hTA : {h | h ∈ A ∧ IsHomogeneous G h ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V} ⊆ A := fun x hx => hx.1
    have hTh : ∀ t ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V}, IsHomogeneous G t := fun x hx => hx.2.1
    refine ⟨{y | y ∈ Desingularization.LogRegularModels.radical A {h | h ∈ A ∧ IsHomogeneous G h ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V} ∧ IsHomogeneous G y}, fun y hy => hy.1.1,
      fun y hy => hy.2, fun R hR => ?_⟩
    exact (setOf_mem_nonU_outside_eq_rad_spanIn hB hV hW hA hAW (fun x (hx : x ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ Desingularization.LogRegularModels.spec (away A h) ⊆ V}) =>
      ⟨hx.1, hx.2.2⟩) hcov hR).trans ((rad_spanIn_eq_of_mem_spec hB hR hTA).trans
      ((congrArg (Desingularization.LogRegularModels.spanIn R) (rad_eq_spanIn_homogeneous hG hGA hTA hTh)).trans (spanIn_spanIn_of_le (le_of_mem_spec hR) _)))

theorem isIdealSheaf_closure_and_isOpenIn_compl (hB : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (hV : NormalVarietyProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {ξ},
    Desingularization.LogRegularModels.IsNormalVariety W → ξ ∈ W → ξ ≠ ⊤ →
    Desingularization.LogRegularModels.IsCoherentIdeal W (fun R => {f | f ∈ R ∧ (R ≤ ξ → f ∈ Desingularization.LogRegularModels.nonUnits ξ)}) ∧ Desingularization.LogRegularModels.IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W := by
  intro K _ _ W ξ hW hξW hne
  refine ⟨fun A hA hAW => ?_, fun R hR => hR.1, fun R ⟨hRW, hRξ⟩ => ?_⟩
  · by_cases hAξ : A ≤ ξ
    · have hξA : ξ ∈ Desingularization.LogRegularModels.spec A := hV.chart_mem hW hAW hξW hAξ
      have hP : ∃ a ∈ {a | a ∈ A ∧ ¬ Desingularization.LogRegularModels.IsUnitIn ξ a}, a ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hne
        rw [eq_top_iff]
        intro x _
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
        have hbU : Desingularization.LogRegularModels.IsUnitIn ξ b := by
          by_contra hnb; exact hb0 (hc b ⟨hb, hnb⟩)
        rw [div_eq_mul_inv]
        exact mul_mem (hAξ ha) hbU.2.2
      obtain ⟨S, fS, sS, nzS, eS⟩ := exists_finite_spanIn_eq hB hA (by intro a ha; exact ha.1) hP
      exact ⟨S, fS, sS, nzS, fun R hR => (setOf_mem_nonU_eq_spanIn_not_isU hB hAξ hξA hR).trans (eS R hR)⟩
    · refine ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
        fun R hR => ?_⟩
      rw [spanIn_singleton_one]
      ext f
      exact ⟨fun h => h.1, fun h => ⟨h, fun hRξ => absurd ((le_of_mem_spec hR).trans hRξ) hAξ⟩⟩
  · obtain ⟨⟨s, -, -, hsc, hWs⟩, -⟩ := hW
    have hR' := hRW
    rw [hWs] at hR'
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hA := hsc A hAs
    have hAW : Desingularization.LogRegularModels.spec A ⊆ W := fun R' hR' => hWs ▸ Set.mem_biUnion hAs hR'
    by_cases hAξ : A ≤ ξ
    · obtain ⟨a, ha, haξ, haU⟩ := exists_mem_not_isU_isU_of_not_le hB hAξ hRA hRξ
      obtain ⟨c1, c2, c3⟩ := isChart_away_mem_spec_subset_of_isUnitIn hB hA hAW hRA ha haU (fun R' => ¬ R' ≤ ξ) fun R' _ hle hR'ξ =>
        haξ ⟨hAξ ha, haU.2.1, hR'ξ (hle (Algebra.subset_adjoin (Or.inr rfl)))⟩
      exact ⟨_, c1, c2, c3⟩
    · exact ⟨A, hA, hRA, fun R' hR' => ⟨hAW hR', fun h => hAξ ((le_of_mem_spec hR').trans h)⟩⟩

end Desingularization.SemistableReduction.BirationalAlgebra.IdealSheaves
