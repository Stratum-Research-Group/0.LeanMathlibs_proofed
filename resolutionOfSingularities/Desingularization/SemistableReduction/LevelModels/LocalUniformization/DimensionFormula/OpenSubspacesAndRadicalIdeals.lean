import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ComplementIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ZeroLocusComplement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings Submodule
open scoped Pointwise
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem radical_radical {K : Type u} [Field K] [Algebra k K] (R : Subalgebra vk.integer K) (X : Set K) :
    radical R (radical R X) = radical R X := by
  set P : Ideal R := (Submodule.span R X).comap (Algebra.linearMap R K) with hP
  have key : ∀ x : R, (x : K) ∈ radical R X ↔ x ∈ P.radical := by
    intro x
    constructor
    · rintro ⟨-, n, hn⟩
      exact ⟨n, by simpa [hP, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span] using hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨x.2, n, by simpa [hP, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span] using hn⟩
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (radical R X) ⊆ radical R X := by
    intro x hx
    have hx' : x ∈ R := by
      first
        | exact span_subset_of_subset (by intro y hy; exact hy.1) hx
        | exact _root_.Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_subset_of_subset (by intro y hy; exact hy.1) hx
    have h1 : (⟨x, hx'⟩ : R) ∈ spanIdeal R (radical R X) := (ChartGradings.coe_mem_span_iff_mem_spanIdeal (by intro y hy; exact hy.1)).1 hx
    have h2 : spanIdeal R (radical R X) ≤ P.radical := Ideal.span_le.2 fun y hy => (key y).1 hy
    exact (key ⟨x, hx'⟩).2 (h2 h1)
  apply Set.Subset.antisymm
  · rintro f ⟨hf, n, hn⟩
    have h3 : ((⟨f, hf⟩ : R) ^ n) ∈ P.radical := (key _).1 (by simpa using hsub hn)
    exact (key ⟨f, hf⟩).2 (Ideal.mem_radical_of_pow_mem h3)
  · exact fun f hf => ⟨hf.1, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩

theorem isCoherentIdealSheaf_mul_add_pow_one (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {I J : IdealSheaf vk K}, IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsCoherentIdealSheaf W (idealMul I J) ∧ IsCoherentIdealSheaf W (idealAdd I J) ∧ (∀ n, IsCoherentIdealSheaf W (idealPow I n)) ∧ (∀ R ∈ W, radical R (radicalIdeal I R) = radicalIdeal I R) ∧
    IsCoherentIdealSheaf W oneIdeal := by
  intro K _ _ W I J hI hJ
  refine ⟨fun A hA hAW => ?_, fun A hA hAW => ?_, fun n A hA hAW => ?_, fun R _ => radical_radical (vk := vk) R (I R),
    fun A hA hAW => ?_⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, ⟨b, hb, hb0⟩, e2⟩ := hJ A hA hAW
    exact ⟨S₁ * S₂, f1.mul f2, mul_subset_of_subset s1 s2, ⟨a * b, Set.mul_mem_mul ha hb, mul_ne_zero ha0 hb0⟩,
      fun R hR => idealMul_eq_span_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    obtain ⟨S₂, f2, s2, -, e2⟩ := hJ A hA hAW
    exact ⟨S₁ ∪ S₂, f1.union f2, Set.union_subset s1 s2, ⟨a, Or.inl ha, ha0⟩, fun R hR => idealAdd_eq_span_union (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, f1, s1, ⟨a, ha, ha0⟩, e1⟩ := hI A hA hAW
    exact ⟨S₁ ^ n, finite_pow f1 n, pow_subset_of_subset s1 n, ⟨a ^ n, Set.pow_mem_pow ha, pow_ne_zero n ha0⟩,
      fun R hR => idealPow_eq_span_pow (e1 R hR) n⟩
  · exact ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 (one_mem A), ⟨1, rfl, one_ne_zero⟩,
      fun R _ => (span_one R).symm⟩

theorem isHomogeneousIdeal_mul_add_pow_radical_one (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {j}
    {G : TorusGrading vk K j} {W : ModelSpace vk K} {I J : IdealSheaf vk K},
    IsCoherentIdealSheaf W I → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsHomogeneousIdeal W (idealMul I J) ∧ G.IsHomogeneousIdeal W (idealAdd I J) ∧ (∀ n, G.IsHomogeneousIdeal W (idealPow I n)) ∧
    G.IsHomogeneousIdeal W (radicalIdeal I) ∧ G.IsHomogeneousIdeal W oneIdeal := by
  intro K _ _ j G W I J _ hI hJ
  refine ⟨fun A hA hGA hAW => ?_, fun A hA hGA hAW => ?_, fun n A hA hGA hAW => ?_, fun A hA hGA hAW => ?_,
    fun A hA hGA hAW => ?_⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    exact ⟨S₁ * S₂, mul_subset_of_subset s1 s2, isHomogeneous_of_mem_mul G h1 h2, fun R hR => idealMul_eq_span_mul (e1 R hR) (e2 R hR)⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    obtain ⟨S₂, s2, h2, e2⟩ := hJ A hA hGA hAW
    refine ⟨S₁ ∪ S₂, Set.union_subset s1 s2, fun f hf => ?_, fun R hR => idealAdd_eq_span_union (e1 R hR) (e2 R hR)⟩
    rcases hf with hf | hf
    · exact h1 f hf
    · exact h2 f hf
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    exact ⟨S₁ ^ n, pow_subset_of_subset s1 n, isHomogeneous_of_mem_pow G h1 n, fun R hR => idealPow_eq_span_pow (e1 R hR) n⟩
  · obtain ⟨S₁, s1, h1, e1⟩ := hI A hA hGA hAW
    refine ⟨{y | y ∈ radical A S₁ ∧ IsHomogeneous G y}, fun y hy => hy.1.1, fun y hy => hy.2, fun R hR => ?_⟩
    show radical R (I R) = _
    rw [e1 R hR, radical_span_eq_span_radical_of_mem_spec hB hR s1]
    exact (congrArg (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R) (radical_eq_span_homogeneous hG hGA s1 h1)).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_span_of_le (le_of_mem_spec hR) _)
  · exact ⟨{1}, Set.singleton_subset_iff.2 (one_mem A), fun f hf => ⟨0, (Set.mem_singleton_iff.1 hf) ▸ G.one⟩,
      fun R _ => (span_one R).symm⟩

theorem isCosupportedIn_mul_add_pow_radical (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {I J π : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsCosupportedIn W I π → (IsCosupportedIn W J π → IsCosupportedIn W (idealMul I J) π) ∧ IsCosupportedIn W (idealAdd I J) π ∧ IsCosupportedIn W (idealAdd J I) π ∧
    (∀ n, IsCosupportedIn W (idealPow I n) π) ∧ IsCosupportedIn W (radicalIdeal I) π ∧ IsCosupportedIn W I I := by
  intro K _ _ W I J π hW hI _ hc
  refine ⟨fun hc' R hR => ?_, fun R hR => ?_, fun R hR => ?_, fun n R hR => ?_, fun R hR => ?_, fun R hR => ?_⟩
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    obtain ⟨-, b, hb⟩ := hc' R hR hf
    refine ⟨hfR, a + b, ?_⟩
    show f ^ (a + b) ∈ (Submodule.span R (idealMul I J R) : Set K)
    rw [span_idealMul le_rfl, pow_add]
    exact Submodule.mul_mem_mul ha hb
  · exact (hc R hR).trans (radical_subset_radical_of_subset_span fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (Or.inl hx)))
  · exact (hc R hR).trans (radical_subset_radical_of_subset_span fun x hx => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (Or.inr hx)))
  · rintro f hf
    obtain ⟨hfR, a, ha⟩ := hc R hR hf
    refine ⟨hfR, a * n, ?_⟩
    rw [pow_mul]
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (Submodule.pow_mem_pow _ ha n)
  · exact (hc R hR).trans (subset_radical fun x hx => hx.1)
  · exact subset_radical (subset_of_isCoherentIdealSheaf hW hI hR)

theorem exists_idealPow_subset_of_isCosupportedIn (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J π : IdealSheaf vk K}, IsSeparatedVariety W → IsCoherentIdealSheaf W J → IsCoherentIdealSheaf W π →
    IsCosupportedIn W J π → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ W, idealPow π M R ⊆ J R := by
  intro K _ _ W J π hWv hJ hπ hc
  obtain ⟨⟨s, hsf, -, hsc, hW⟩, -⟩ := hWv
  have key : ∀ A ∈ s, ∃ N : ℕ, ∀ M ≥ N, ∀ R ∈ spec A, idealPow π M R ⊆ J R := by
    intro A hA
    have hAW : spec A ⊆ W := fun R hR => hW ▸ Set.mem_biUnion hA hR
    obtain ⟨Sπ, fπ, sπ, -, eπ⟩ := hπ A (hsc A hA) hAW
    obtain ⟨SJ, -, sJ, -, eJ⟩ := hJ A (hsc A hA) hAW
    obtain ⟨N, hN⟩ := exists_span_pow_subset_span_of_subset_radical hB fπ sπ sJ fun R hR => by
      rw [← eπ R hR, ← eJ R hR]; exact hc R (hAW hR)
    exact ⟨N, fun M hM R hR => by rw [idealPow_eq_span_pow (eπ R hR), eJ R hR]; exact hN M hM R hR⟩
  choose! N hN using key
  refine ⟨hsf.toFinset.sup N, fun M hM R hR => ?_⟩
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  exact hN A hA M ((Finset.le_sup (hsf.mem_toFinset.2 hA)).trans hM) R hRA

theorem isOpenSubspace_setOf_one_mem_and_isPrincipalAt (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {J : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W J →
    IsOpenSubspace {R ∈ W | (1 : K) ∈ J R} W ∧ IsOpenSubspace {R ∈ W | IsPrincipalAt J R} W ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | (1 : K) ∈ J R} := by
  intro K _ _ W J hW hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, h1⟩ => ?_⟩, ⟨fun R hR => hR.1, fun R ⟨hRW, g, hg⟩ => ?_⟩,
    fun G hGW hGJ R ⟨hRW, h1⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, -, -, -, e⟩ := hJ A hA hAW
    rw [e R hRA] at h1
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 h1
    obtain ⟨f1, f2, f3⟩ := prod_mem_and_mem_span_of_away_prod_le {1} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA f1 f2 (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]; exact f3 R' hle 1 (Finset.mem_singleton_self 1)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨S, hSf, -, -, e⟩ := hJ A hA hAW
    have hgS : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S := by rw [← e R hRA, hg]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ rfl
    obtain ⟨b, hb, hbU, hbS⟩ := (hB.span_loc (hB.spec_iff.1 hRA).2).1 hgS
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ IsUnitIn R c ∧ c * s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {g} := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by rw [← hg, e R hRA]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (hSf.mem_toFinset.1 hs))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_mem_span_of_away_prod_le {g} (fun _ => b) S (fun t ht => by rw [Finset.mem_singleton] at ht; subst ht; exact ⟨hb, hbU, hbS⟩)
    obtain ⟨q1, q2, q3⟩ := prod_mem_and_mem_span_of_away_prod_le hSf.toFinset c {g} hc
    have le1 := away_le_away_mul (A := A) p2.2.1 q1 q2.2.1
    have le2 := away_le_away_mul (A := A) q2.2.1 p1 p2.2.1
    rw [mul_comm] at le2
    have hU : IsUnitIn R ((∏ t ∈ {g}, (fun _ => b) t) * ∏ t ∈ hSf.toFinset, c t) :=
      ⟨mul_mem p2.1 q2.1, mul_ne_zero p2.2.1 q2.2.1, by rw [mul_inv]; exact mul_mem p2.2.2 q2.2.2⟩
    obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA (mul_mem p1 q1) hU (fun R' => IsPrincipalAt J R')
      fun R' hR'A hle => ⟨g, by
        rw [e R' hR'A]
        apply Set.Subset.antisymm
        · exact span_subset_span_of_le_of_subset le_rfl fun s hs => q3 R' (le2.trans hle) s (hSf.mem_toFinset.2 hs)
        · exact span_subset_span_of_le_of_subset le_rfl (Set.singleton_subset_iff.2 (p3 R' (le1.trans hle) g (Finset.mem_singleton_self g)))⟩
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨S, -, hS, e⟩ := hGJ A hA hGA hAW
    rw [e R hRA] at h1
    obtain ⟨h, hh, hhom, hhU, hhS⟩ := hG.denom hGA hRA hS ⟨0, G.one⟩ h1
    obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA hh hhU (fun R' => (1 : K) ∈ J R') fun R' hR'A hle => by
      rw [e R' hR'A]
      exact mem_span_of_mul_mem_span_of_inv_mem hhU.2.1 (hle (Algebra.subset_adjoin (Or.inr rfl)))
        (span_subset_span_of_le_of_subset ((le_away A h).trans hle) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _) hhS)
    exact ⟨_, c1, isHomogeneousSubalgebra_away hG hGA hhom, c2, c3⟩

theorem isOpenSubspace_setOf_subset (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K}
    {I J : IdealSheaf vk K}, IsOpenSubspace W W → IsCoherentIdealSheaf W I → IsCoherentIdealSheaf W J →
    IsOpenSubspace {R ∈ W | I R ⊆ J R} W ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsHomogeneousIdeal W I → G.IsHomogeneousIdeal W J → G.IsCoveredByHomogeneousCharts {R ∈ W | I R ⊆ J R} := by
  intro K _ _ W I J hW hI hJ
  refine ⟨⟨fun R hR => hR.1, fun R ⟨hRW, hle⟩ => ?_⟩, fun G hGW hGI hGJ R ⟨hRW, hle⟩ => ?_⟩
  · obtain ⟨A, hA, hRA, hAW⟩ := hW.2 R hRW
    obtain ⟨SI, hSf, -, -, eI⟩ := hI A hA hAW
    obtain ⟨SJ, -, -, -, eJ⟩ := hJ A hA hAW
    have hs : ∀ s ∈ hSf.toFinset, ∃ c, c ∈ A ∧ IsUnitIn R c ∧ c * s ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A SJ := fun s hs =>
      (hB.span_loc (hB.spec_iff.1 hRA).2).1 (by
        rw [← eJ R hRA]; exact hle (by rw [eI R hRA]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (hSf.mem_toFinset.1 hs)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_mem_span_of_away_prod_le hSf.toFinset c SJ hc
    obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eI R' hR'A, eJ R' hR'A]; exact span_subset_span_of_le_of_subset le_rfl fun s hs => p3 R' hle' s (hSf.mem_toFinset.2 hs)
    exact ⟨_, c1, c2, c3⟩
  · obtain ⟨A, hA, hGA, hRA, hAW⟩ := hGW R hRW
    obtain ⟨SI, sI, hI', eI⟩ := hGI A hA hGA hAW
    obtain ⟨SJ, -, hJ', eJ⟩ := hGJ A hA hGA hAW
    obtain ⟨S0, hS0f, -, -, eI0⟩ := hI A hA hAW
    have hfg : ∃ T' : Set K, T'.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A T' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A SI := ⟨S0, hS0f, by
      ext x
      rw [hB.span_local, hB.span_local]
      exact forall₂_congr fun R' hR' => by rw [← eI0 R' hR', eI R' hR']⟩
    obtain ⟨T, hTS, hTf, hTspan⟩ := hB.fin_span hfg sI
    have eT : ∀ R' ∈ spec A, I R' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R' T := fun R' hR' => by
      rw [eI R' hR', ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_span_of_le (le_of_mem_spec hR') SI, ← hTspan, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_span_of_le (le_of_mem_spec hR')]
    have hs : ∀ t ∈ hTf.toFinset, ∃ c, c ∈ A ∧ IsHomogeneous G c ∧ IsUnitIn R c ∧ c * t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A SJ := fun t ht =>
      hG.denom hGA hRA hJ' (hI' t (hTS (hTf.mem_toFinset.1 ht))) (by
        rw [← eJ R hRA]; exact hle (by rw [eT R hRA]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.subset_span _ _ (hTf.mem_toFinset.1 ht)))
    choose! c hc using hs
    obtain ⟨p1, p2, p3⟩ := prod_mem_and_mem_span_of_away_prod_le hTf.toFinset c SJ fun t ht => ⟨(hc t ht).1, (hc t ht).2.2⟩
    obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA p1 p2 (fun R' => I R' ⊆ J R') fun R' hR'A hle' => by
      rw [eT R' hR'A, eJ R' hR'A]; exact span_subset_span_of_le_of_subset le_rfl fun t ht => p3 R' hle' t (hTf.mem_toFinset.2 ht)
    exact ⟨_, c1, isHomogeneousSubalgebra_away hG hGA (isHomogeneous_prod G _ c fun t ht => (hc t ht).2.1), c2, c3⟩

theorem exists_radical_eq_complementIdeal_of_isOpenSubspace (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) (hComplementOfOpenIsZeroLocus : ComplementOfOpenIsZeroLocus vk) : ∀ {K : Type u} [Field K] [Algebra k K] {V W : ModelSpace vk K},
    IsSeparatedVariety W → IsOpenSubspace V W → V.Nonempty →
    let I : IdealSheaf vk K := fun R => {f | f ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → f ∈ nonunitsIn R'}
    (∃ J, IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, radical R (J R) = I R) ∧ (∀ R ∈ W, (1 : K) ∈ I R ↔ R ∈ V) ∧
    ∀ {j} (G : TorusGrading vk K j), G.IsCoveredByHomogeneousCharts W → G.IsCoveredByHomogeneousCharts V → G.IsHomogeneousIdeal W I ∧
      ∃ J, IsCoherentIdealSheaf W J ∧ G.IsHomogeneousIdeal W J ∧ ∀ R ∈ W, radical R (J R) = I R := by
  intro K _ _ V W hW hVW hVne I
  have htop : (⊤ : Subalgebra vk.integer K) ∈ V := by
    obtain ⟨R₀, hR₀⟩ := hVne
    obtain ⟨A₀, hA₀, -, hA₀V⟩ := hVW.2 R₀ hR₀
    exact hA₀V (hB.top hA₀.2.1)
  refine ⟨(hComplementOfOpenIsZeroLocus hW hVW hVne).1, fun R hRW => ?_, fun G hGW hGV => ⟨fun A hA hGA hAW => ?_, (hComplementOfOpenIsZeroLocus hW hVW hVne).2 G hGW hGV⟩⟩
  · have hiff : (1 : K) ∈ I R ↔ (1 : K) ∈ R ∧ ∀ R' ∈ W, R ≤ R' → R' ∉ V → (1 : K) ∈ nonunitsIn R' := Iff.rfl
    rw [hiff]
    constructor
    · rintro ⟨-, h1⟩
      by_contra hRV
      exact (h1 R hRW le_rfl hRV).2 (isUnitIn_one R)
    · intro hRV
      refine ⟨one_mem _, fun R' hR'W hRR' hR'V => absurd ?_ hR'V⟩
      obtain ⟨A, -, hRA, hAV⟩ := hVW.2 R hRV
      exact hAV (hV.chart_mem hW (hAV.trans hVW.1) hR'W ((le_of_mem_spec hRA).trans hRR'))
  · have hcov : ∀ R' ∈ spec A, R' ∈ V → ∃ h ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (away A h) ⊆ V}, IsUnitIn R' h :=
      fun R' hR' hV' => by
        obtain ⟨f, hf, hfh, hfU, hsub, -⟩ := hV.basis_inv hGV hV' hA hGA hR'
        exact ⟨f, ⟨hf, hfh, hsub⟩, hfU⟩
    have hTA : {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (away A h) ⊆ V} ⊆ A := fun x hx => hx.1
    have hTh : ∀ t ∈ {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (away A h) ⊆ V}, IsHomogeneous G t := fun x hx => hx.2.1
    refine ⟨{y | y ∈ radical A {h | h ∈ A ∧ IsHomogeneous G h ∧ spec (away A h) ⊆ V} ∧ IsHomogeneous G y}, fun y hy => hy.1.1,
      fun y hy => hy.2, fun R hR => ?_⟩
    exact (complementIdeal_eq_radical_span hB hV hW hA hAW (by intro x hx; exact ⟨hx.1, hx.2.2⟩) hcov hR).trans ((radical_span_eq_span_radical_of_mem_spec hB hR hTA).trans
      ((congrArg (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R) (radical_eq_span_homogeneous hG hGA hTA hTh)).trans (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.span_span_of_le (le_of_mem_spec hR) _)))

theorem exists_radical_eq_closureIdeal_and_isOpenSubspace (hB : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (hV : VarietyProperties vk) (hComplementOfOpenIsZeroLocus : ComplementOfOpenIsZeroLocus vk) : ∀ {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {ξ},
    IsSeparatedVariety W → ξ ∈ W → ξ ≠ ⊤ →
    (∃ J, IsCoherentIdealSheaf W J ∧ ∀ R ∈ W, radical R (J R) = {f | f ∈ R ∧ (R ≤ ξ → f ∈ nonunitsIn ξ)}) ∧ IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W := by
  intro K _ _ W ξ hW hξW hne
  have hopen : IsOpenSubspace {R ∈ W | ¬ R ≤ ξ} W := by
    refine ⟨fun R hR => hR.1, fun R ⟨hRW, hRξ⟩ => ?_⟩
    obtain ⟨⟨s, -, -, hsc, hWs⟩, -⟩ := hW
    have hR' := hRW
    rw [hWs] at hR'
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.1 hR'
    have hA := hsc A hAs
    have hAW : spec A ⊆ W := fun R' hR' => hWs ▸ Set.mem_biUnion hAs hR'
    by_cases hAξ : A ≤ ξ
    · obtain ⟨a, ha, haξ, haU⟩ := exists_isUnitIn_not_isUnitIn_of_not_le hB hAξ hRA hRξ
      obtain ⟨c1, c2, c3⟩ := isAffineChart_away_and_spec_away_subset hB hA hAW hRA ha haU (fun R' => ¬ R' ≤ ξ) fun R' _ hle hR'ξ =>
        haξ ⟨hAξ ha, haU.2.1, hR'ξ (hle (Algebra.subset_adjoin (Or.inr rfl)))⟩
      exact ⟨_, c1, c2, c3⟩
    · exact ⟨A, hA, hRA, fun R' hR' => ⟨hAW hR', fun h => hAξ ((le_of_mem_spec hR').trans h)⟩⟩
  refine ⟨?_, hopen⟩
  have htop : (⊤ : Subalgebra vk.integer K) ∈ W := by
    obtain ⟨⟨s, -, -, hsc, hWs⟩, -⟩ := hW
    have hξ' := hξW
    rw [hWs] at hξ'
    obtain ⟨A, hAs, -⟩ := Set.mem_iUnion₂.1 hξ'
    exact hWs ▸ Set.mem_biUnion hAs (hB.top (hsc A hAs).2.1)
  obtain ⟨J, hJ, hrad⟩ := (hComplementOfOpenIsZeroLocus hW hopen ⟨⊤, htop, fun h => hne (top_le_iff.mp h)⟩).1
  refine ⟨J, hJ, fun R hR => (hrad R hR).trans ?_⟩
  ext f
  constructor
  · rintro ⟨hfR, h⟩
    exact ⟨hfR, fun hRξ => h ξ hξW hRξ fun hm => hm.2 le_rfl⟩
  · rintro ⟨hfR, h⟩
    refine ⟨hfR, fun R' hR'W hRR' hR'V => ?_⟩
    have hR'ξ : R' ≤ ξ := by
      by_contra hn
      exact hR'V ⟨hR'W, hn⟩
    exact ⟨hRR' hfR, fun hU => (h (hRR'.trans hR'ξ)).2 ⟨hR'ξ hU.1, hU.2.1, hR'ξ hU.2.2⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheaves
