import Desingularization.WeakFactorization.QuotientsAsBlowups.QuotientInNormalizedBlowup
import Desingularization.WeakFactorization.QuotientsAsBlowups.NormalizedBlowupInQuotient
import Desingularization.WeakFactorization.QuotientsAsBlowups.IntegralOverWeightedGenerators
import Desingularization.WeakFactorization.BirationalCobordism.ChartsHaveHomogeneousUnit
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.QuotientsAsBlowups

universe u

variable (k : Type u) [Field k]

section
variable {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

private theorem exists_homogeneous_finset_generators {k L : Type u} [Field k] [Field L] [Algebra k L]
    (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1) (A : Subalgebra k L) (hfg : A.FG)
    (hinv : G.IsInvariant A) :
    ∃ T : Finset L, A = Algebra.adjoin k (T : Set L) ∧ ∀ y ∈ T, ∃ δ : ℤ, y ∈ G.pc (fun _ => δ) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have key : ∀ x ∈ A, ∃ Dg : Finset (Fin 1 → ℤ), ∃ μ : (Fin 1 → ℤ) → L,
      (∀ l, μ l ∈ G.pc l ∧ μ l ∈ A) ∧ ∑ l ∈ Dg, μ l = x := by
    intro x hx
    have hx' : x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hinv (show x ∈ Subalgebra.toSubmodule A from hx)
    obtain ⟨Dg, hDg⟩ := Submodule.mem_iSup_iff_exists_finset.1 hx'
    obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hDg
    exact ⟨Dg, fun l => (μ l : L), fun l => Submodule.mem_inf.1 (μ l).2, hμ⟩
  have hsA : ∀ x ∈ s, x ∈ A := by
    intro x hx
    rw [← hs]
    exact Algebra.subset_adjoin (Finset.mem_coe.2 hx)
  choose! Dg μ hμ hsum using fun x (hx : x ∈ s) => key x (hsA x hx)
  refine ⟨s.biUnion (fun x => (Dg x).image (μ x)), le_antisymm ?_ ?_, ?_⟩
  · rw [← hs]
    refine Algebra.adjoin_le fun x hx => ?_
    have hx' : x ∈ s := Finset.mem_coe.1 hx
    rw [← hsum x hx']
    refine Subalgebra.sum_mem _ fun l hl => Algebra.subset_adjoin ?_
    exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨x, hx', Finset.mem_image.2 ⟨l, hl, rfl⟩⟩)
  · refine Algebra.adjoin_le fun y hy => ?_
    obtain ⟨x, hx, hy'⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hy)
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy'
    exact (hμ x hx l).2
  · intro y hy
    obtain ⟨x, hx, hy'⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy'
    have hl : (fun _ : Fin 1 => l 0) = l := funext fun i => by rw [Fin.fin_one_eq_zero i]
    exact ⟨l 0, hl ▸ (hμ x hx l).1⟩

private theorem exists_common_degree_bound {k L : Type u} [Field k] [Field L] [Algebra k L]
    (G : _root_.Desingularization.LogRegularModels.TorusGrading k L 1) (charts : Set (Subalgebra k L))
    (hfin : charts.Finite) (h : ∀ A ∈ charts, A.FG ∧ G.IsInvariant A) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ T : Subalgebra k L → Set L, ∀ A ∈ charts, A = Algebra.adjoin k (T A) ∧
      ∀ y ∈ T A, ∃ δ : ℤ, y ∈ G.pc (fun _ => δ) ∧ (δ ≠ 0 → δ.natAbs ∣ N₀) := by
  classical
  choose! T hT hhom using fun A (hA : A ∈ charts) =>
    exists_homogeneous_finset_generators G A (h A hA).1 (h A hA).2
  have hU : ∀ y ∈ hfin.toFinset.biUnion T, ∃ δ : ℤ, y ∈ G.pc (fun _ => δ) := by
    intro y hy
    obtain ⟨A, hA, hyA⟩ := Finset.mem_biUnion.1 hy
    exact hhom A (hfin.mem_toFinset.1 hA) y hyA
  choose! δ hδ using hU
  refine ⟨∏ y ∈ hfin.toFinset.biUnion T, max 1 (δ y).natAbs,
    Finset.prod_pos fun y _ => lt_max_of_lt_left Nat.one_pos, fun A => (T A : Set L), ?_⟩
  intro A hA
  refine ⟨hT A hA, fun y hy => ?_⟩
  have hyU : y ∈ hfin.toFinset.biUnion T := Finset.mem_biUnion.2 ⟨A, hfin.mem_toFinset.2 hA, hy⟩
  refine ⟨δ y, hδ y hyU, fun hne => ?_⟩
  calc (δ y).natAbs = max 1 (δ y).natAbs := (max_eq_right (Int.natAbs_pos.2 hne)).symm
    _ ∣ ∏ y ∈ hfin.toFinset.biUnion T, max 1 (δ y).natAbs := Finset.dvd_prod_of_mem _ hyU

theorem levelSet_add_half_subset (a : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + s / 2) ⊆ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ) := by
  rintro R ⟨hB, a₁, h₁, a₂, h₂, hle₁, hle₂⟩
  refine ⟨hB, a₁, h₁, a₂, h₂, ?_, ?_⟩
  · have h : (a₁ : ℚ) < a + 1 := by rcases hs with rfl | rfl <;> · push_cast at hle₁; linarith
    have h' : a₁ < a + 1 := by exact_mod_cast h
    exact_mod_cast Nat.lt_succ_iff.1 h'
  · have h : (a : ℚ) < a₂ + 1 := by rcases hs with rfl | rfl <;> · push_cast at hle₂; linarith
    have h' : a < a₂ + 1 := by exact_mod_cast h
    exact_mod_cast Nat.lt_succ_iff.1 h'

theorem side_blowup (hE : BlowupWeightsNonempty k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D)
    (hC : SlicesCoveredByCharts k F Y I a₀ b₀ J0 Jinf D) (hQ : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D)
    (hI : QuotientIndependentOfDegree k F Y I a₀ b₀ J0 Jinf D) (hS : HomogeneousSpansAgree k F Y I a₀ b₀ J0 Jinf D) (hSQ : QuotientSaturated k F Y I a₀ b₀ J0 Jinf D)
    (hSide : SideSliceCriterion k F Y I a₀ b₀ J0 Jinf D) : SideQuotientsAreBlowups k F Y I a₀ b₀ J0 Jinf D := by
  intro hcond a ha1 ha2 d e hd hde charts hfin hsub hBa hWa
  have hchart : ∀ {d' e' : ℕ}, 0 < d' → ∀ A ∈ chartFamily F.embedding F.gradingElement Y
      (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d' e',
      _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A := by
    intro d' e' hd' A hA
    obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hA
    obtain ⟨h1, h2, -⟩ := hD hcond V hV hVY d' e' hd' h hprod
    exact ⟨h1, h2⟩
  obtain ⟨N₀, hN₀, T, hT⟩ := exists_common_degree_bound F.grading charts hfin
    fun A hA => ⟨(hchart hd A (hsub hA)).1.1, (hchart hd A (hsub hA)).2⟩
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hq : ((e : ℚ) / d) = a := by rw [hde, Nat.cast_mul, mul_div_assoc, div_self hd0, mul_one]
  refine ⟨N₀, hN₀, fun Nw hNw hdvd => ?_⟩
  have hgen : ∀ A ∈ charts, _root_.Desingularization.LogRegularModels.IsAffineChart A ∧ F.grading.IsInvariant A ∧
      A = Algebra.adjoin k (T A) ∧ ∀ y ∈ T A, ∃ δ : ℤ, y ∈ F.homogeneousPart δ ∧ (δ ≠ 0 → δ.natAbs ∣ Nw) := by
    intro A hA
    obtain ⟨h1, h2⟩ := hchart hd A (hsub hA)
    obtain ⟨hadj, hh⟩ := hT A hA
    refine ⟨h1, h2, hadj, fun y hy => ?_⟩
    obtain ⟨δ, hδ, hdv⟩ := hh y hy
    exact ⟨δ, hδ, fun hne => (hdv hne).trans hdvd⟩
  have hsat : ∀ A ∈ charts, ∀ R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf (a : ℚ),
      F.degreeZero A ≤ F.degreeZero R → R ∈ _root_.Desingularization.LogRegularModels.spec A := by
    intro A hA R hR hle
    exact hSQ hcond d e hd A (hsub hA) R (by rw [hq]; exact hR) hle
  have side : ∀ s : ℤ, (s = 1 ∨ s = -1) → ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ d' e' : ℕ, d₀ ∣ d' → 0 < d' →
      (e' : ℚ) = ((a : ℚ) + (s : ℚ) / 2) * d' →
      weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d' e' =
        _root_.Desingularization.LogRegularModels.normalizedBlowup
          (weightedQuotient Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d e)
          (weightIdeal F charts (s * Nw)) := by
    intro s hs
    have ha1' : (1 : ℚ) ≤ a := by exact_mod_cast ha1
    have ha2' : (a : ℚ) + 1 ≤ a₀ + b₀ + 1 := by exact_mod_cast ha2
    have hpos : (0 : ℚ) < (a : ℚ) + (s : ℚ) / 2 := by
      rcases hs with rfl | rfl <;> · push_cast; linarith
    have hlt : (a : ℚ) + (s : ℚ) / 2 < a₀ + b₀ + 1 := by
      rcases hs with rfl | rfl <;> · push_cast; linarith
    obtain ⟨d₀, hd₀, hcov⟩ := hC hcond ((a : ℚ) + (s : ℚ) / 2) hpos hlt
    refine ⟨d₀, hd₀, fun d' e' hd' hd'pos he' => ?_⟩
    obtain ⟨charts', -, hsub', hB', hW'⟩ := hcov d' e' hd' hd'pos he'
    have hi : ∃ i : ℕ, i < a₀ + b₀ + 1 ∧ (e' : ℚ) = (i + 1 / 2) * d' := by
      rcases hs with rfl | rfl
      · exact ⟨a, ha2, by rw [he']; push_cast; ring⟩
      · refine ⟨a - 1, by omega, ?_⟩
        rw [he', Nat.cast_sub ha1]
        push_cast
        ring
    obtain ⟨i, hi, hei⟩ := hi
    have hunit : ∀ A ∈ charts', F.grading.IsInvariant A ∧ ∃ w ∈ A, w ≠ 0 ∧ w⁻¹ ∈ A ∧
        ∃ m : ℤ, m ≠ 0 ∧ w ∈ F.homogeneousPart m := fun A hA =>
      ⟨(hchart hd'pos A (hsub' hA)).2,
        chartsHaveHomogeneousUnit F Y I a₀ b₀ J0 Jinf D hcond i hi d' e' hd'pos hei A (hsub' hA)⟩
    have hcrit : ∀ A ∈ charts, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A,
        R ∈ quotientAtWeight k F Y a₀ b₀ J0 Jinf ((a : ℚ) + (s : ℚ) / 2) ↔
          ∃ f ∈ A, _root_.Desingularization.LogRegularModels.IsUnitIn R f ∧ ∃ m : ℤ, 0 < s * m ∧ f ∈ F.homogeneousPart m :=
      fun A hA R hR => hSide hcond a ha1 ha2 d e hd hde A (hsub hA) R hR s hs
    apply Set.Subset.antisymm
    · exact side_quotient_subset_normalizedBlowup F (integral_over_weighted_generators F) (quotient_mem_spec F)
        (exists_dominating_localRing F) (degree_span_selection F) (homogeneous_unit_generator F) (T := T)
        hs hNw hBa hWa hB' hW' (levelSet_add_half_subset k F Y a₀ b₀ J0 Jinf a s hs) hgen hunit hsat hcrit
    · exact normalizedBlowup_subset_side_quotient F (integral_over_weighted_generators F) (quotient_mem_spec F)
        (exists_dominating_localRing F) (degree_span_selection F) (T := T)
        hs hNw hBa hWa hB' hW' hgen hunit hsat hcrit
  obtain ⟨dp, hdp, hp⟩ := side 1 (Or.inl rfl)
  obtain ⟨dm, hdm, hm⟩ := side (-1) (Or.inr rfl)
  refine ⟨dp * dm, Nat.mul_pos hdp hdm, fun d' e' hd' hd'pos => ⟨fun he' => ?_, fun he' => ?_⟩⟩
  · have := hp d' e' (dvd_trans (dvd_mul_right dp dm) hd') hd'pos (by rw [he']; push_cast; ring)
    rwa [one_mul] at this
  · have := hm d' e' (dvd_trans (dvd_mul_left dm dp) hd') hd'pos (by rw [he']; push_cast; ring)
    rwa [neg_one_mul] at this

end

end Desingularization.WeakFactorization.BirationalCobordism
