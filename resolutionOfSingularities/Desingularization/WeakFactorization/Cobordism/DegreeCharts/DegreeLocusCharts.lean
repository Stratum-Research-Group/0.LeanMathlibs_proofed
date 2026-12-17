import Desingularization.WeakFactorization.Cobordism.DegreeCharts.SpectrumInDegreeLocus
import Desingularization.WeakFactorization.CobordismExistence.ProductWithProjectiveLine.ProductIsVariety
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Cobordism.DegreeCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Submodule
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem degreeChart_le_localizationAt_aux {V R : Subalgebra k K} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec V) : V ≤ R := by
  obtain ⟨p, -, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem degreeChart_fg {i : K →ₐ[k] L} {z : L} {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ)
    (h : L) : (degreeChart i z V E n d h).FG := by
  obtain ⟨s, hs⟩ := hV.1
  have : Algebra.FiniteType k V := (Subalgebra.fg_iff_finiteType V).mp hV.1
  have : IsNoetherianRing V := Algebra.FiniteType.isNoetherianRing k V
  have hI : ∀ e : ℕ, ∃ T : Set V, T.Finite ∧ ∀ x : V,
      ((x : K) ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V
        (_root_.Desingularization.WeakFactorization.BirationalCobordism.coefficientPower E n d e) ↔ x ∈ Ideal.span T) := by
    intro e
    let Ie : Ideal V :=
      { carrier := {x | (x : K) ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V
          (_root_.Desingularization.WeakFactorization.BirationalCobordism.coefficientPower E n d e)}
        add_mem' := fun {x y} hx hy => ⟨(x + y).2, fun R hR => (Submodule.span R _).add_mem (hx.2 R hR) (hy.2 R hR)⟩
        zero_mem' := ⟨V.zero_mem, fun R _ => (Submodule.span R _).zero_mem⟩
        smul_mem' := fun c x hx => ⟨(c • x).2, fun R hR =>
          (Submodule.span R _).smul_mem (⟨(c : K), degreeChart_le_localizationAt_aux hR c.2⟩ : R) (hx.2 R hR)⟩ }
    obtain ⟨T, hT⟩ := IsNoetherian.noetherian Ie
    exact ⟨T, T.finite_toSet, fun x => by
      change _ ↔ x ∈ Submodule.span V (T : Set V)
      rw [hT]
      rfl⟩
  choose T hTf hT using hI
  have hVG : ∀ x ∈ V, i x ∈ Algebra.adjoin k ((i '' (s : Set K)) ∪
      ⋃ e ∈ Set.Iic (n * d), (fun t : V => i t * z ^ e / h) '' T e) := by
    intro x hx
    have hx' : i x ∈ (Algebra.adjoin k (s : Set K)).map i := Subalgebra.mem_map.mpr ⟨x, hs ▸ hx, rfl⟩
    rw [AlgHom.map_adjoin] at hx'
    exact Algebra.adjoin_mono Set.subset_union_left hx'
  refine Subalgebra.fg_def.mpr ⟨(i '' (s : Set K)) ∪ ⋃ e ∈ Set.Iic (n * d), (fun t : V => i t * z ^ e / h) '' T e,
    (s.finite_toSet.image _).union (Set.Finite.biUnion (Set.finite_Iic _) fun e _ => (hTf e).image _), le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    rintro y (⟨x, hx, rfl⟩ | hy)
    · exact map_le_degreeChart i z V E n d h (Subalgebra.mem_map.mpr ⟨x, hs ▸ Algebra.subset_adjoin hx, rfl⟩)
    · simp only [Set.mem_iUnion] at hy
      obtain ⟨e, he, t, ht, rfl⟩ := hy
      exact div_mem_degreeChart ⟨e, he, t, (hT e t).mpr (Ideal.subset_span ht), rfl⟩
  · unfold degreeChart
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨f, ⟨e, he, g, hg, rfl⟩, rfl⟩)
    · obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
      exact hVG x hx
    · have key : ∀ x : V, x ∈ Ideal.span (T e) → i (x : K) * z ^ e / h ∈ Algebra.adjoin k ((i '' (s : Set K)) ∪
          ⋃ e ∈ Set.Iic (n * d), (fun t : V => i t * z ^ e / h) '' T e) := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          exact Algebra.subset_adjoin (Or.inr (Set.mem_iUnion₂.mpr ⟨e, he, x, hx, rfl⟩))
        | zero => simp
        | add x y _ _ hx hy =>
          rw [Subalgebra.coe_add, map_add, add_mul, add_div]
          exact Subalgebra.add_mem _ hx hy
        | smul c x _ hx =>
          rw [smul_eq_mul, Subalgebra.coe_mul, map_mul, mul_assoc, mul_div_assoc]
          exact Subalgebra.mul_mem _ (hVG c c.2) hx
      exact key ⟨g, hg.1⟩ ((hT e ⟨g, hg.1⟩).mp hg)

variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

theorem degreeChart_fraction_field (H : _root_.Desingularization.WeakFactorization.BirationalCobordism.CobordismConditions k F Y I a₀ b₀ J0 Jinf D) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVY : _root_.Desingularization.LogRegularModels.spec V ⊆ Y) {d : ℕ} (hd : 0 < d) (a : Fin d → ℕ) (ha : ∀ l, a l ≤ a₀ + b₀ + 1) (g : Fin d → K)
    (hg : ∀ l, g l ∈ _root_.Desingularization.WeakFactorization.BirationalCobordism.sections V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) (a l))) (hg0 : ∀ l, g l ≠ 0) :
    Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))) := by
  set A := degreeChart F.embedding F.gradingElement V (_root_.Desingularization.WeakFactorization.BirationalCobordism.interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l)) with hA
  have hz : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  have hVA : ∀ v ∈ V, F.embedding v ∈ A := fun v hv =>
    map_le_degreeChart _ _ _ _ _ _ _ (Subalgebra.mem_map.mpr ⟨v, hv, rfl⟩)
  have hK : ∀ y : K, ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ F.embedding y = p / q := by
    intro y
    obtain ⟨v, hv, w, hw, hw0, rfl⟩ := hV.2.1 y
    exact ⟨_, hVA v hv, _, hVA w hw, (map_ne_zero _).mpr hw0, map_div₀ _ _ _⟩
  have hzA : ∃ p ∈ A, ∃ q ∈ A, q ≠ 0 ∧ F.gradingElement = p / q := by
    rcases parameter_or_inv_mem_degreeChart H hVY hd a ha g hg hg0 with h1 | h1
    · exact ⟨_, h1, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
    · exact ⟨1, A.one_mem, _, h1, inv_ne_zero hz, by rw [one_div, inv_inv]⟩
  intro x
  have hx : x ∈ IntermediateField.adjoin k (Set.range F.embedding ∪ {F.gradingElement}) := by
    rw [F.adjoin_eq_top]; exact IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨y, rfl⟩ | hx
    · exact hK y
    · rw [Set.mem_singleton_iff.mp hx]; exact hzA
  | algebraMap r => exact ⟨algebraMap k L r, A.algebraMap_mem r, 1, A.one_mem, one_ne_zero, (div_one _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨p₁, hp₁, q₁, hq₁, hq₁0, rfl⟩ := hx
    obtain ⟨p₂, hp₂, q₂, hq₂, hq₂0, rfl⟩ := hy
    exact ⟨p₁ * q₂ + q₁ * p₂, A.add_mem (A.mul_mem hp₁ hq₂) (A.mul_mem hq₁ hp₂), q₁ * q₂, A.mul_mem hq₁ hq₂,
      mul_ne_zero hq₁0 hq₂0, div_add_div _ _ hq₁0 hq₂0⟩
  | inv x _ hx =>
    obtain ⟨p₁, hp₁, q₁, hq₁, hq₁0, rfl⟩ := hx
    by_cases hp0 : p₁ = 0
    · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hp0]⟩
    · exact ⟨q₁, hq₁, p₁, hp₁, hp0, inv_div p₁ q₁⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p₁, hp₁, q₁, hq₁, hq₁0, rfl⟩ := hx
    obtain ⟨p₂, hp₂, q₂, hq₂, hq₂0, rfl⟩ := hy
    exact ⟨p₁ * p₂, A.mul_mem hp₁ hp₂, q₁ * q₂, A.mul_mem hq₁ hq₂, mul_ne_zero hq₁0 hq₂0, div_mul_div_comm _ _ _ _⟩

private theorem degreeChart_isInvariant_adjoin_aux {j : ℕ} (G : _root_.Desingularization.LogRegularModels.TorusGrading k L j) (S : Set L)
    (hS : ∀ s ∈ S, ∃ l, s ∈ G.pc l) : G.IsInvariant (Algebra.adjoin k S) := by
  have key : ∀ x ∈ Algebra.adjoin k S, x ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem s hs =>
      obtain ⟨l, hl⟩ := hS s hs
      exact Submodule.mem_iSup_of_mem l (Submodule.mem_inf.mpr ⟨hl, Algebra.subset_adjoin hs⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨G.one, Subalgebra.one_mem _⟩))
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S)) hx ?_ ?_ ?_
      · intro l x' hx'
        refine Submodule.iSup_induction _ (motive := fun y => x' * y ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule (Algebra.adjoin k S)) hy ?_ ?_ ?_
        · intro l' y' hy'
          obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.mp hx'
          obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.mp hy'
          exact Submodule.mem_iSup_of_mem (l + l') (Submodule.mem_inf.mpr
            ⟨G.mul l l' x' y' hx1 hy1, Subalgebra.mul_mem _ hx2 hy2⟩)
        · simp
        · intro p q hp hq
          rw [mul_add]
          exact Submodule.add_mem _ hp hq
      · simp
      · intro p q hp hq
        rw [add_mul]
        exact Submodule.add_mem _ hp hq
  exact fun x hx => key x hx

theorem degreeChart_invariant {V : Subalgebra k K} {d : ℕ} (a : Fin d → ℕ) (g : Fin d → K) (hg0 : ∀ l, g l ≠ 0) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (n : ℕ) : F.grading.IsInvariant (degreeChart F.embedding F.gradingElement V E n d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))) := by
  have hz : F.gradingElement ≠ 0 := fun h0 => F.transcendental (h0 ▸ isAlgebraic_zero)
  apply degreeChart_isInvariant_adjoin_aux
  rintro s (hs | ⟨f, ⟨e, -, g', -, rfl⟩, rfl⟩)
  · obtain ⟨v, -, rfl⟩ := Subalgebra.mem_map.mp hs
    exact ⟨fun _ => 0, (F.mem_grading_iff 0 _).mpr ⟨v, by simp⟩⟩
  · refine ⟨fun _ => (e : ℤ) - ((∑ l, a l : ℕ) : ℤ), (F.mem_grading_iff _ _).mpr ⟨g' / ∏ l, g l, ?_⟩⟩
    dsimp only
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_div₀, map_prod, zpow_sub₀ hz, zpow_natCast,
      zpow_natCast, mul_div_mul_comm]

end Desingularization.WeakFactorization.Cobordism.DegreeCharts

namespace Desingularization.WeakFactorization.BirationalCobordism
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.Cobordism.DegreeCharts
universe u

theorem degree_locus_charts (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K L : Type u} [Field K] [Algebra k K] [Field L]
    [Algebra k L] : ∀ (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), BasicOpenChart k F Y I a₀ b₀ J0 Jinf D := by
  intro F Y I a₀ b₀ J0 Jinf D H V hV hVY d e hd h hP
  obtain ⟨a, ha, -, g, hg, hg0, rfl⟩ := hP
  have hfg := degreeChart_fg (i := F.embedding) (z := F.gradingElement) hV (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1))
    (a₀ + b₀ + 1) d (∏ l, (F.embedding (g l) * F.gradingElement ^ a l))
  have hff := degreeChart_fraction_field H hV hVY hd a ha g hg hg0
  have hinv := degreeChart_invariant (F := F) (V := V) a g hg0 (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1)
  have hNF : NormalizationFinite k := @normalizationFinite k _ _
  refine ⟨(hNF hfg hff).1, normalizationInvariant k hNF (ChartProperties.coeffPreservationProperties k) hinv hfg hff, ?_⟩
  exact Set.Subset.antisymm (spec_subset_degreeLocus H hV hVY hd a ha g hg hg0) (degreeLocus_subset_spec H hV hVY hd a ha g hg hg0)

end Desingularization.WeakFactorization.BirationalCobordism
