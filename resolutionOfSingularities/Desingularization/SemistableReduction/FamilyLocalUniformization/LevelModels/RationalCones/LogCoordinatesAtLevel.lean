import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.EtaleLogChart
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelLogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.FormsDirected
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem subfield_mono {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') : L.E ≤ L'.E :=
  (show (L.E, L.incl.fieldRange) ≤ (L'.E, L'.incl.fieldRange) from h).1

theorem hasLogCoordinatesAtLevel_mono {L L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} (h : L ≤ L') {R : Subalgebra g.vE.integer K} (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L' R := by
  obtain ⟨C, h1, h2, h3, h4⟩ := hG
  exact ⟨C, fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h (h1 a), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h (h2 a),
    fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h (h3 a), fun s a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfield_mono h (h4 s a)⟩

theorem exists_le_forall_mem_range_embedding (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (T : Finset K) : ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ Set.range L'.incl := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, y, hy⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).2.1 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 x hx)

theorem exists_le_forall_mem_subfield (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (T : Finset g.Eb) : ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ ∀ x ∈ T, x ∈ L'.E := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨L, le_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a T _ ih =>
    obtain ⟨L', h1, h2⟩ := ih
    obtain ⟨L'', h3, hy⟩ := (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).2.2 L' a
    refine ⟨L'', le_trans h1 h3, fun x hx => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hy
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.subfield_mono h3 (h2 x hx)

theorem exists_le_hasLogCoordinatesAtLevel (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {R : Subalgebra g.vE.integer K} (hG : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) :
    ∃ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L' R := by
  classical
  obtain ⟨C⟩ := hG
  obtain ⟨L', h1, h2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_mem_range_embedding L (Finset.univ.image (fun i => (C.e i : K)) ∪ Finset.univ.image C.y ∪ Finset.univ.image C.W)
  obtain ⟨L'', h3, h4⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_le_forall_mem_subfield L' (Finset.univ.image (fun q : Fin C.m × Fin C.r => (C.t q.1 q.2 : g.Eb)))
  refine ⟨L'', le_trans h1 h3, C, fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_), fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_),
    fun a => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_embedding_of_le h3 (h2 _ ?_), fun s a => h4 _ (Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩)⟩
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩)

theorem le_of_mem_spec {A R : Subalgebra g.vE.integer K} (h : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := h
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation in
theorem exists_isUnitIn_nbhd_hasLogCoordinatesAtLevel (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hG : ∀ R ∈ V, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K) R) (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A)
    (hAV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V) (hAL : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (R : Subalgebra g.vE.integer K) (hRA : R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) (hRv : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R)
    (hGL : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R) :
    ∃ f ∈ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R f ∧ ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R' f → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' := by
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hVar := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.varietyProperties kk p
  obtain ⟨A', hA', hA'X, hA'eq⟩ := s.chart A hA hAV hAL
  have hA'A : ∀ a ∈ A', L.incl a ∈ A := fun a ha => by
    have : a ∈ L.comapSubalgebra A := (hA'eq a).2 ⟨a, ha, 1, A'.one_mem,
      ⟨1, L.E.one_mem, by simp, by simp⟩, ⟨1, L.E.one_mem, by simp, by simp⟩, by simp⟩
    exact this
  have hspec : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, L.comapSubalgebra R' ∈ Desingularization.LogRegularModels.spec A' := fun R' hR' =>
    hVar.chart_mem s.var hA'X (s.sub R' (hAV hR')) fun a ha => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_mem_spec hR' (hA'A a ha)
  obtain ⟨C, he, hy, hW, ht⟩ := hGL
  obtain ⟨τ, hτ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuation_eq_uniformizer_zpow L.toDiscretelyValuedSubfield C.t ht
  choose ys hys using hy
  choose Ws hWs using hW
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L R hF hRv (s.lev R (hAV hRA) hRv) C he ys hys Ws hWs τ hτ
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C'.bdry
  have hmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀ ∈ L.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf kk L.formField := fun R'' => Desingularization.LogRegularModels.spanIn R'' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (L.uniformizerIdeal (L.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) :=
    hrad1.trans (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_spanIn (L.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates (L.comapSubalgebra R) (π₀ (L.comapSubalgebra R)) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C' hrad0
  have hRA₀ := hspec R hRA
  obtain ⟨f₁, hf₁A, hf₁U, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA' hf₁A hf₁U.2.1
  have hRA₁ : L.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A' f₁) := by rw [hA₁.2]; exact ⟨hRA₀, hf₁U⟩
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away A' f₁) π₀ {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s₁, hs₁A, hs₁U, (a₀' : Fin (C.r + 1) → ℤ), (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A' f₁) s₁) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L C.e he) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ) ys Ws a₀')⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p L.formField π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A' f₁) (L.comapSubalgebra R) hA₁.1 hRA₁
      ⟨{Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA₂ := hB.away_chart hA₁.1 hs₁A hs₁U.2.1
  obtain ⟨n, hn⟩ := (hB.mem_away hf₁A hf₁U.2.1).1 hs₁A
  have hpowU : ∀ S : Subalgebra kk L.formField, Desingularization.LogRegularModels.IsUnitIn S f₁ → Desingularization.LogRegularModels.IsUnitIn S (f₁ ^ n) := fun S h =>
    ⟨S.pow_mem h.1 n, pow_ne_zero n h.2.1, by rw [← inv_pow]; exact S.pow_mem h.2.2 n⟩
  refine ⟨L.incl (f₁ * (f₁ ^ n * s₁)), hA'A _ (A'.mul_mem hf₁A hn), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L R (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn hf₁U (Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn (hpowU _ hf₁U) hs₁U)),
    fun R' hR' hv' hU' => ?_⟩
  have hS' := hspec R' hR'
  have hA'S : A' ≤ L.comapSubalgebra R' := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hS'
  have hU1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L R' hU'
  have hf₁U' : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') f₁ := Desingularization.SemistableReduction.LevelSubrings.isUnitIn_of_mul_left (hA'S hf₁A) (hA'S hn) hU1
  have hU2 : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') (f₁ ^ n * s₁) := by
    rw [mul_comm] at hU1
    exact Desingularization.SemistableReduction.LevelSubrings.isUnitIn_of_mul_left (hA'S hn) (hA'S hf₁A) hU1
  have hs₁U' : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R') s₁ := by
    have h1 := Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_inv (hpowU _ hf₁U')) hU2
    rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hf₁U'.2.1), one_mul] at h1
  have hS₂ : L.comapSubalgebra R' ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A' f₁) s₁) := by
    rw [hA₂.2]; refine ⟨?_, hs₁U'⟩
    rw [hA₁.2]; exact ⟨hS', hf₁U'⟩
  obtain ⟨C₁⟩ := hG R' (hAV hR')
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.hasLogCoordinates_of_isEtaleLogChart p L hF C.e he τ π₀ _ ys Ws a₀' hLC R' hv' (s.lev R' (hAV hR') hv') ⟨_, C₁.maxl.symm⟩ hS₂
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
