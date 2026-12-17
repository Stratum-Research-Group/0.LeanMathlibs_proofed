import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.VerticalLevelIdeal
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman
universe u

section
variable {kk : Type u} [Field kk]

def ExistsChartGeneratingLevelIdealAt (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g (K i)) R) →
    ∀ (L₂₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L₂ : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (n : ℕ) (r : Fin n → ℕ) (Vc : (j : Fin n) → Finset (Fin (r j) → ℤ))
      (ℓ : (j : Fin n) → (Fin (r j) → ℤ) →+ ℤ) (le : Fin n → Fin n → Prop)
      (gm : (j' j : Fin n) → (Fin (r j') → ℤ) →+ (Fin (r j) → ℤ))
      (cellAt : (i : Fin h) → Subalgebra g.vE.integer (K i) → Fin n) (idx : Fin n → Fin h)
      (ev : (i : Fin h) → (j : Fin n) → K i → ((Fin (r j) → ℤ) →+ ℤ)) (c : ℕ)
      (T : (j : Fin n) → Finset (Finset (Fin (r j) → ℤ))) (ω : (j : Fin n) → (Fin (r j) → ℤ) → ℤ)
      (L₀ : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) (L : ∀ i, Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g (K i)) (k : ℕ),
      (∀ i, (L₂ i).toDiscretelyValuedSubfield = L₂₀) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsStrataComplex g K V L₂ n r Vc ℓ le gm cellAt idx ev → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsUnimodularConcaveTriangulation n r Vc ℓ le gm c T ω →
      Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsRamifiedLevel L₂₀ L₂ c L₀ L → (∀ j, ∀ s ∈ T j, ∀ w ∈ s, 0 ≤ ω j w + k) →
      ∀ i, ∀ s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut (L i) (V i), ∀ R ∈ V i, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R →
        ∃ (A : Subalgebra kk (L i).formField) (S : Set (L i).formField), Desingularization.LogRegularModels.IsAffineChart A ∧ (L i).comapSubalgebra R ∈ Desingularization.LogRegularModels.spec A ∧
          Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal (L i) (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i))) S ∧ ∃ f ∈ S, f ≠ 0
end

def ExistsChartGeneratingLevelIdeal : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartGeneratingLevelIdealAt g

section
variable {kk : Type u} [Field kk]

private theorem spanIn_singleton_one {k K : Type u} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) :
    Desingularization.LogRegularModels.spanIn S ({1} : Set K) = (S : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    exact a.2
  · intro x hx
    have hx' : x = (⟨x, hx⟩ : S) • (1 : K) := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem exists_isGeneratedOn_verticalLevelIdeal_of_not_mem_nonUnits (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : Desingularization.SemistableReduction.LevelSubrings.SpreadingOut L V) (kI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) {S : Subalgebra kk L.formField}
    (hSX : S ∈ s.𝒳) (hu : L.formUniformizer ∉ Desingularization.LogRegularModels.nonUnits S) :
    ∃ A T, Desingularization.LogRegularModels.IsAffineChart A ∧ S ∈ Desingularization.LogRegularModels.spec A ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal L V kI) T ∧ ∃ f ∈ T, f ≠ 0 := by
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  obtain ⟨⟨sc, -, -, hch, hcov⟩, -⟩ := s.var
  rw [hcov] at hSX
  obtain ⟨A₀, hA₀, hSA₀⟩ := Set.mem_iUnion₂.1 hSX
  have hsub : Desingularization.LogRegularModels.spec A₀ ⊆ s.𝒳 := by
    rw [hcov]
    exact Set.subset_biUnion_of_mem hA₀
  have hpA : L.formUniformizer ∈ A₀ := hB.mem_local.2 fun R hR => s.pin R (hsub hR)
  have hp0 : L.formUniformizer ≠ 0 := fun h0 => L.ne (by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer L
    rw [h0, map_zero] at this
    exact (map_eq_zero _).1 this.symm)
  obtain ⟨hA, hspec⟩ := hB.away_chart (hch A₀ hA₀) hpA hp0
  have hUS : Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer := by
    by_contra h
    exact hu ⟨s.pin S (hsub hSA₀), h⟩
  refine ⟨_, {1}, hA, by rw [hspec]; exact ⟨hSA₀, hUS⟩, ⟨?_, fun S' hS' => ?_⟩, 1, rfl, one_ne_zero⟩
  · rw [Set.singleton_subset_iff]
    exact Subalgebra.one_mem _
  · rw [hspec] at hS'
    have hne : ¬ ∃ R ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R ∧ S' = L.comapSubalgebra R := by
      rintro ⟨R, -, hRv, rfl⟩
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_of_isVertical L hRv).2 hS'.2
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal_eq_self_of_not_exists L kI hne, spanIn_singleton_one]
end

theorem existsCoherentLevelIdeal_of_existsChartGeneratingLevelIdeal (hCC : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u}) (hAV : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartGeneratingLevelIdeal.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentLevelIdeal.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.verticalLevelIdeal (L i) (V i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal g (L₂ i) (L i) T ω c k (cellAt i) (ev i)), ?_,
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isCosupportedIn_verticalLevelIdeal p hCC g hF hV hG hL2 hS hO hRam hk i s, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialWeightIdeal_eq_spanImage_verticalLevelIdeal p hCC g hF hV hG hL2 hS hO hRam hk i s⟩
  apply (Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.idealSheafProperties kk p).loc
  intro S hSX
  by_cases hv : (L i).formUniformizer ∈ Desingularization.LogRegularModels.nonUnits S
  · obtain ⟨R, hRV, hRv, rfl⟩ := s.vert S hSX hv
    exact hAV p kk g h K V hF hV hG L₂₀ L₂ n r Vc ℓ le gm cellAt idx ev c T ω L₀ L k hL2 hS hO hRam hk i s R hRV hRv
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isGeneratedOn_verticalLevelIdeal_of_not_mem_nonUnits p (L i) s _ hSX hv

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
