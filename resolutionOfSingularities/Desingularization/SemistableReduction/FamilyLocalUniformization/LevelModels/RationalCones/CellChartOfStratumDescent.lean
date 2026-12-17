import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChartExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.StratumIdeal
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.LevelBlowupOfCellCharts
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata Desingularization.SemistableReduction.KnudsenMumfordWaterman Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_inv {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn S x) : Desingularization.LogRegularModels.IsUnitIn S x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem stratum_monomials_generated_and_independent (p : ℕ) [Fact p.Prime] [IsAlgClosed kk] [CharP kk p] (L₂ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K)
    (hF : Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K) (hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g R) (hP : Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L₂ R) (hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L₂.comapSubalgebra R)) (C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates R (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g K R))
    (he₂ : ∀ i, (C.e i : K) ∈ Set.range L₂.incl) (hy : ∀ i, C.y i ∈ Set.range L₂.incl) (hW : ∀ i, C.W i ∈ Set.range L₂.incl)
    (τ₂ : Fin C.m → Fin C.r → ℤ) (hτ₂ : ∀ s i, g.vE (C.t s i : g.Eb) = g.vE L₂.ϖ ^ τ₂ s i) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescends L₂ R) :
    (∀ x ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R), ∃ b ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonoid τ₂,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (x / L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ C.e he₂ i ^ b i : L₂.formFieldˣ) : L₂.formField))) ∧
    (∀ x : Fin (C.r + 1) → ℤ,
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (L₂.incl ((∏ i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelCoordinates L₂ C.e he₂ i ^ x i : L₂.formFieldˣ) : L₂.formField)) → x = 0) := by
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  obtain ⟨η, hηspec, -, hunits, -, hdn, -⟩ := hSD
  choose ys hys using hy
  choose Ws hWs using hW
  let C' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelLogCoord p L₂ R hF hV hP C he₂ ys hys Ws hWs τ₂ hτ₂
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C'.bdry
  have hmR : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀ ∈ L₂.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀Q
  have hrad1 : Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) (L₂.uniformizerIdeal (L₂.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := hrad
  let π₀ : Desingularization.LogRegularModels.IdealSheaf kk L₂.formField := fun R'' => Desingularization.LogRegularModels.spanIn R'' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}
  have hrad0 : Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) (L₂.uniformizerIdeal (L₂.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) (π₀ (L₂.comapSubalgebra R)) :=
    hrad1.trans (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.rad_spanIn (L₂.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}).symm
  let C₀ : Desingularization.LogRegularModels.LogCoordinates (L₂.comapSubalgebra R) (π₀ (L₂.comapSubalgebra R)) := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C' hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : L₂.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) π₀ {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, (a₀' : Fin C'.r → ℤ), (hLC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) C'.e C'.Q C'.y C'.W a₀')⟩ :=
    Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.existsLogChartNearPoint kk p L₂.formField π₀ (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) (L₂.comapSubalgebra R) hA₁.1 hRA₁
      ⟨{Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : L₂.comapSubalgebra R ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hηA : η ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away A₀ f) s) := hB.trans hRA hηspec
  have hηpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint η := ⟨_, hA.1, hηA⟩
  have hRη : L₂.comapSubalgebra R ≤ η := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hηspec
  have hradA := hLC.2.2.2.2.2.2.2.2
  have ha₀'Q : a₀' ∈ C'.Q := hLC.2.2.2.2.2.2.1
  have hm'R : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀' ∈ L₂.comapSubalgebra R := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.laurentMonomial_mem C' ha₀'Q
  have hradR : Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) (L₂.uniformizerIdeal (L₂.comapSubalgebra R)) = Desingularization.LogRegularModels.radical (L₂.comapSubalgebra R) {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e a₀'} := hrad0.trans (hradA _ hRA)
  have hpR : L₂.formUniformizer ∈ L₂.comapSubalgebra R := by
    show L₂.incl L₂.formUniformizer ∈ R
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_formUniformizer]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ L₂.lt.le
  have hradη : Desingularization.LogRegularModels.radical η (π₀ η) = Desingularization.LogRegularModels.radical η (L₂.uniformizerIdeal η) := by
    rw [hradA η hηA]
    refine (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.radical_boundary_eq_radical_singleton_of_le (π := L₂.uniformizerIdeal) hRη ?_ ?_ ?_ hm'R hradR).symm
    · exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.spanIn_subset_of_subset _ (Set.singleton_subset_iff.2 hpR)
    · intro x hx
      exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators.spanIn_subset_of_le hRη _ hx
    · intro x hx
      have hx' : x ∈ Submodule.span η ({L₂.formUniformizer} : Set L₂.formField) := hx
      have h1 : L₂.formUniformizer ∈ Submodule.span (L₂.comapSubalgebra R) ({L₂.formUniformizer} : Set L₂.formField) := Submodule.subset_span rfl
      have hsub : ({L₂.formUniformizer} : Set L₂.formField) ⊆ L₂.uniformizerIdeal (L₂.comapSubalgebra R) := Set.singleton_subset_iff.2 h1
      exact Submodule.span_mono hsub hx'
  refine ⟨?_, ?_⟩
  · rintro _ ⟨hmM, m₀, rfl⟩
    have h0 : m₀ ∈ Desingularization.LogRegularModels.monomials L₂.uniformizerIdeal η := hdn ▸ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) m₀).1 hmM
    obtain ⟨C'', φ, -, hCQ, -, hφu, -⟩ :=
      Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.logChartPointHasLogCoord kk p L₂.formField π₀ _ _ _ _ C'.e C'.Q C'.y C'.W a₀' hLC η hηA
    obtain ⟨a'', ha'', hU⟩ := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.monomialDivisorUnitTimesMonomial kk p L₂.formField L₂.uniformizerIdeal η hηpt (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C'' hradη) m₀ h0
    have ha2 : a'' ∈ C'.Q.map φ := hCQ ▸ ha''
    obtain ⟨q, hq, rfl⟩ := AddSubmonoid.mem_map.1 ha2
    refine ⟨q, hq, ?_⟩
    have h1 : Desingularization.LogRegularModels.IsUnitIn η (m₀ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q) := by
      have h2 := Desingularization.SemistableReduction.LevelSubrings.isUnitIn_mul_of_isUnitIn hU (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_inv (hφu q))
      have hne1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q) ≠ 0 := Units.ne_zero _
      have hne2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q ≠ 0 := Units.ne_zero _
      have : m₀ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPoints.logCoordOfRadEq C'' hradη).e (φ q) * (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q))⁻¹ = m₀ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q := by
        show m₀ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q) * (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C''.e (φ q))⁻¹ = m₀ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q
        field_simp
      exact this ▸ h2
    have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_embedding_of_isUnitIn_comapSubalgebra L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) (hdn.symm ▸ h1)
    rwa [map_div₀] at h3
  · intro x hx
    have hxη : Desingularization.LogRegularModels.IsUnitIn η (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e x) := hdn ▸ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_of_isUnitIn_embedding L₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R) hx
    have hcl := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.unitMonomialExponentMemUnitFaceGroup kk p L₂.formField π₀ _ _ _ _ C'.e C'.Q C'.y C'.W a₀' hLC η hηA x hxη
    have hbot : {b | b ∈ C'.Q ∧ Desingularization.LogRegularModels.IsUnitIn η (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e b)} ⊆ {0} := by
      rintro b ⟨hb, hbU⟩
      by_contra hb0
      have hmono : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e b ∈ Desingularization.LogRegularModels.monomials L₂.uniformizerIdeal (L₂.comapSubalgebra R) :=
        (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_mem_monomials_iff L₂ R _).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials L₂ R hV C he₂ τ₂ hτ₂ b hb).1
      exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_levelCoordinates_zpow_mem_nonUnits L₂ R hV C he₂ τ₂ hτ₂ b hb hb0).2 ((hunits _ hmono).1 hbU)
    have h2 := AddSubgroup.closure_mono hbot hcl
    rw [AddSubgroup.closure_singleton_zero] at h2
    exact AddSubgroup.mem_bot.1 h2
end

def StratumDescendsOfGoodLevel : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk)
    (K : Type u) [Field K] [Algebra g.Eb K] (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K),
    Desingularization.SemistableReduction.LevelSubrings.IsFunctionField g K → Desingularization.SemistableReduction.LevelSubrings.IsVertical g R → Desingularization.SemistableReduction.LevelSubrings.IsPointDefinedOver L R → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R → (∀ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R)) → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescends L R

theorem existsCellChart_of_stratumDescends (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCellChart.{u} := by
  intro p _ kk _ _ _ g h K _ _ V hF hV hG L₂ n r Vc ℓ le gm cellAt idx ev hS i R hRV hRv C he₂ τ₂ hy₂ hW₂ hτ₂
  obtain ⟨s⟩ := hSp kk g (K i) (L₂ i) (V i) (hV i) (hS.2.1 i).1
  have hP := s.lev R hRV hRv
  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ((L₂ i).comapSubalgebra R) := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem s.var (s.sub R hRV)
  obtain ⟨hM1, hM2⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum_monomials_generated_and_independent p (L₂ i) R (hF i) hRv hP hpt C he₂ hy₂ hW₂ τ₂ hτ₂
    (hSD p kk g (K i) (L₂ i) R (hF i) hRv hP ((hS.2.1 i).2 R hRV hRv) fun L' hL' =>
      Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem (hSp kk g (K i) L' (V i) (hV i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' (hS.2.1 i).1)).some.var
        ((hSp kk g (K i) L' (V i) (hV i) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' (hS.2.1 i).1)).some.sub R hRV))
  obtain ⟨hA, hB, hC, hD⟩ := hS.2.2.2.2.2.1 i R hRV hRv
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_isCellChart_of_monomial_valuations (L₂ i) C.e he₂ τ₂ _ _ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R)
    (fun b hb => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelMonomials_subset_levelMonomials_stratum (L₂ i) R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_prod_zpow_mem_monomials (L₂ i) R hRv C he₂ τ₂ hτ₂ b hb)) hA hB hC hD hM1 hM2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
