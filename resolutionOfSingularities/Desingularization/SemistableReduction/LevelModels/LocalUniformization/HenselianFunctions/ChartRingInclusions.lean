import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartPointConjugation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDomainDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem firstChart_ring_subset_secondChart_ring (X : ChartTower p K a FF ℓA) : (X.C₁.R : Set Ω) ⊆ X.C₂.R :=
  fun _ h => (X.h₂ true).le.1.1 h

theorem secondChart_ring_subset_thirdChart_ring (X : ChartTower p K a FF ℓA) : (X.C₂.R : Set Ω) ⊆ X.C₃.R :=
  fun _ h => (X.h₃ true).le.1.1 h

theorem productChartRing_firstChart_le_secondChart (X : ChartTower p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a :=
  centerSubalgebra_mono (sup_le_sup_right (fun _ h => firstChart_ring_subset_secondChart_ring X h) _)

theorem secondChart_ring_le_productChartRing (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ productChartRing X.C₂ a := le_sup_left.trans (le_centerSubalgebra _)

theorem firstChart_ring_le_productChartRing (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ productChartRing X.C₁ a := le_sup_left.trans (le_centerSubalgebra _)

theorem chart_ring_le_productChartRing (Z : LaterGaussExtension Y) : Z.R₁.R ≤ productChartRing Z.R₁ a := le_sup_left.trans (le_centerSubalgebra _)

theorem coe_chartSubring_mem_ring {C : ValuationChart (normValuation Ω) K} (b : chartSubring C) : ((b : K) : Ω) ∈ C.R := b.2

theorem mem_field_of_mem_ring {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) :
    f ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hc : f ∈ localizationAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hc
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem exists_chartSubring_coe_eq {C : ValuationChart (normValuation Ω) K} {f : Ω} (hf : f ∈ C.R) : ∃ b : chartSubring C, ((b : K) : Ω) = f :=
  ⟨⟨⟨f, mem_field_of_mem_ring C hf⟩, hf⟩, rfl⟩

def liftChartOneToTwo (b : chartSubring X.C₁) : chartSubring X.C₂ := ⟨(b : K), firstChart_ring_subset_secondChart_ring X (coe_chartSubring_mem_ring b)⟩

theorem isGround_of_isLargeExtension (hB : IsLargeExtension k Ω) : ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω) := hB.ground

theorem mem_adjoinParams_of_mem_base (Z : LaterGaussExtension Y) {f : Ω} (hf : f ∈ K) : f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  (le_sup_left : adjoinParams K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinParams K ![Y.u]) hf)

theorem exists_extensionEmbedding_eq_embedding (Z : LaterGaussExtension Y) (b : K) :
    ∃ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = b ∧ Z.Qb f = Y.Q (inclusion le_sup_left b) :=
  ⟨⟨b, mem_adjoinParams_of_mem_base Z b.2⟩, rfl, Z.Qb_Q _ _ (by simp)⟩

theorem embedding_mem_chart_of_mem_thirdChart (Z : LaterGaussExtension Y) (b : K) (hb : (b : Ω) ∈ X.C₃.R) :
    Y.Q (inclusion le_sup_left b) ∈ Z.R₁.R := by
  obtain ⟨f, hf, hq⟩ := exists_extensionEmbedding_eq_embedding Z b
  rw [← hq]
  exact (Z.above f (by rw [hf]; exact hb)).1

theorem embedding_chartSubring_mem_chart (Z : LaterGaussExtension Y) (b : chartSubring X.C₂) : Y.Q (inclusion le_sup_left (b : K)) ∈ Z.R₁.R :=
  embedding_mem_chart_of_mem_thirdChart Z _ (secondChart_ring_subset_thirdChart_ring X (coe_chartSubring_mem_ring b))

theorem variables_zero (Z : LaterGaussExtension Y) : allVars Z 0 = Y.u := rfl

theorem variables_succ (Z : LaterGaussExtension Y) (j : Fin Z.m) : allVars Z j.succ = Z.b j := rfl

theorem variables_mem_chart (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : allVars Z i ∈ Z.R₁.R := by
  have hden := Z.den.1
  have hmem : ∀ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) ∈ insert Y.u (Set.range Z.b) →
      Z.Qb f ∈ Z.R₁.R :=
    fun f hf => hden ⟨f, Algebra.subset_adjoin hf |>
      (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) _ ≤ Z.A₁ ⊔ _), rfl⟩
  have hu : Y.u ∈ adjoinParams K ![Y.u] := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _)
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := hmem ⟨Y.u, (le_sup_left : adjoinParams K ![Y.u] ≤ _) hu⟩ (Set.mem_insert _ _)
    rwa [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl] at h
  · have hb : Z.b j ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (le_sup_right : adjoin k (Set.range Z.b) ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    have h := hmem ⟨Z.b j, hb⟩ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    rwa [Z.Qb_b j _ rfl] at h

theorem exists_variables_eq_of_mem (Z : LaterGaussExtension Y) {y : Ω} (h : y ∈ insert Y.u (Set.range Z.b)) :
    ∃ i, allVars Z i = y := by
  rcases h with rfl | ⟨j, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨j.succ, rfl⟩

theorem variables_mem_insert_range (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) :
    allVars Z i ∈ insert Y.u (Set.range Z.b) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩

theorem inSameUnitBall_val (Z : LaterGaussExtension Y) :
    InSameUnitBall Z.R₁.x (productChartRing Z.R₁ a).val (productChartRing Z.R₁ a).val := by
  refine ⟨fun f => by simp, fun i f hf => ?_⟩
  simp only [sub_self, norm_zero, Subalgebra.coe_val, hf, norm_pos_iff]
  exact Z.R₁.valIndep.1 i

theorem isInUnitBall_comp_inclusion_of_inSameUnitBall (Z : LaterGaussExtension Y) (ρ : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω)
    (h : InSameUnitBall Z.R₁.x (productChartRing Z.R₁ a).val ρ) :
    IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (ρ.comp (Subalgebra.inclusion (chart_ring_le_productChartRing Z))) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 := h.1 (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion] at h1
    rw [AlgHom.comp_apply, ← NNReal.coe_lt_coe]
    exact h1
  · have h2 := h.2 i (Subalgebra.inclusion (chart_ring_le_productChartRing Z) f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion, hf] at h2
    rw [AlgHom.comp_apply, ← NNReal.coe_lt_coe, hf]
    exact h2

theorem isInUnitBall_restrict {L : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) L)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (h : R₀.R ≤ S)
    (πS : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS) :
    IsInUnitBall (normValuation Ω) R₀.R R₀.x (πS.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h1 := hπ.1 (Subalgebra.inclusion h f)
    rwa [Subalgebra.coe_inclusion] at h1
  · have h2 := hπ.2 i (Subalgebra.inclusion h f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rwa [Subalgebra.coe_inclusion] at h2

theorem isConjugateOfIdentity_identityPoint (Z : LaterGaussExtension Y) : IsConjugateOfIdentity Z (identityPoint Z) :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
