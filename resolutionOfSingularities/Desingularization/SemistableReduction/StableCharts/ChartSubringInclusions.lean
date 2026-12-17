import Desingularization.SemistableReduction.StableCharts.UnitBallDynamics
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem firstChart_subset_secondChart (X : ChartTowerData p K a FF ℓA) : (X.C₁.R : Set Ω) ⊆ X.C₂.R := fun _ h => (X.h₂ true).le.1.1 h
theorem secondChart_subset_thirdChart (X : ChartTowerData p K a FF ℓA) : (X.C₂.R : Set Ω) ⊆ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 h
theorem productChartRing_firstChart_le_secondChart (X : ChartTowerData p K a FF ℓA) : productChartRing X.C₁ a ≤ productChartRing X.C₂ a :=
  localizationAtCenterSubalgebra_mono (sup_le_sup_right (fun _ h => firstChart_subset_secondChart X h) _)
theorem secondChart_le_productChartRing (X : ChartTowerData p K a FF ℓA) : X.C₂.R ≤ productChartRing X.C₂ a := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
theorem firstChart_le_productChartRing (X : ChartTowerData p K a FF ℓA) : X.C₁.R ≤ productChartRing X.C₁ a := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
theorem chart_le_productChartRing (Z : LaterGaussExtension Y) : Z.R₁.R ≤ productChartRing Z.R₁ a := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
theorem coe_chartSubring_mem_localRing {C : MonomialChart (normValuation Ω) K} (b : chartSubring C) : ((b : K) : Ω) ∈ C.R := b.2

theorem mem_of_mem_localRing {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have : f ∈ localizationSetAtCenter (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem exists_chartSubring_coe_eq {C : MonomialChart (normValuation Ω) K} {f : Ω} (hf : f ∈ C.R) : ∃ b : chartSubring C, ((b : K) : Ω) = f :=
  ⟨⟨⟨f, mem_of_mem_localRing C hf⟩, hf⟩, rfl⟩

def liftToSecond (b : chartSubring X.C₁) : chartSubring X.C₂ := ⟨(b : K), firstChart_subset_secondChart X (coe_chartSubring_mem_localRing b)⟩

theorem normValuation_algebraMap_eq_one_of_largeField (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc =>
  NNReal.eq (hB.triv c hc)

theorem mem_adjoinTuple_adjoinTuple_of_mem (Z : LaterGaussExtension Y) {f : Ω} (hf : f ∈ K) : f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) hf)

theorem exists_extendedEmbedding_eq_embedding (Z : LaterGaussExtension Y) (b : K) :
    ∃ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = b ∧ Z.Qb f = Y.Q (inclusion le_sup_left b) :=
  ⟨⟨b, mem_adjoinTuple_adjoinTuple_of_mem Z b.2⟩, rfl, Z.Qb_Q _ _ (by simp)⟩

theorem embedding_mem_chart_of_mem_thirdChart (Z : LaterGaussExtension Y) (b : K) (hb : (b : Ω) ∈ X.C₃.R) : Y.Q (inclusion le_sup_left b) ∈ Z.R₁.R := by
  obtain ⟨f, hf, hq⟩ := exists_extendedEmbedding_eq_embedding Z b
  rw [← hq]; exact (Z.above f (by rw [hf]; exact hb)).1

theorem embedding_mem_chart (Z : LaterGaussExtension Y) (b : chartSubring X.C₂) : Y.Q (inclusion le_sup_left (b : K)) ∈ Z.R₁.R :=
  embedding_mem_chart_of_mem_thirdChart Z _ (secondChart_subset_thirdChart X (coe_chartSubring_mem_localRing b))

theorem variables_zero (Z : LaterGaussExtension Y) : parameterAndGaussVariables Z 0 = Y.u := rfl
theorem variables_succ (Z : LaterGaussExtension Y) (j : Fin Z.m) : parameterAndGaussVariables Z j.succ = Z.b j := rfl

theorem variables_mem_chart (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ Z.R₁.R := by
  have hden := Z.den.1
  have hmem : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ insert Y.u (Set.range Z.b) → Z.Qb f ∈ Z.R₁.R :=
    fun f hf => hden ⟨f, Algebra.subset_adjoin hf |> (le_sup_right : Algebra.adjoin k _ ≤ Z.A₁ ⊔ _), rfl⟩
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _)
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
  refine Fin.cases ?_ (fun j => ?_) i
  · have h := hmem ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) hu⟩ (Set.mem_insert _ _)
    rwa [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl] at h
  · have hb : Z.b j ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_right : adjoin k (Set.range Z.b) ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    have h := hmem ⟨Z.b j, hb⟩ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    rwa [Z.Qb_b j _ rfl] at h

theorem exists_variables_eq_of_mem (Z : LaterGaussExtension Y) {y : Ω} (h : y ∈ insert Y.u (Set.range Z.b)) : ∃ i, parameterAndGaussVariables Z i = y := by
  rcases h with rfl | ⟨j, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨j.succ, rfl⟩

theorem variables_mem_insert_range (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : parameterAndGaussVariables Z i ∈ insert Y.u (Set.range Z.b) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨j, rfl⟩

theorem inUnitBallOf_refl (Z : LaterGaussExtension Y) : InUnitBallOf Z.R₁.x (productChartRing Z.R₁ a).val (productChartRing Z.R₁ a).val := by
  refine ⟨fun f => by simp, fun i f hf => ?_⟩
  simp only [sub_self, norm_zero, Subalgebra.coe_val, hf, norm_pos_iff]
  exact Z.R₁.valIndep.1 i

theorem inUnitBall_chart_of_inUnitBallOf (Z : LaterGaussExtension Y) (ρ : productChartRing Z.R₁ a →ₐ[k] Ω) (h : InUnitBallOf Z.R₁.x (productChartRing Z.R₁ a).val ρ) :
    InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (ρ.comp (Subalgebra.inclusion (chart_le_productChartRing Z))) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have := h.1 (Subalgebra.inclusion (chart_le_productChartRing Z) f)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion] at this
    rw [AlgHom.comp_apply, ← NNReal.coe_lt_coe]; exact this
  · have := h.2 i (Subalgebra.inclusion (chart_le_productChartRing Z) f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rw [Subalgebra.coe_val, Subalgebra.coe_inclusion, hf] at this
    rw [AlgHom.comp_apply, ← NNReal.coe_lt_coe, hf]; exact this

theorem inUnitBall_restrict_of_localRing_le {L : IntermediateField k Ω} (R₀ : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (h : R₀.R ≤ S)
    (πS : S →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) S R₀.x πS) : InUnitBall (normValuation Ω) R₀.R R₀.x (πS.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have := hπ.1 (Subalgebra.inclusion h f)
    rwa [Subalgebra.coe_inclusion] at this
  · have := hπ.2 i (Subalgebra.inclusion h f) ((Subalgebra.coe_inclusion _ f).trans hf)
    rwa [Subalgebra.coe_inclusion] at this

theorem isConjugateOfIdentity_identityPoint (Z : LaterGaussExtension Y) : IsConjugateOfIdentity Z (identityPoint Z) :=
  ⟨AlgEquiv.refl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
