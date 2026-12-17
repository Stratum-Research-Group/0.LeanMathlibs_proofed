import Desingularization.SemistableReduction.StableCharts.NormBalls
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem normValuation_apply (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem norm_tuple_apply_eq_one (Y : PushedValuation X) (i : Fin N) : ‖a i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.castAdd _ i)
  rw [normValuation_apply, Fin.append_left] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem normValuation_algebraMap_eq_one (hB : LargeField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
  intro c hc
  rw [normValuation_apply]
  ext
  simpa using hB.triv c hc

theorem norm_le_one_of_mem_productChartRing (hB : LargeField k Ω) (Y : PushedValuation X) {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ productChartRing C a) : ‖f‖ ≤ 1 := by
  have h := valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin (normValuation_algebraMap_eq_one hB) (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (norm_tuple_apply_eq_one Y i).le)) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_isometry_comp (hB : LargeField k Ω) (Y : PushedValuation X) {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    IsCentredPoint (productChartRing C a) C.x ((j : Ω →ₐ[k] Ω).comp (productChartRing C a).val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hj]
    exact ⟨norm_le_one_of_mem_productChartRing hB Y C f f.2, id⟩
  · simp [hj, hf]

theorem productChartRing_firstChart_le_secondChart : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := by
  have h2 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h3 : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin k (Set.range a) :=
    sup_le_sup_right h2 _
  exact localizationAtCenterSubalgebra_mono h3

theorem eq_comp_inclusion_of_forall_eq {A B : Subalgebra k Ω} (h : A ≤ B) (π : A →ₐ[k] Ω) (j : Ω →ₐ[k] Ω)
    (h1 : ∀ f : A, π f = j f) : π = (j.comp B.val).comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun f => h1 f

theorem mem_levelSet_six_of_isConjugateOfIdentity (hB : LargeField k Ω) (Z : LaterGaussExtension Y) (P : Point Z) (hP : IsConjugateOfIdentity Z P) : P ∈ levelSet Z 6 := by
  obtain ⟨j, hj, -, h1, h2⟩ := hP
  refine ⟨?_, fun i => by rw [h2, hj]⟩
  rw [eq_comp_inclusion_of_forall_eq productChartRing_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) h1]
  exact X.lev_top productChartRing_firstChart_le_secondChart _ (isCentredPoint_isometry_comp hB Y X.C₂ j hj)

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
