import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GenericParameterGaussTuples
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem exists_isPoint_restrictBase_eq_comp_of_isGenericParameter [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (E : StableHenselization Z g)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : IsGenericParameter Z P s) :
    ∃ σ, E.IsPoint σ ∧ E.restrictBase σ = (j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val ∧ ∀ i, σ (E.param i) = s i * P.2 0 := by
  classical
  have hRL : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun f hf => MonomialElements.mem_of_mem_localRing Z.R₁ hf
  obtain ⟨π, hπR, hπv, hπn⟩ := exists_productChartRing_point_of_isometric Z.R₁ (isGaussTuple_append_extendedEmbedding Z) ((j : Ω →ₐ[k] Ω).comp Z.R₁.R.val)
    (fun f => hj f) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω))
    (fun f => (IntermediateField.mem_map _).2 ⟨f, hRL _ f.2, rfl⟩) (isGaussTuple_append_genericParameter_map j hj hja P hP s hs)
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    show ‖algebraMap k Ω c‖₊ = 1
    rw [← NNReal.coe_eq_one, coe_nnnorm]; exact hB.triv c hc
  have hCS : E.C.R ≤ E.S := E.hC.le.trans E.TS
  have hS' : (E.S : Set Ω) = localHenselization (normValuation Ω) E.C.R := by rw [E.hS, E.hC]
  let π0 : E.C.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion E.hC.le)
  have hpt : IsCentredPoint E.C.R ![] π0 := ⟨fun f => hπn _, fun i => Fin.elim0 i⟩
  obtain ⟨σ, ⟨hσ, hσc⟩, -⟩ := (pointsExtendToHenselization hw _ E.C E.S hCS hS').1 π0 hpt
  have hval : ∀ z (hz : z ∈ productChartRing Z.R₁ (Fin.append a Y.c)), σ ⟨z, E.TS hz⟩ = π ⟨z, hz⟩ := by
    intro z hz
    have hz' : z ∈ E.C.R := by rw [E.hC]; exact hz
    exact DFunLike.congr_fun hσc ⟨z, hz'⟩
  have hRa : productChartRing Z.R₁ a ≤ productChartRing Z.R₁ (Fin.append a Y.c) := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hle : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
        Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
      sup_le_sup_left (Algebra.adjoin_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
    exact ⟨g, hle hg, h, hle hh, h1, rfl⟩
  refine ⟨σ, hσ, ?_, fun i => ?_⟩
  · have H : ∀ z ∈ productChartRing Z.R₁ a,
        z ∈ equalizerSubalgebra (π.comp (Subalgebra.inclusion hRa)) ((j : Ω →ₐ[k] Ω).comp (productChartRing Z.R₁ a).val) := by
      refine mem_equalizerSubalgebra_of_eq_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
      · exact (mem_equalizerSubalgebra _ _).2 ⟨chart_le_productChartRing Z hf, hπR ⟨f, hf⟩⟩
      · rintro _ ⟨i, rfl⟩
        refine (mem_equalizerSubalgebra _ _).2 ⟨tuple_mem_productChartRing Z.R₁ i, ?_⟩
        show π ⟨a i, _⟩ = j (a i)
        rw [hπv (Fin.castAdd X.e i) _ (by simp), Fin.append_left, hja]
    ext f
    obtain ⟨_, e⟩ := (mem_equalizerSubalgebra _ _).1 (H f f.2)
    rw [StableHenselization.restrictBase_apply, hval f (hRa f.2)]
    exact e
  · show σ ⟨Y.c i, E.TS (translationVariables_mem_productChartRing Z i)⟩ = _
    rw [hval _ (translationVariables_mem_productChartRing Z i), hπv (Fin.natAdd N i) _ (by simp), Fin.append_right]

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
