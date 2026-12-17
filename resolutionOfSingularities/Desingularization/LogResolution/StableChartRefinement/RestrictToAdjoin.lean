import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleAppend
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace CompatibleAutomorphisms
open Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

variable {Z : GaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem exists_isPoint_restrictToAdjoin_eq_comp [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hB : IsLargeHahnField k Ω) (E : InvariantHenselization Z g)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Point Z)
    (hP : LiesOver Z ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : IsGenericParam Z P s) :
    ∃ σ, E.IsPoint σ ∧ E.restrictToAdjoin σ = (j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val ∧ ∀ i, σ (E.parameter i) = s i * P.2 0 := by
  classical
  have hRL : ∀ f ∈ Z.R₁.R, f ∈ Z.Qb.fieldRange := fun f hf => MonomialElements.mem_of_mem_centerRing Z.R₁ hf
  obtain ⟨π, hπR, hπv, hπn⟩ := exists_algHom_centerSubalgebraAdjoin_of_isometric Z.R₁ (isGaussTuple_append_familyParams Z) ((j : Ω →ₐ[k] Ω).comp Z.R₁.R.val)
    (fun f => hj f) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω))
    (fun f => (IntermediateField.mem_map _).2 ⟨f, hRL _ f.2, rfl⟩) (isGaussTuple_append_mul_of_liesOver j hj hja P hP s hs)
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
    show ‖algebraMap k Ω c‖₊ = 1
    rw [← NNReal.coe_eq_one, coe_nnnorm]; exact hB.triv c hc
  have hCS : E.C.R ≤ E.S := E.hC.le.trans E.TS
  have hS' : (E.S : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) E.C.R := by rw [E.hS, E.hC]
  let π0 : E.C.R →ₐ[k] Ω := π.comp (Subalgebra.inclusion E.hC.le)
  have hpt : IsCentredPoint E.C.R ![] π0 := ⟨fun f => hπn _, fun i => Fin.elim0 i⟩
  obtain ⟨σ, ⟨hσ, hσc⟩, -⟩ := (pointsExtendToHenselization hw _ _ E.C E.G E.full E.S hCS hS').1 π0 hpt
  have hval : ∀ z (hz : z ∈ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)), σ ⟨z, E.TS hz⟩ = π ⟨z, hz⟩ := by
    intro z hz
    have hz' : z ∈ E.C.R := by rw [E.hC]; exact hz
    exact DFunLike.congr_fun hσc ⟨z, hz'⟩
  have hRa : centerSubalgebraSupAdjoin Z.R₁ a ≤ centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) := by
    rintro _ ⟨g, hg, h, hh, h1, rfl⟩
    have hle : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
        Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
      sup_le_sup_left (Algebra.adjoin_mono (by
        rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
    exact ⟨g, hle hg, h, hle hh, h1, rfl⟩
  refine ⟨σ, hσ, ?_, fun i => ?_⟩
  · have H : ∀ z ∈ centerSubalgebraSupAdjoin Z.R₁ a,
        z ∈ equalizerSubalgebra (π.comp (Subalgebra.inclusion hRa)) ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val) := by
      refine mem_equalizerSubalgebra_of_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
      · exact (mem_equalizerSubalgebra _ _).2 ⟨centerRing_chart_le_centerSubalgebraAdjoin Z hf, hπR ⟨f, hf⟩⟩
      · rintro _ ⟨i, rfl⟩
        refine (mem_equalizerSubalgebra _ _).2 ⟨apply_mem_centerSubalgebraAdjoin Z.R₁ i, ?_⟩
        show π ⟨a i, _⟩ = j (a i)
        rw [hπv (Fin.castAdd X.e i) _ (by simp), Fin.append_left, hja]
    ext f
    obtain ⟨_, e⟩ := (mem_equalizerSubalgebra _ _).1 (H f f.2)
    rw [InvariantHenselization.restrictToAdjoin_apply, hval f (hRa f.2)]
    exact e
  · show σ ⟨Y.c i, E.TS (familyParams_mem_centerSubalgebraAdjoin_append Z i)⟩ = _
    rw [hval _ (familyParams_mem_centerSubalgebraAdjoin_append Z i), hπv (Fin.natAdd N i) _ (by simp), Fin.append_right]

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
