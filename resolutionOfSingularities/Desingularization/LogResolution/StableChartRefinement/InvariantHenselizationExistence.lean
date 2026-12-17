import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.InvariantHenselization
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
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

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => by
  show ‖algebraMap k Ω c‖₊ = 1
  rw [← NNReal.coe_eq_one, coe_nnnorm]
  exact hB.triv c hc

theorem apply_append_eq_of_isCompatibleAutomorphism (hg : IsCompatibleAutomorphism Z g) (i : Fin (N + X.e)) : g (Fin.append a Y.c i) = Fin.append a Y.c i := by
  have hm : Fin.append a Y.c i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
    (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
      (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  rw [hg.2.1 _ hm]
  exact Y.Θp.apply_param_eq i

theorem isGaussTuple_append_over_extendedPoint (Z : GaussExtension Y) : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) ≤
      adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right ?_
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨i, rfl⟩
    have h1 : adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤
        adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := le_sup_left
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      have h2 : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := le_sup_left
      have h3 : IntermediateField.adjoin k (Set.range a) ≤ adjoinTuple K a := le_sup_right
      exact h1 (h2 (h3 (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)))
    · rw [Fin.append_right]
      have h2 : IntermediateField.adjoin k (Set.range (Fin.append ![Y.u] (Fin.append Y.s' Y.c))) ≤
          adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := le_sup_right
      exact h1 (h2 (IntermediateField.subset_adjoin k _
        ⟨Fin.natAdd 1 (Fin.natAdd X.e j), by rw [Fin.append_right, Fin.append_right]⟩))
  exact MonomialElements.isGaussTuple_of_le (MonomialElements.fieldRange_le_adjoinTuple Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (MonomialElements.isGaussTuple_adjoinTuple_swap Y.gauss₁ (MonomialElements.isGaussTuple_of_le hle Z.gauss))

theorem map_mem_subalgebra_of_isUniformlyNearId [CompleteSpace Ω] [IsAlgClosed Ω] (H : LocalHenselization.HenselizationSubalgebra Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c))) (h : Ω ≃ₐ[k] Ω)
    (hn : ∀ y, ‖h y‖ = ‖y‖) (hl : IsUniformlyNearId Y.pushedGround h) (hfix : ∀ i, h (Fin.append a Y.c i) = Fin.append a Y.c i)
    (hR : ∀ f ∈ Z.R₁.R, h f ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c))) :
    ∀ f ∈ H.S, h f ∈ H.S := by
  have hgw : ∀ z, normValuation Ω (h z) = normValuation Ω z := fun z => by
    change ‖h z‖₊ = ‖z‖₊
    exact Subtype.ext (hn z)
  have hB0 : ∀ f ∈ Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)), h f ∈ H.S := by
    intro f hf
    have hle : Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) ≤
        H.S.comap (h : Ω →ₐ[k] Ω) := by
      refine sup_le (fun f hf => H.mem_subalgebra_iff.2 (hR f hf)) (Algebra.adjoin_le ?_)
      rintro _ ⟨i, rfl⟩
      show h (Fin.append a Y.c i) ∈ H.S
      rw [hfix i]
      exact H.le_subalgebra (le_centerSubalgebra _ (Algebra.mem_sup_right (Algebra.subset_adjoin ⟨i, rfl⟩)))
    exact hle hf
  intro f hf
  exact H.mem_subalgebra_iff.2 (H.map_mem_localHenselization_self h hgw hl (fun z hz => H.map_mem_of_mem_centerLocalization h hgw hB0 hz) (H.mem_subalgebra_iff.1 hf))

theorem nonempty_invariantHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y)
    (g : Ω ≃ₐ[k] Ω) (hg : IsCompatibleAutomorphism Z g) : Nonempty (InvariantHenselization Z g) := by
  have hw := normValuation_algebraMap_eq_one hB
  obtain ⟨C, hC, -, hG, -⟩ :=
    existsProductChart hw Z.Qb.fieldRange Z.R₁ _ (Fin.append a Y.c) (isGaussTuple_append_over_extendedPoint Z)
  have hG' := hG _ Z.chart_isCenterOfFiniteType
  obtain ⟨H⟩ := LocalHenselization.nonempty_henselizationSubalgebra (chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw)) C hG'
    (B := centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c)) (by rw [hC, centerSubalgebra_centerSubalgebra])
  let S := H.S
  have hS := H.coe
  have hCS : centerSubalgebraSupAdjoin Z.R₁ (Fin.append a Y.c) ≤ S := H.le_subalgebra
  have hle := H.le_one
  have hinv := H.inv
  have hl : IsUniformlyNearId Y.pushedGround g := by
    obtain ⟨ρ, h1, h2⟩ := Y.Θp.isUniformlyNearId_toAlgEquiv
    refine ⟨ρ, h1, fun c hc => ?_⟩
    rw [hg.2.1 c ((le_sup_left : Y.Q.fieldRange ≤ _) (movedGround_subset_fieldRange Y.Q c hc))]
    exact h2 c hc
  have hsub : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin k (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  have hRS : centerSubalgebraSupAdjoin Z.R₁ a ≤ S := by
    rintro f ⟨p, hp, q, hq, h1, e⟩
    exact hCS ⟨p, hsub hp, q, hsub hq, h1, e⟩
  have hgS : ∀ f ∈ S, g f ∈ S :=
    map_mem_subalgebra_of_isUniformlyNearId H g hg.1 hl (apply_append_eq_of_isCompatibleAutomorphism hg) (fun f hf => (hg.2.2.2.1 f hf).1)
  have hgS' : ∀ f ∈ S, g.symm f ∈ S :=
    map_mem_subalgebra_of_isUniformlyNearId H g.symm (fun y => by rw [← hg.1 (g.symm y), g.apply_symm_apply]) (hl.symm hg.1)
      (fun i => (g.symm_apply_eq).2 (apply_append_eq_of_isCompatibleAutomorphism hg i).symm) (fun f hf => (hg.2.2.2.1 f hf).2)
  refine ⟨⟨S, hS, C, hC, hCS, hRS, fun f hf => ?_, fun f hf h1 => hinv f hf ?_, hgS, hgS', hG',
    isFull_adjoinTuple Z.isValuedFunctionFieldOverGround_extendedPoint.1.1 Z.isFull_extendedPoint_fieldRange (isGaussTuple_append_over_extendedPoint Z)⟩⟩
  · have := hle f hf
    change ‖f‖₊ ≤ 1 at this
    exact_mod_cast this
  · change ‖f‖₊ = 1
    exact Subtype.ext h1

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
