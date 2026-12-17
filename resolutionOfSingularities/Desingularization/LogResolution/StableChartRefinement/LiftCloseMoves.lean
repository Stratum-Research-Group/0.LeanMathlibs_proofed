import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.UnitBallOfInclusion
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem liftsCloseMoves_withFirstChart (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChart k Ω) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω]
    [Desingularization.LogResolution.IsPerfectPrimeField k] (Z : GaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₁' : ValuationChart (normValuation Ω) Z.Qb.fieldRange) (hT : IsToricRefinement Z.R₁ R₁')
    (hden : R₁'.HasMonomialDenominators (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb))
    (hmono : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i))
    (habove : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)))
    (hnu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f))
    (hOK : Z.LiftsCloseMoves) : (withFirstChart Z R₁' hden hmono habove hnu).LiftsCloseMoves := by
  show ∀ (π : centerSubalgebraSupAdjoin R₁' a →ₐ[k] Ω) (Q₀ Q₁ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω), IsCentredPoint (centerSubalgebraSupAdjoin R₁' a) R₁'.x π →
    (withFirstChart Z R₁' hden hmono habove hnu).LiesUnder π Q₀ → X.Close Q₀ Q₁ →
    ∃ π' : centerSubalgebraSupAdjoin R₁' a →ₐ[k] Ω, IsInUnitBallOf R₁'.x π π' ∧ (withFirstChart Z R₁' hden hmono habove hnu).LiesUnder π' Q₁ ∧
      ∀ f : centerSubalgebraSupAdjoin R₁' a, ((f : Ω) = Y.u ∨ ∃ i, (f : Ω) = Z.b i) → π' f = π f
  intro π Q₀ Q₁ hπ hU hC
  have h : centerSubalgebraSupAdjoin Z.R₁ a ≤ centerSubalgebraSupAdjoin R₁' a := CenteredPointExtension.centerSubalgebraAdjoin_mono hT.1.1.1
  have hρ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (π.comp (Subalgebra.inclusion h)) := CenteredPointExtension.isCenteredPoint_comp_inclusion hT.1 h π hπ
  have hUρ : Z.LiesUnder (π.comp (Subalgebra.inclusion h)) Q₀ := by
    refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · rw [AlgHom.comp_apply]; exact hU.1 f f₀ _ hf hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
    · rw [AlgHom.comp_apply]; exact hU.2 i f₀ _ hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
  obtain ⟨ρ', hSubBall, hU', hub⟩ := hOK _ Q₀ Q₁ hρ hUρ hC
  have hρ' := CenteredPointExtension.isCenteredPoint_of_isInUnitBallOf hρ hSubBall
  obtain ⟨π', hπ', hcomp⟩ := CenteredPointExtension.exists_isCenteredPoint_extension_centerSubalgebraAdjoin hTP hP1 Z.R₁ R₁' hT hGb h ρ' hρ'
  have hval : ∀ (f : centerSubalgebraSupAdjoin Z.R₁ a) (g : centerSubalgebraSupAdjoin R₁' a), (g : Ω) = f → π' g = ρ' f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, ← AlgHom.comp_apply, hcomp]
  have hvalπ : ∀ (f : centerSubalgebraSupAdjoin Z.R₁ a) (g : centerSubalgebraSupAdjoin R₁' a), (g : Ω) = f → π g = (π.comp (Subalgebra.inclusion h)) f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, AlgHom.comp_apply]
  have c13 : (X.C₁.R : Set Ω) ⊆ X.C₃.R := fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)
  refine ⟨π', ?_, ?_, ?_⟩
  · apply CenteredPointExtension.isInUnitBallOf_of_comp_inclusion hT h π π' hπ hπ'
    rw [hcomp]; exact hSubBall
  · refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · have hm : Z.Qb f ∈ Z.R₁.R := (Z.above f (c13 hf)).1
      exact (hU'.1 f f₀ ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ hf hf0 rfl).trans (hval _ f₁ hf1).symm
    · have hm : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      exact (hU'.2 i f₀ ⟨_, hm⟩ hf0 rfl).trans (hval _ f₁ hf1).symm
  · intro f hf
    have hm : (f : Ω) ∈ Z.R₁.R := by
      rcases hf with hf | ⟨i, hf⟩
      · rw [hf]; have := variables_mem_centerRing Z 0; rwa [variables_zero] at this
      · rw [hf]; have := variables_mem_centerRing Z i.succ; rwa [variables_succ] at this
    rw [hval ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ f rfl, hub ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ hf, hvalπ ⟨_, CenteredPointExtension.centerRing_le_centerSubalgebraAdjoin Z.R₁ hm⟩ f rfl]

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
