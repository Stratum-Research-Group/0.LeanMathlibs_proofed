import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitBallInclusion
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement Desingularization.SemistableReduction.FormalFlows.ToricRefinementExistence
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem hasBallLifting_withFirstChart (hTP : PointsExtendToToricRefinement k Ω) (hP1 : ExistsProductChart k Ω) (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω]
    [Desingularization.PerfectBaseField k] (Z : LaterGaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₁' : MonomialChart (normValuation Ω) Z.Qb.fieldRange) (hT : IsToricRefinement Z.R₁ R₁')
    (hden : R₁'.HasMonomialDenominatorsOver (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb))
    (hmono : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i))
    (habove : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)))
    (hnu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f))
    (hOK : Z.HasBallLifting) : (withFirstChart Z R₁' hden hmono habove hnu).HasBallLifting := by
  show ∀ (π : productChartRing R₁' a →ₐ[k] Ω) (Q₀ Q₁ : productChartRing X.C₁ a →ₐ[k] Ω), IsCentredPoint (productChartRing R₁' a) R₁'.x π →
    (withFirstChart Z R₁' hden hmono habove hnu).IsPointUnder π Q₀ → X.Close Q₀ Q₁ →
    ∃ π' : productChartRing R₁' a →ₐ[k] Ω, InUnitBallOf R₁'.x π π' ∧ (withFirstChart Z R₁' hden hmono habove hnu).IsPointUnder π' Q₁ ∧
      ∀ f : productChartRing R₁' a, ((f : Ω) = Y.u ∨ ∃ i, (f : Ω) = Z.b i) → π' f = π f
  intro π Q₀ Q₁ hπ hU hC
  have h : productChartRing Z.R₁ a ≤ productChartRing R₁' a := UnitTimesMonomial.productChartRing_mono hT.1.1.1
  have hρ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (π.comp (Subalgebra.inclusion h)) := UnitTimesMonomial.isCentredPoint_comp_inclusion hT.1 h π hπ
  have hUρ : Z.IsPointUnder (π.comp (Subalgebra.inclusion h)) Q₀ := by
    refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · rw [AlgHom.comp_apply]; exact hU.1 f f₀ _ hf hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
    · rw [AlgHom.comp_apply]; exact hU.2 i f₀ _ hf0 (by rw [Subalgebra.coe_inclusion]; exact hf1)
  obtain ⟨ρ', hSubBall, hU', hub⟩ := hOK _ Q₀ Q₁ hρ hUρ hC
  have hρ' := UnitTimesMonomial.isCentredPoint_of_inUnitBallOf hρ hSubBall
  obtain ⟨π', hπ', hcomp⟩ := UnitTimesMonomial.exists_isCentredPoint_extension_productChartRing hTP hP1 Z.R₁ R₁' hT hGb h ρ' hρ'
  have hval : ∀ (f : productChartRing Z.R₁ a) (g : productChartRing R₁' a), (g : Ω) = f → π' g = ρ' f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, ← AlgHom.comp_apply, hcomp]
  have hvalπ : ∀ (f : productChartRing Z.R₁ a) (g : productChartRing R₁' a), (g : Ω) = f →
      π g = (π.comp (Subalgebra.inclusion h)) f := by
    intro f g hg
    have e : g = Subalgebra.inclusion h f := Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hg)
    rw [e, AlgHom.comp_apply]
  have c13 : (X.C₁.R : Set Ω) ⊆ X.C₃.R := fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)
  refine ⟨π', ?_, ?_, ?_⟩
  · apply UnitTimesMonomial.inUnitBallOf_of_comp_inclusion hT h π π' hπ hπ'
    rw [hcomp]; exact hSubBall
  · refine ⟨fun f f₀ f₁ hf hf0 hf1 => ?_, fun i f₀ f₁ hf0 hf1 => ?_⟩
    · have hm : Z.Qb f ∈ Z.R₁.R := (Z.above f (c13 hf)).1
      exact (hU'.1 f f₀ ⟨_, UnitTimesMonomial.localRing_le_productChartRing Z.R₁ hm⟩ hf hf0 rfl).trans (hval _ f₁ hf1).symm
    · have hm : a i ∈ productChartRing Z.R₁ a :=
        le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      exact (hU'.2 i f₀ ⟨_, hm⟩ hf0 rfl).trans (hval _ f₁ hf1).symm
  · intro f hf
    have hm : (f : Ω) ∈ Z.R₁.R := by
      rcases hf with hf | ⟨i, hf⟩
      · rw [hf]; have := variables_mem_chart Z 0; rwa [variables_zero] at this
      · rw [hf]; have := variables_mem_chart Z i.succ; rwa [variables_succ] at this
    rw [hval ⟨_, UnitTimesMonomial.localRing_le_productChartRing Z.R₁ hm⟩ f rfl, hub ⟨_, UnitTimesMonomial.localRing_le_productChartRing Z.R₁ hm⟩ hf, hvalπ ⟨_, UnitTimesMonomial.localRing_le_productChartRing Z.R₁ hm⟩ f rfl]

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
