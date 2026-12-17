import Desingularization.SemistableReduction.StableCharts.BallConclusion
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

theorem eq_inclusion_mk {A B : Subalgebra k Ω} (h : A ≤ B) (f : B) (hf : (f : Ω) ∈ A) :
    f = Subalgebra.inclusion h ⟨f, hf⟩ := Subtype.ext (by rw [Subalgebra.coe_inclusion])

theorem ballConclusion_of_comp_inclusion (Z : LaterGaussExtension Y) (R R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (h : R.R ≤ R₀.R)
    (hres : ∀ π', InUnitBall (normValuation Ω) R₀.R R₀.x π' → InUnitBall (normValuation Ω) R.R R.x (π'.comp (Subalgebra.inclusion h)))
    (hext : ∀ π', InUnitBall (normValuation Ω) R.R R.x π' →
      ∃ π'', InUnitBall (normValuation Ω) R₀.R R₀.x π'' ∧ π''.comp (Subalgebra.inclusion h) = π')
    (hz : ∀ i, parameterAndGaussVariables Z i ∈ R.R) (hC : (X.C₂.R : Set Ω) ⊆ R.R) (π : R₀.R →ₐ[k] Ω)
    (hc : BallConclusion Z R (π.comp (Subalgebra.inclusion h))) : BallConclusion Z R₀ π := by
  obtain ⟨π₁, hb, c1, ⟨s, hs, c2⟩, c3⟩ := hc
  have mz : ∀ f : R₀.R, (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) ∈ R.R := fun f hf => by
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf; rw [← hi]; exact hz i
  refine ⟨π₁, hb, fun f f₁ hf hff => ?_, ⟨s, hs, fun π₂ h₂ => c2 π₂ (fun b g hg => ?_)⟩, fun l c hc => ?_⟩
  · rw [c1 ⟨f, mz f hf⟩ f₁ hf hff, AlgHom.comp_apply, ← eq_inclusion_mk h f (mz f hf)]
  · rw [AlgHom.comp_apply]; exact h₂ b _ ((Subalgebra.coe_inclusion h g).trans hg)
  · rw [← c3 l c hc]
    constructor
    · rintro ⟨π', hπ', m1, m2⟩
      refine ⟨π'.comp (Subalgebra.inclusion h), hres π' hπ', fun g hg => ?_, fun π₂ h₂ b g hg => ?_⟩
      · rw [AlgHom.comp_apply, AlgHom.comp_apply]
        exact m1 _ (by rw [Subalgebra.coe_inclusion]; exact hg)
      · rw [AlgHom.comp_apply]
        refine m2 π₂ (fun b' f' hf' => ?_) b _ ((Subalgebra.coe_inclusion h g).trans hg)
        have hm : (f' : Ω) ∈ R.R := by rw [hf']; exact hC (coe_chartSubring_mem_localRing b')
        rw [show π f' = π (Subalgebra.inclusion h ⟨f', hm⟩) from congrArg π (eq_inclusion_mk h f' hm)]
        exact h₂ b' ⟨f', hm⟩ hf'
    · rintro ⟨π'R, hπ'R, m1, m2⟩
      obtain ⟨π', hπ', hc'⟩ := hext π'R hπ'R
      have hv' : ∀ g : R.R, π' (Subalgebra.inclusion h g) = π'R g := fun g => by
        have := AlgHom.congr_fun hc' g; rwa [AlgHom.comp_apply] at this
      refine ⟨π', hπ', fun f hf => ?_, fun π₂ h₂ b f hf => ?_⟩
      · have hm := mz f hf
        rw [show π' f = π' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π' (eq_inclusion_mk h f hm), hv',
          m1 ⟨f, hm⟩ hf, AlgHom.comp_apply, ← eq_inclusion_mk h f hm]
      · have hm : (f : Ω) ∈ R.R := by rw [hf]; exact hC (firstChart_subset_secondChart X (coe_chartSubring_mem_localRing b))
        rw [show π' f = π' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π' (eq_inclusion_mk h f hm), hv']
        exact m2 π₂ (fun b' g hg => by
          rw [AlgHom.comp_apply]; exact h₂ b' _ ((Subalgebra.coe_inclusion h g).trans hg)) b ⟨f, hm⟩ hf

theorem ballConclusion_of_ballConclusionOnChart (Z : LaterGaussExtension Y) (R₁' : MonomialChart (normValuation Ω) Z.Qb.fieldRange) (h : Z.R₁.R ≤ R₁'.R)
    (hres : ∀ π', InUnitBall (normValuation Ω) R₁'.R R₁'.x π' → InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x (π'.comp (Subalgebra.inclusion h)))
    (hext : ∀ π', InUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π' →
      ∃ π'', InUnitBall (normValuation Ω) R₁'.R R₁'.x π'' ∧ π''.comp (Subalgebra.inclusion h) = π')
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (π : R₀.R →ₐ[k] Ω)
    (hc : BallConclusionOnChart Z R₁' R₀ π) : BallConclusion Z R₀ π := by
  obtain ⟨π₁', hb, c1, ⟨s, hs, c2⟩, c3⟩ := hc
  have mz : ∀ f : R₁'.R, (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) ∈ Z.R₁.R := fun f hf => by
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf; rw [← hi]; exact variables_mem_chart Z i
  refine ⟨π₁'.comp (Subalgebra.inclusion h), hres π₁' hb, fun f f₁ hf hff => ?_,
    ⟨s, hs, fun π₂ h₂ b f₁ hf₁ => ?_⟩, fun l c hc => ?_⟩
  · rw [AlgHom.comp_apply]; exact c1 f _ hf (hff.trans (Subalgebra.coe_inclusion h f₁).symm)
  · rw [AlgHom.comp_apply]; exact c2 π₂ h₂ b _ ((Subalgebra.coe_inclusion h f₁).trans hf₁)
  · refine Iff.trans (c3 l c hc) ?_
    constructor
    · rintro ⟨π'', hπ'', m1, m2⟩
      refine ⟨π''.comp (Subalgebra.inclusion h), hres π'' hπ'', fun g hg => ?_, fun π₂ h₂ b g hg => ?_⟩
      · rw [AlgHom.comp_apply, AlgHom.comp_apply]
        exact m1 _ (by rw [Subalgebra.coe_inclusion]; exact hg)
      · rw [AlgHom.comp_apply]
        refine m2 π₂ (fun b' f' hf' => ?_) b _ ((Subalgebra.coe_inclusion h g).trans hg)
        have hm : (f' : Ω) ∈ Z.R₁.R := by rw [hf']; exact embedding_mem_chart Z b'
        rw [show π₁' f' = π₁' (Subalgebra.inclusion h ⟨f', hm⟩) from congrArg π₁' (eq_inclusion_mk h f' hm)]
        exact h₂ b' ⟨f', hm⟩ hf'
    · rintro ⟨π'R, hπ'R, m1, m2⟩
      obtain ⟨π'', hπ'', hc'⟩ := hext π'R hπ'R
      have hv' : ∀ g : Z.R₁.R, π'' (Subalgebra.inclusion h g) = π'R g := fun g => by
        have := AlgHom.congr_fun hc' g; rwa [AlgHom.comp_apply] at this
      refine ⟨π'', hπ'', fun f hf => ?_, fun π₂ h₂ b f hf => ?_⟩
      · have hm := mz f hf
        rw [show π'' f = π'' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π'' (eq_inclusion_mk h f hm), hv',
          m1 ⟨f, hm⟩ hf, AlgHom.comp_apply, ← eq_inclusion_mk h f hm]
      · have hm : (f : Ω) ∈ Z.R₁.R := by rw [hf]; exact embedding_mem_chart Z (liftToSecond b)
        rw [show π'' f = π'' (Subalgebra.inclusion h ⟨f, hm⟩) from congrArg π'' (eq_inclusion_mk h f hm), hv']
        exact m2 π₂ (fun b' g hg => by
          rw [AlgHom.comp_apply]; exact h₂ b' _ ((Subalgebra.coe_inclusion h g).trans hg)) b ⟨f, hm⟩ hf

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
