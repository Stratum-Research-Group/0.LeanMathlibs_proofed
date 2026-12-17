import Desingularization.LogResolution.StableChartRefinement.RelativelyClose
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

theorem movesBoundaryByUnits_of_isCompatibleAutomorphism (hg : IsCompatibleAutomorphism Z g) (E : InvariantHenselization Z g) : E.MovesBoundaryByUnits g := by
  intro i
  have hx := Z.R₁.monomialCoords_ne_zero i
  refine ⟨g (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have : g (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by rw [E.hS]; exact h
    exact this
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem norm_symm_apply_of_isCompatibleAutomorphism (hg : IsCompatibleAutomorphism Z g) : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]

theorem movesBoundaryByUnits_symm_of_isCompatibleAutomorphism (hg : IsCompatibleAutomorphism Z g) (E : InvariantHenselization Z g) : E.MovesBoundaryByUnits g.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := movesBoundaryByUnits_of_isCompatibleAutomorphism hg E i
  have hw1' : ‖g.symm w‖ = 1 := by rw [norm_symm_apply_of_isCompatibleAutomorphism hg]; exact hw1
  have hw0 : g.symm w ≠ 0 := by intro h; rw [h, norm_zero] at hw1'; exact zero_ne_one hw1'
  refine ⟨(g.symm w)⁻¹, E.inv _ (E.gS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g.symm (Z.R₁.x i) * g.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

theorem isPoint_compAutomorphism (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) : E.IsPoint (E.compAutomorphism h hh σ) := by
  refine ⟨fun f => ⟨(hσ.1 ⟨h f, hh _ f.2⟩).1, fun hf => (hσ.1 ⟨h f, hh _ f.2⟩).2 ?_⟩, fun i => Fin.elim0 i⟩
  show ‖h (f : Ω)‖ < 1
  rw [hiso]; exact hf

theorem norm_apply_eq_one_of_norm_eq_one (E : InvariantHenselization Z g) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (w : Ω) (hw : w ∈ E.S) (hw1 : ‖w‖ = 1) :
    ‖σ ⟨w, hw⟩‖ = 1 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  have hi := E.inv w hw hw1
  have hm : (⟨w, hw⟩ : E.S) * ⟨w⁻¹, hi⟩ = 1 := Subtype.ext (by simp [hw0])
  have e := congrArg (fun z => ‖σ z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at e
  have a1 := (hσ.1 ⟨w, hw⟩).1
  have a2 := (hσ.1 ⟨w⁻¹, hi⟩).1
  nlinarith [norm_nonneg (σ ⟨w, hw⟩), norm_nonneg (σ ⟨w⁻¹, hi⟩)]

theorem restrictToAdjoin_compAutomorphism_monomialCoords (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω)
    (i : Fin Z.R₁.r) (w : Ω) (hw : w ∈ E.S) (he : h (Z.R₁.x i) = Z.R₁.x i * w) (f : centerSubalgebraSupAdjoin Z.R₁ a)
    (hf : (f : Ω) = Z.R₁.x i) :
    E.restrictToAdjoin (E.compAutomorphism h hh σ) f = E.restrictToAdjoin σ ⟨Z.R₁.x i, hf ▸ f.2⟩ * σ ⟨w, hw⟩ := by
  simp only [InvariantHenselization.restrictToAdjoin_apply, InvariantHenselization.compAutomorphism_apply]
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul]
  rw [hf, he]

theorem isCenteredPoint_restrictToAdjoin_compAutomorphism (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (hr : E.MovesBoundaryByUnits h) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ)) :
    IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin (E.compAutomorphism h hh σ)) := by
  have hp := isPoint_compAutomorphism E h hh hiso σ hσ
  refine ⟨fun f => hp.1 ⟨f, E.adjoin_le f.2⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [restrictToAdjoin_compAutomorphism_monomialCoords E h hh σ i w hw he f hf, norm_mul, norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1, mul_one]
  exact hσ'.2 i _ rfl

theorem isInUnitBallOf_compAutomorphism (E : InvariantHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hr : E.MovesBoundaryByUnits h)
    (σ σ' : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : E.IsPoint σ') (hp : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (E.restrictToAdjoin σ))
    (hs : IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin σ) (E.restrictToAdjoin σ')) (hc : ∃ θ : ℝ, θ < 1 ∧ ∀ f, ‖σ' f - σ f‖ ≤ θ) :
    IsInUnitBallOf Z.R₁.x (E.restrictToAdjoin (E.compAutomorphism h hh σ)) (E.restrictToAdjoin (E.compAutomorphism h hh σ')) := by
  obtain ⟨θ, hθ, hc⟩ := hc
  refine ⟨⟨θ, hθ, fun f => hc ⟨h f, hh _ (E.adjoin_le f.2)⟩⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [restrictToAdjoin_compAutomorphism_monomialCoords E h hh σ i w hw he f hf, restrictToAdjoin_compAutomorphism_monomialCoords E h hh σ' i w hw he f hf]
  have r1 : IsRelativelyClose (E.restrictToAdjoin σ ⟨Z.R₁.x i, hf ▸ f.2⟩) (E.restrictToAdjoin σ' ⟨Z.R₁.x i, hf ▸ f.2⟩) := hs.2 i _ rfl
  have r2 : IsRelativelyClose (σ ⟨w, hw⟩) (σ' ⟨w, hw⟩) := by
    unfold IsRelativelyClose; rw [norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1]; exact (hc _).trans_lt hθ
  exact isRelativelyClose_mul r1 r2

end
end CompatibleAutomorphisms
end ChartDynamics
end Desingularization.LogResolution.PushedBall
