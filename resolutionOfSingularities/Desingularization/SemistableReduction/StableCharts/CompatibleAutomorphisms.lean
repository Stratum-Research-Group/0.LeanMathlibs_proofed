import Desingularization.SemistableReduction.StableCharts.RelativelyClose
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

theorem movesBoundaryByUnits_of_isCompatibleAut (hg : IsCompatibleAut Z g) (E : StableHenselization Z g) : E.MovesBoundaryByUnits g := by
  intro i
  have hx := Z.R₁.monomialCoordinates_ne_zero i
  refine ⟨g (Z.R₁.x i) / Z.R₁.x i, ?_, ?_, ?_⟩
  · have h := hg.2.2.2.2 i
    have : g (Z.R₁.x i) / Z.R₁.x i ∈ (E.S : Set Ω) := by rw [E.hS]; exact h
    exact this
  · rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx)]
  · rw [mul_div_cancel₀ _ hx]

theorem norm_symm_apply_of_isCompatibleAut (hg : IsCompatibleAut Z g) : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
  rw [← hg.1 (g.symm y), AlgEquiv.apply_symm_apply]

theorem movesBoundaryByUnits_symm_of_isCompatibleAut (hg : IsCompatibleAut Z g) (E : StableHenselization Z g) : E.MovesBoundaryByUnits g.symm := by
  intro i
  obtain ⟨w, hw, hw1, he⟩ := movesBoundaryByUnits_of_isCompatibleAut hg E i
  have hw1' : ‖g.symm w‖ = 1 := by rw [norm_symm_apply_of_isCompatibleAut hg]; exact hw1
  have hw0 : g.symm w ≠ 0 := by intro h; rw [h, norm_zero] at hw1'; exact zero_ne_one hw1'
  refine ⟨(g.symm w)⁻¹, E.inv _ (E.gS' _ hw) hw1', by rw [norm_inv, hw1', inv_one], ?_⟩
  have h2 : Z.R₁.x i = g.symm (Z.R₁.x i) * g.symm w := by
    rw [← map_mul, ← he, AlgEquiv.symm_apply_apply]
  rw [eq_mul_inv_iff_mul_eq₀ hw0]
  exact h2.symm

theorem isPoint_compAut (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) : E.IsPoint (E.compAut h hh σ) := by
  refine ⟨fun f => ⟨(hσ.1 ⟨h f, hh _ f.2⟩).1, fun hf => (hσ.1 ⟨h f, hh _ f.2⟩).2 ?_⟩, fun i => Fin.elim0 i⟩
  show ‖h (f : Ω)‖ < 1
  rw [hiso]; exact hf

theorem norm_apply_eq_one_of_norm_eq_one (E : StableHenselization Z g) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (w : Ω) (hw : w ∈ E.S) (hw1 : ‖w‖ = 1) :
    ‖σ ⟨w, hw⟩‖ = 1 := by
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  have hi := E.inv w hw hw1
  have hm : (⟨w, hw⟩ : E.S) * ⟨w⁻¹, hi⟩ = 1 := Subtype.ext (by simp [hw0])
  have e := congrArg (fun z => ‖σ z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at e
  have a1 := (hσ.1 ⟨w, hw⟩).1
  have a2 := (hσ.1 ⟨w⁻¹, hi⟩).1
  nlinarith [norm_nonneg (σ ⟨w, hw⟩), norm_nonneg (σ ⟨w⁻¹, hi⟩)]

theorem restrictBase_compAut_apply_monomialCoordinate (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (σ : E.S →ₐ[k] Ω)
    (i : Fin Z.R₁.r) (w : Ω) (hw : w ∈ E.S) (he : h (Z.R₁.x i) = Z.R₁.x i * w) (f : productChartRing Z.R₁ a)
    (hf : (f : Ω) = Z.R₁.x i) :
    E.restrictBase (E.compAut h hh σ) f = E.restrictBase σ ⟨Z.R₁.x i, hf ▸ f.2⟩ * σ ⟨w, hw⟩ := by
  simp only [StableHenselization.restrictBase_apply, StableHenselization.compAut_apply]
  rw [← map_mul]
  congr 1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul]
  rw [hf, he]

theorem isCentredPoint_restrictBase_compAut (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hiso : ∀ y, ‖h y‖ = ‖y‖)
    (hr : E.MovesBoundaryByUnits h) (σ : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ)) :
    IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase (E.compAut h hh σ)) := by
  have hp := isPoint_compAut E h hh hiso σ hσ
  refine ⟨fun f => hp.1 ⟨f, E.baseRing_le f.2⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [restrictBase_compAut_apply_monomialCoordinate E h hh σ i w hw he f hf, norm_mul, norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1, mul_one]
  exact hσ'.2 i _ rfl

theorem inUnitBallOf_restrictBase_compAut (E : StableHenselization Z g) (h : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h f ∈ E.S) (hr : E.MovesBoundaryByUnits h)
    (σ σ' : E.S →ₐ[k] Ω) (hσ : E.IsPoint σ) (hσ' : E.IsPoint σ') (hp : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (E.restrictBase σ))
    (hs : InUnitBallOf Z.R₁.x (E.restrictBase σ) (E.restrictBase σ')) (hc : ∀ f, ‖σ' f - σ f‖ < 1) :
    InUnitBallOf Z.R₁.x (E.restrictBase (E.compAut h hh σ)) (E.restrictBase (E.compAut h hh σ')) := by
  refine ⟨fun f => hc ⟨h f, hh _ (E.baseRing_le f.2)⟩, fun i f hf => ?_⟩
  obtain ⟨w, hw, hw1, he⟩ := hr i
  rw [restrictBase_compAut_apply_monomialCoordinate E h hh σ i w hw he f hf, restrictBase_compAut_apply_monomialCoordinate E h hh σ' i w hw he f hf]
  have r1 : IsRelativelyClose (E.restrictBase σ ⟨Z.R₁.x i, hf ▸ f.2⟩) (E.restrictBase σ' ⟨Z.R₁.x i, hf ▸ f.2⟩) := hs.2 i _ rfl
  have r2 : IsRelativelyClose (σ ⟨w, hw⟩) (σ' ⟨w, hw⟩) := by
    unfold IsRelativelyClose; rw [norm_apply_eq_one_of_norm_eq_one E σ hσ w hw hw1]; exact hc _
  exact isRelativelyClose_mul r1 r2

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
