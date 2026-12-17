import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ChartRingInProductChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ExtensionToCenterSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem algHom_eq_on_adjoin_of_eq_on_generators {Hs : Set Ω} {R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (Γ₀ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (π₁ : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    {G : Set Ω} (hGH : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) (hAdjoinLeR : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G ≤ R)
    (h : ∀ t (ht : t ∈ G), Γ₀ ⟨t, hGH (Algebra.subset_adjoin ht)⟩ = π₁ ⟨t, hAdjoinLeR (Algebra.subset_adjoin ht)⟩) :
    ∀ t (ht : t ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) G), Γ₀ ⟨t, hGH ht⟩ = π₁ ⟨t, hAdjoinLeR ht⟩ := by
  intro t ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    have e1 : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c, hGH (Subalgebra.algebraMap_mem _ c)⟩ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) =
        algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) c := rfl
    have e2 : (⟨algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω c, hAdjoinLeR (Subalgebra.algebraMap_mem _ c)⟩ : R) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) R c := rfl
    rw [e1, e2, AlgHom.commutes, AlgHom.commutes]
  | add x y hx hy ihx ihy =>
    have e1 : (⟨x + y, hGH (add_mem hx hy)⟩ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) = ⟨x, hGH hx⟩ + ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x + y, hAdjoinLeR (add_mem hx hy)⟩ : R) = ⟨x, hAdjoinLeR hx⟩ + ⟨y, hAdjoinLeR hy⟩ := rfl
    rw [e1, e2, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e1 : (⟨x * y, hGH (mul_mem hx hy)⟩ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) = ⟨x, hGH hx⟩ * ⟨y, hGH hy⟩ := rfl
    have e2 : (⟨x * y, hAdjoinLeR (mul_mem hx hy)⟩ : R) = ⟨x, hAdjoinLeR hx⟩ * ⟨y, hAdjoinLeR hy⟩ := rfl
    rw [e1, e2, map_mul, map_mul, ihx, ihy]

theorem exists_near_algHom_eq_of_eq_centerSubalgebra {B₀ T R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω} (hR : R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀) (hB₀T : B₀ ≤ T) (Γ Γ₀ : T →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (π₁ : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₁ : ∀ f, ‖π₁ f‖ ≤ 1)
    (h0 : ∀ t (h1 : t ∈ T) (h2 : t ∈ R), t ∈ B₀ → Γ₀ ⟨t, h1⟩ = π₁ ⟨t, h2⟩) (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧ ∀ t (ht : t ∈ R) (htH : t ∈ T), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  subst hR
  let φ : B₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := Γ.comp (Subalgebra.inclusion hB₀T)
  have hφv : ∀ f : B₀, φ f = Γ ⟨f, hB₀T f.2⟩ := fun _ => rfl
  have hφ : ∀ f : B₀, ‖φ f - π₁ (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀) f)‖ < 1 := by
    intro f
    have e1 : Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀) f = ⟨(f : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B₀ f.2⟩ :=
      Subtype.ext rfl
    rw [e1, hφv, ← h0 (f : Ω) (hB₀T f.2) _ f.2]
    exact hcl _
  obtain ⟨φ', hφ'e, hφ'n⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_extension_to_centerSubalgebra π₁ hπ₁ φ hφ
  refine ⟨φ', hφ'n, fun t htc htH => ?_⟩
  obtain ⟨g, h, hh, hq⟩ := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_eq_div_of_mem_centerSubalgebra htc
  have hn : ‖φ h‖ = 1 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_apply_eq_one_of_norm_sub_lt_one π₁ hπ₁ φ hφ hh
  have hΓh : φ h ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one hn
  have h0' : (h : Ω) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ne_zero_of_norm_eq_one hh
  have ethg : t * (h : Ω) = g := by rw [hq]; field_simp
  have e1 : φ' ⟨t, htc⟩ * φ h = φ g := by
    rw [← hφ'e, ← hφ'e, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  have e2 : Γ ⟨t, htH⟩ * φ h = φ g := by
    rw [hφv, hφv, ← map_mul]
    congr 1
    apply Subtype.ext
    show t * (h : Ω) = g
    exact ethg
  exact mul_right_cancel₀ hΓh (e1.trans e2.symm)

theorem productChartRing_eq_centerSubalgebra_adjoin (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _)))) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (((fun f => Z.Qb f) '' (H₀ : Set _)) ∪ Set.range a)) := by
  have hR : Z.R₁.R = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))) :=
    SetLike.coe_injective (by rw [hH₀]; rfl)
  show Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a)) = _
  rw [hR, Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.centerSubalgebra_sup_centerSubalgebra, Algebra.adjoin_union]

theorem exists_extension_near_of_isCenteredPoint (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    {Hs : Set Ω} (hHsH : ∀ h ∈ H₀, Z.Qb h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs) (hHsa : ∀ i, a i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs)
    (Γ Γ₀ : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (π₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x π₁)
    (h0H : ∀ h ∈ H₀, ∀ (ht : Z.Qb h ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) (htH : Z.Qb h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs),
      Γ₀ ⟨Z.Qb h, htH⟩ = π₁ ⟨Z.Qb h, ht⟩)
    (h0a : ∀ i (ht : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) (htH : a i ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs), Γ₀ ⟨a i, htH⟩ = π₁ ⟨a i, ht⟩)
    (hcl : ∀ h, ‖Γ h - Γ₀ h‖ < 1) :
    ∃ π₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω, (∀ f, ‖π₁' f - π₁ f‖ < 1) ∧
      ∀ t (ht : t ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) (htH : t ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs), π₁' ⟨t, ht⟩ = Γ ⟨t, htH⟩ := by
  have hctr := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.productChartRing_eq_centerSubalgebra_adjoin Z H₀ hH₀
  have hGH : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (((fun f => Z.Qb f) '' (H₀ : Set _)) ∪ Set.range a) ≤ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Hs := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact hHsH h hh
    · exact hHsa i
  have hAdjoinLeR : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (((fun f => Z.Qb f) '' (H₀ : Set _)) ∪ Set.range a) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a :=
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.le_centerSubalgebra (w := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) _).trans hctr.ge
  have h0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.algHom_eq_on_adjoin_of_eq_on_generators Γ₀ π₁ hGH hAdjoinLeR (by
    rintro t (⟨h, hh, rfl⟩ | ⟨i, rfl⟩)
    · exact h0H h hh _ _
    · exact h0a i _ _)
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_near_algHom_eq_of_eq_centerSubalgebra hctr hGH Γ Γ₀ π₁ (fun f => (hπ₁.1 f).1) (fun t h1 h2 ht => h0 t ht) hcl

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
