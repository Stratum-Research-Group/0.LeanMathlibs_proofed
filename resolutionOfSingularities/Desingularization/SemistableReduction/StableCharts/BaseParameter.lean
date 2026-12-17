import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.ChartSubringInclusions
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.SemistableReduction.StableCharts.NormValuationCase
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace TowerExtensions
namespace UnitBallLifting
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

abbrev baseParam (Y : PushedValuation X) : Fin X.e → Ω := Y.s' / fun _ => Y.u

theorem nnnorm_baseParam_le_radius : ∀ i, ‖baseParam Y i‖₊ ≤ X.ρ := by
  intro j
  have h1 : ‖Y.s' j‖₊ = 1 := by
    have := Y.gauss.1 (Fin.natAdd 1 (Fin.castAdd X.e j))
    rw [Fin.append_right, Fin.append_right, Fin.append_left] at this
    exact this.trans (Pi.one_apply _)
  have hu : ‖Y.u‖₊ = Y.ru := by
    have := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
    rw [Fin.append_left, Fin.append_left] at this
    exact this
  show ‖Y.s' j / Y.u‖₊ ≤ X.ρ
  rw [nnnorm_div, h1, hu, div_le_iff₀ Y.ru_pos]
  exact Y.ru_gt.le

theorem exists_extend_localHenselization_inUnitBall (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hPointsExtend : PointsExtendToHenselization k Ω)
    {L : IntermediateField k Ω} (R₀ : MonomialChart (normValuation Ω) L) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R)
    (π : R₀.R →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) R₀.R R₀.x π) :
    ∃ h : R₀.R ≤ S, ∃ πS : S →ₐ[k] Ω, InUnitBall (normValuation Ω) S R₀.x πS ∧ πS.comp (Subalgebra.inclusion h) = π := by
  have h : R₀.R ≤ S := fun f hf => by
    show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization_of_mem hf
  obtain ⟨πS, h1, h2⟩ := NormValuationDescent.pointExtendsToHenselization_normValuation (normValuation_algebraMap_eq_one_of_largeField hB) hPointsExtend L R₀ S h hS π hπ.1
  refine ⟨h, πS, ⟨h1, fun i f hf => ?_⟩, h2⟩
  have hx : R₀.x i ∈ R₀.R := (R₀.x_mem i).1
  have e : f = Subalgebra.inclusion h ⟨R₀.x i, hx⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hf)
  have h2' := AlgHom.congr_fun h2 ⟨R₀.x i, hx⟩
  rw [AlgHom.comp_apply] at h2'
  rw [e, h2', Subalgebra.coe_inclusion]
  exact hπ.2 i ⟨R₀.x i, hx⟩ rfl

theorem algHom_ext_sup_adjoin {B : Subalgebra k Ω} {s : Set Ω} (P P' : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) →ₐ[k] Ω)
    (h1 : ∀ f (hf : f ∈ B), P ⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩ =
      P' ⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩)
    (h2 : ∀ f (hf : f ∈ s), P ⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
      (Algebra.subset_adjoin hf))⟩ = P' ⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
      (Algebra.subset_adjoin hf))⟩) : P = P' := by
  let E : Subalgebra k Ω := (AlgHom.equalizer P P').map (localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)).val
  have hE : ∀ g (hg : g ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)), g ∈ E → P ⟨g, hg⟩ = P' ⟨g, hg⟩ := by
    rintro g hg ⟨y, hy, rfl⟩
    exact hy
  have hle : B ⊔ Algebra.adjoin k s ≤ E :=
    sup_le (fun f hf => ⟨⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩, h1 f hf, rfl⟩)
      (Algebra.adjoin_le fun f hf => ⟨⟨f, le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
        (Algebra.subset_adjoin hf))⟩, h2 f hf, rfl⟩)
  ext ⟨f, hf⟩
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := id hf
  have hgT : g ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := le_localizationAtCenterSubalgebra _ hg
  have hhT : h ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := le_localizationAtCenterSubalgebra _ hh
  have hiT : h⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := inv_mem_localizationAtCenterSubalgebra hhT hh1
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have m1 : (⟨f, hf⟩ : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)) * ⟨h, hhT⟩ = ⟨g, hgT⟩ :=
    Subtype.ext (show f * h = g by rw [hfe, div_mul_cancel₀ _ hh0])
  have m2 : (⟨h, hhT⟩ : localizationAtCenterSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)) * ⟨h⁻¹, hiT⟩ = 1 :=
    Subtype.ext (show h * h⁻¹ = 1 from mul_inv_cancel₀ hh0)
  have eg := hE g hgT (hle hg)
  have eh := hE h hhT (hle hh)
  have hPh : P ⟨h, hhT⟩ ≠ 0 := fun h0 => by
    have := congrArg P m2
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have a1 := congrArg P m1
  have a2 := congrArg P' m1
  rw [map_mul] at a1 a2
  rw [← eh, ← eg, ← a1] at a2
  exact (mul_right_cancel₀ hPh a2).symm

theorem productChartRing_algHom_ext (P P' : productChartRing X.C₁ a →ₐ[k] Ω)
    (h1 : ∀ b : chartSubring X.C₁, P ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ = P' ⟨_, firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩)
    (ha : ∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P f = P' f) : P = P' := by
  refine algHom_ext_sup_adjoin P P' (fun f hf => ?_) (fun f hf => ?_)
  · obtain ⟨b, rfl⟩ := exists_chartSubring_coe_eq hf
    exact h1 b
  · obtain ⟨i, rfl⟩ := hf
    exact ha i _ rfl

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 := by
  obtain ⟨e, -, he, c, rfl⟩ := hb
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i))

theorem isCentredPoint_val (Z : LaterGaussExtension Y) (hB : LargeField k Ω) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) :
    IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x (productChartRing Z.R₁ a).val := by
  have hle : ∀ f ∈ productChartRing Z.R₁ a, normValuation Ω f ≤ 1 := valuation_le_one_of_mem_localizationAtCenterSubalgebra (valuation_le_one_of_mem_sup_adjoin (normValuation_algebraMap_eq_one_of_largeField hB)
    (fun f hf => UnitBallMonomials.valuation_le_one Z.R₁ ⟨f, hf⟩) (by rintro _ ⟨i, rfl⟩; exact (hGb.1 i).le))
  refine ⟨fun f => ⟨?_, id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩
  have := hle f f.2
  rw [Subalgebra.coe_val, ← NNReal.coe_le_coe] at *
  exact this

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
