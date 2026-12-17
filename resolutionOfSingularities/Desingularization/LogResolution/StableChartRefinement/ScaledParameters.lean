import Desingularization.LogResolution.StableChartRefinement.GaussVariables
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartInclusions
import Desingularization.HenselianFunctions.TranslationDisc
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.HenselianIdentityPrinciple
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev scaledParameters (Y : PushedValuationWithFamilies X) : Fin X.e → Ω := Y.s' / fun _ => Y.u

theorem nnnorm_scaledParameters_le_radius : ∀ i, ‖scaledParameters Y i‖₊ ≤ X.ρ := by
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

theorem exists_extend_isInUnitBall_localHenselization (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (hPointsExtend : PointsExtendToHenselization k Ω)
    {L : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) L) (hG : R₀.IsCenterOfFiniteType κg) (hF : IsFull (normValuation Ω) L) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R)
    (π : R₀.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) :
    ∃ h : R₀.R ≤ S, ∃ πS : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x πS ∧ πS.comp (Subalgebra.inclusion h) = π := by
  have h : R₀.R ≤ S := fun f hf => by
    show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf
  obtain ⟨πS, h1, h2⟩ := HahnFieldRefinements.pointsExtendToHenselization (normValuation_algebraMap_eq_one_of_isLargeHahnField hB) hPointsExtend κg L R₀ hG hF S h hS π hπ.1
  refine ⟨h, πS, ⟨h1, fun i f hf => ?_⟩, h2⟩
  have hx : R₀.x i ∈ R₀.R := (R₀.x_mem i).1
  have e : f = Subalgebra.inclusion h ⟨R₀.x i, hx⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_inclusion]; exact hf)
  have h2' := AlgHom.congr_fun h2 ⟨R₀.x i, hx⟩
  rw [AlgHom.comp_apply] at h2'
  rw [e, h2', Subalgebra.coe_inclusion]
  exact hπ.2 i ⟨R₀.x i, hx⟩ rfl

theorem algHom_ext_centerSubalgebra_sup_adjoin {B : Subalgebra k Ω} {s : Set Ω} (P P' : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) →ₐ[k] Ω)
    (h1 : ∀ f (hf : f ∈ B), P ⟨f, le_centerSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩ =
      P' ⟨f, le_centerSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩)
    (h2 : ∀ f (hf : f ∈ s), P ⟨f, le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
      (Algebra.subset_adjoin hf))⟩ = P' ⟨f, le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
      (Algebra.subset_adjoin hf))⟩) : P = P' := by
  let E : Subalgebra k Ω := (AlgHom.equalizer P P').map (centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)).val
  have hE : ∀ g (hg : g ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)), g ∈ E → P ⟨g, hg⟩ = P' ⟨g, hg⟩ := by
    rintro g hg ⟨y, hy, rfl⟩
    exact hy
  have hle : B ⊔ Algebra.adjoin k s ≤ E :=
    sup_le (fun f hf => ⟨⟨f, le_centerSubalgebra _ ((le_sup_left : B ≤ B ⊔ Algebra.adjoin k s) hf)⟩, h1 f hf, rfl⟩)
      (Algebra.adjoin_le fun f hf => ⟨⟨f, le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k s ≤ B ⊔ Algebra.adjoin k s)
        (Algebra.subset_adjoin hf))⟩, h2 f hf, rfl⟩)
  ext ⟨f, hf⟩
  obtain ⟨g, hg, h, hh, hh1, hfe⟩ := id hf
  have hgT : g ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := le_centerSubalgebra _ hg
  have hhT : h ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := le_centerSubalgebra _ hh
  have hiT : h⁻¹ ∈ centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s) := inv_mem_centerSubalgebra hhT hh1
  have hh0 : h ≠ 0 := by rintro rfl; simp at hh1
  have m1 : (⟨f, hf⟩ : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)) * ⟨h, hhT⟩ = ⟨g, hgT⟩ :=
    Subtype.ext (show f * h = g by rw [hfe, div_mul_cancel₀ _ hh0])
  have m2 : (⟨h, hhT⟩ : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k s)) * ⟨h⁻¹, hiT⟩ = 1 :=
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

theorem algHom_ext_centerSubalgebraAdjoin (P P' : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω)
    (h1 : ∀ b : centerSubring X.C₁, P ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = P' ⟨_, firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩)
    (ha : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P f = P' f) : P = P' := by
  refine algHom_ext_centerSubalgebra_sup_adjoin P P' (fun f hf => ?_) (fun f hf => ?_)
  · obtain ⟨b, rfl⟩ := exists_centerSubring_coe_eq hf
    exact h1 b
  · obtain ⟨i, rfl⟩ := hf
    exact ha i _ rfl

theorem ne_zero_of_isMonomial {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {b : Ω} (hb : C.IsMonomial b) : b ≠ 0 := by
  obtain ⟨e, -, he, c, rfl⟩ := hb
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (C.valIndep.1 i))

theorem isCenteredPoint_val_of_isGaussTuple (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) :
    IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val := by
  have hle : ∀ f ∈ centerSubalgebraSupAdjoin Z.R₁ a, normValuation Ω f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one (normValuation_algebraMap_eq_one_of_isLargeHahnField hB)
    (fun f hf => Z.R₁.valuation_le_one hf) (by rintro _ ⟨i, rfl⟩; exact (hGb.1 i).le))
  refine ⟨fun f => ⟨?_, id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩
  have := hle f f.2
  rw [Subalgebra.coe_val, ← NNReal.coe_le_coe] at *
  exact this

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
