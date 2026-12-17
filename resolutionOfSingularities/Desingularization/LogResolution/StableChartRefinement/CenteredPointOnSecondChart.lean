import Desingularization.LogResolution.StableChartRefinement.CoordinateMoveCenteredPoints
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

theorem exists_isCenteredPoint_secondChart_of_point (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R) (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i))
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS)
    (P : Point Z) (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) :
    ∃ Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) ∧
      ∀ (b : centerSubring X.C₂) (z : S), (z : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = πS z := by
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf
  have h2S : X.C₂.R ≤ S := fun f hf => hRS (hC₂ hf)
  let φ : X.C₂.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have := IsInUnitBall.normValuation_sub_lt_one hπ (Subalgebra.inclusion h2S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨Ph, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_centerRing X.C₂) hGa φ hφ
  have hπn : ∀ f : S, ‖πS f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ f)
  have hπx : ∀ j, ‖πS ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ - R₀.x j‖ < ‖R₀.x j‖ := fun j =>
    NNReal.coe_lt_coe.2 (hπ.2 j ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ rfl)
  have hPhB : ∀ (f : centerSubalgebraSupAdjoin X.C₂ a) (g : Ω) (hg : g ∈ X.C₂.R), (f : Ω) = g → Ph f = πS ⟨g, h2S hg⟩ := by
    intro f g hg hf
    rw [extension_apply_eq_of_coe_eq φ Ph hP f ⟨g, hg⟩ hf, AlgHom.comp_apply]
    rfl
  refine ⟨Ph, isCenteredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) Ph hnear (fun i f hf => ?_), ?_, fun b z hz => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hPhB f _ hxR hf]
    exact norm_apply_eq_of_isMonomial R₀ S hRS πS hπn hπx (hMono i) (hC₂ hxR)
  · apply algHom_ext_centerSubalgebraAdjoin
    · intro b
      have hb2 : ((b : K) : Ω) ∈ X.C₂.R := firstChart_subset_secondChart X (coe_mem_centerRing b)
      rw [hP1 _ ⟨((b : K) : Ω), h2S hb2⟩ rfl, AlgHom.comp_apply,
        hPhB (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩) ((b : K) : Ω) hb2
          (Subalgebra.coe_inclusion _ _)]
    · intro i f hf
      rw [hPa i f hf, AlgHom.comp_apply, extension_apply_eq_tuple_of_coe_eq φ Ph hP _ i ((Subalgebra.coe_inclusion _ _).trans hf)]
  · show Ph ⟨((b : K) : Ω), secondChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = πS z
    rw [hPhB _ _ (coe_mem_centerRing b) rfl]
    exact congrArg πS (Subtype.ext hz.symm)

theorem exists_isInUnitBallOf_extension_chart (Z : GaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) (π₁ : Z.R₁.R →ₐ[k] Ω)
    (hπ : IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁) :
    ∃ ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ ∧ ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)) = π₁ ∧
      ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = a i → ρ f = a i := by
  have hφ : ∀ f : Z.R₁.R, ‖π₁ f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ f)
  obtain ⟨θ, hθ, hθ'⟩ := hπ.1
  obtain ⟨ρ, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (fun f hf => mem_of_mem_centerRing Z.R₁ hf) (norm_le_one_of_mem_centerRing Z.R₁) hGb π₁ hφ
  refine ⟨ρ, ⟨⟨θ, NNReal.coe_lt_one.2 hθ, norm_extension_sub_le (norm_le_one_of_mem_centerRing Z.R₁) (norm_eq_one_of_isGaussTuple hGb) π₁ (NNReal.coe_lt_one.2 hθ)
      (fun f => NNReal.coe_le_coe.2 (hθ' f)) ρ hP⟩, fun i f hf => ?_⟩, AlgHom.ext fun f => ?_,
    fun i f hf => extension_apply_eq_tuple_of_coe_eq π₁ ρ hP f i hf⟩
  · rw [Subalgebra.coe_val, extension_apply_eq_of_coe_eq π₁ ρ hP f ⟨_, (Z.R₁.x_mem i).1⟩ hf, hf]
    exact NNReal.coe_lt_coe.2 (hπ.2 i ⟨_, (Z.R₁.x_mem i).1⟩ rfl)
  · rw [AlgHom.comp_apply]; exact extension_apply_eq_of_coe_eq π₁ ρ hP _ f (Subalgebra.coe_inclusion _ f)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
