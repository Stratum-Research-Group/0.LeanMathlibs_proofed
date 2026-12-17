import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationChartNorms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FourthChartRestriction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FourthChartEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BoundedMonomialSums
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem letterMove_apply_eq_secondExtension (Ph : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hPh : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : chartSubring X.C₁) :
    X.mΘ true s (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ =
      X.T₂ true (evalPoint (restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph) fun i => restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph X.ν₂ * s i) b :=
  RingHom.congr_fun ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (firstChart_ring_le_productChartRing X) (secondChart_ring_le_productChartRing X) Ph hPh).1 true s hs) b

theorem oneParamLetterMap_apply_eq_oneParamLetterExtension (Ph : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hPh : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph) (l : Fin nA) (c : Ω)
    (hc : ‖c‖₊ ≤ X.ρA) (b : chartSubring X.C₁) :
    X.mA l c (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ =
      X.TA l (evalPoint (restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph) fun _ => restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph X.νA * c) b :=
  RingHom.congr_fun ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (firstChart_ring_le_productChartRing X) (secondChart_ring_le_productChartRing X) Ph hPh).2 l c hc) b

theorem comp_inclusion_apply_eq_restrictToChartRing_lift (Ph : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (b : chartSubring X.C₁) :
    (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ = restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) Ph (liftChartOneToTwo b) :=
  rfl

theorem norm_param_eq_one_of_isGaussTuple (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) (i : Fin N) : ‖a i‖ = 1 :=
  norm_eq_one_of_isGaussTuple hGa i

theorem mem_adjoinParams_of_mem_secondChart (Z : LaterGaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun _ hf => mem_adjoinParams_of_mem_base Z (mem_field_of_mem_ring X.C₂ hf)
theorem mem_adjoinParams_of_mem_firstChart (Z : LaterGaussExtension Y) : ∀ f ∈ X.C₁.R, f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun _ hf => mem_adjoinParams_of_mem_base Z (mem_field_of_mem_ring X.C₁ hf)

theorem isCentredPoint_of_norm_sub_lt_one {C : ValuationChart (normValuation Ω) K} (ha1 : ∀ i, ‖a i‖ = 1) (P : productChartRing C a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hP : ∀ f, ‖P f - f‖ < 1)
    (hx : ∀ i (f : productChartRing C a), (f : Ω) = C.x i → ‖P f‖ = ‖C.x i‖) : IsCentredPoint (productChartRing C a) C.x P := by
  refine ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebra_sup_adjoin ha1 (norm_le_one_of_mem_valuationChart_ring C) f.2) (hP f), fun h => norm_lt_one_of_norm_sub_lt_one h (hP f)⟩, hx⟩

theorem productChartRing_val_comp_inclusion (X : ChartTower p K a FF ℓA) :
    (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) = (productChartRing X.C₁ a).val :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem liesOver_theta_identityPoint (Z : LaterGaussExtension Y) (hB : IsLargeExtension k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) :
    LiesOver Z (productChartRing Z.R₁ a).val (theta Z true (baseParam Y) (identityPoint Z)) := by
  have ha1 := norm_param_eq_one_of_isGaussTuple Z hGa
  have hpt : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val := isCentredPoint_of_norm_sub_lt_one ha1 _ (fun f => by simp) (fun i f hf => by
    rw [Subalgebra.coe_val, hf])
  have hL1 : (productChartRing X.C₁ a).val ∈ X.Lev 1 := by
    have := X.lev_top (productChartRing_firstChart_le_secondChart X) _ hpt
    rw [productChartRing_val_comp_inclusion] at this
    exact X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ this))))
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => hf⟩
  · obtain ⟨b, hb⟩ := exists_chartSubring_coe_eq hf
    have e0 : f₀ = ⟨((b : K) : Ω), firstChart_ring_le_productChartRing X (coe_chartSubring_mem_ring b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
    show X.mΘ true (baseParam Y) (productChartRing X.C₁ a).val f₀ = (f₁ : Ω)
    rw [e0, ← productChartRing_val_comp_inclusion X, letterMove_apply_eq_secondExtension _ hpt (baseParam Y) nnnorm_baseParam_le_radius b]
    have e1 : restrictToChartRing X.C₂ (secondChart_ring_le_productChartRing X) (productChartRing X.C₂ a).val = restrictPoint K.val (chartSubring X.C₂) := RingHom.ext fun _ => rfl
    rw [e1]
    refine (secondExtension_evalPoint_baseParam_eq_embedding (Y := Y) hB b).trans ?_
    rw [hf₁, Z.Qb_Q (inclusion le_sup_left (b : K)) f (by rw [← hb]; simp)]
  · show X.mΘ true (baseParam Y) (productChartRing X.C₁ a).val f₀ = (f₁ : Ω)
    rw [((X.map_apply_eq_of_eq_param _ hL1 i f₀ h₀).1 true (baseParam Y) nnnorm_baseParam_le_radius), Subalgebra.coe_val, h₀, h₁]

theorem exists_chartPoint_extending_localHenselization (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R) (πS : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS) :
    ∃ P : ChartPoint Z, (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allVars Z i → P.2 i = πS z := by
  classical
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization hf
  have h1S : X.C₁.R ≤ S := fun f hf => hRS (hC₂ (firstChart_ring_subset_secondChart_ring X hf))
  let φ : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := πS.comp (Subalgebra.inclusion h1S)
  have hφ : ∀ f : X.C₁.R, ‖φ f - f‖ < 1 := fun f => by
    have := hπ.1 (Subalgebra.inclusion h1S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨P1, hP, -⟩ := exists_extension_of_isGaussTuple (mem_adjoinParams_of_mem_firstChart Z) (norm_le_one_of_mem_valuationChart_ring X.C₁) hGa φ hφ
  refine ⟨(P1, fun i => if h : allVars Z i ∈ S then πS ⟨_, h⟩ else allVars Z i), fun f z hfz => ?_,
    fun i f hf => extension_apply_eq_of_eq_param φ P1 hP f i hf, fun i z hz => ?_⟩
  · exact extension_apply_eq_of_isAlgebraic (mem_adjoinParams_of_mem_firstChart Z) hGa φ hφ P1 hP S h1S πS (fun _ => rfl) f z
      (isAlgebraic_of_mem_localHenselization (fun _ hf => mem_field_of_mem_ring R₀ hf) (by rw [← hS]; exact z.2)) hfz
  · have h : allVars Z i ∈ S := by rw [← hz]; exact z.2
    show (if h : allVars Z i ∈ S then πS ⟨_, h⟩ else allVars Z i) = πS z
    rw [dif_pos h]
    exact congrArg πS (Subtype.ext hz.symm)

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
