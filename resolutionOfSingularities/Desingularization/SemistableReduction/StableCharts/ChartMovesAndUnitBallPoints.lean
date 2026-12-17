import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.NormBoundsOnLocalRing
import Desingularization.SemistableReduction.StableCharts.SecondExtensionMap
import Desingularization.SemistableReduction.StableCharts.FourthChartEvaluationPoint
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

theorem letterMove_apply_eq_secondExtensionMap (Ph : productChartRing X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : chartSubring X.C₁) :
    X.mΘ true s (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph) fun i => restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph X.ν₂ * s i) b :=
  RingHom.congr_fun ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (firstChart_le_productChartRing X) (secondChart_le_productChartRing X) Ph hPh).1 true s hs) b

theorem axisMove_apply_eq_axisExtensionMap (Ph : productChartRing X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x Ph) (l : Fin nA) (c : Ω)
    (hc : ‖c‖₊ ≤ X.ρA) (b : chartSubring X.C₁) :
    X.mA l c (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ =
      X.TA l (Desingularization.HenselianFunctions.evalPoint (restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph) fun _ => restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph X.νA * c) b :=
  RingHom.congr_fun ((X.mΘ_eq (productChartRing_firstChart_le_secondChart X) (firstChart_le_productChartRing X) (secondChart_le_productChartRing X) Ph hPh).2 l c hc) b

theorem comp_inclusion_apply_eq_restrictToChartRing (Ph : productChartRing X.C₂ a →ₐ[k] Ω) (b : chartSubring X.C₁) :
    (Ph.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ = restrictToChartRing X.C₂ (secondChart_le_productChartRing X) Ph (liftToSecond b) :=
  rfl

theorem norm_eq_one_of_isGaussTuple_adjoinTuple (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (i : Fin N) : ‖a i‖ = 1 :=
  norm_eq_one_of_isGaussTuple hGa i

theorem mem_adjoinTuple_of_mem_secondChart (Z : LaterGaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_adjoinTuple_of_mem Z (mem_of_mem_localRing X.C₂ hf)

theorem mem_adjoinTuple_of_mem_firstChart (Z : LaterGaussExtension Y) : ∀ f ∈ X.C₁.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_adjoinTuple_of_mem Z (mem_of_mem_localRing X.C₁ hf)

theorem isCentredPoint_of_norm_sub_lt_one {C : MonomialChart (normValuation Ω) K} (ha1 : ∀ i, ‖a i‖ = 1) (P : productChartRing C a →ₐ[k] Ω) (hP : ∀ f, ‖P f - f‖ < 1)
    (hx : ∀ i (f : productChartRing C a), (f : Ω) = C.x i → ‖P f‖ = ‖C.x i‖) : IsCentredPoint (productChartRing C a) C.x P :=
  ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_sup_adjoin ha1 (norm_le_one_of_mem_localRing C) f.2) (hP f), fun h => norm_lt_one_of_norm_sub_lt_one h (hP f)⟩, hx⟩

theorem val_comp_inclusion_productChartRing (X : ChartTowerData p K a FF ℓA) :
    (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (productChartRing_firstChart_le_secondChart X)) = (productChartRing X.C₁ a).val :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem liesOver_actParameter_identityPoint (Z : LaterGaussExtension Y) (hB : LargeField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) :
    LiesOver Z (productChartRing Z.R₁ a).val (actParameter Z true (baseParam Y) (identityPoint Z)) := by
  have ha1 := norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa
  have hpt : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val := isCentredPoint_of_norm_sub_lt_one ha1 _ (fun f => by simp) (fun i f hf => by
    rw [Subalgebra.coe_val, hf])
  have hL1 : (productChartRing X.C₁ a).val ∈ X.Lev 1 := by
    have := X.lev_top (productChartRing_firstChart_le_secondChart X) _ hpt
    rw [val_comp_inclusion_productChartRing] at this
    exact X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ this))))
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => hf⟩
  · obtain ⟨b, hb⟩ := exists_chartSubring_coe_eq hf
    have e0 : f₀ = ⟨((b : K) : Ω), firstChart_le_productChartRing X (coe_chartSubring_mem_localRing b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
    show X.mΘ true (baseParam Y) (productChartRing X.C₁ a).val f₀ = (f₁ : Ω)
    rw [e0, ← val_comp_inclusion_productChartRing X, letterMove_apply_eq_secondExtensionMap _ hpt (baseParam Y) nnnorm_baseParam_le_radius b]
    have e1 : restrictToChartRing X.C₂ (secondChart_le_productChartRing X) (productChartRing X.C₂ a).val = restrictPoint K.val (chartSubring X.C₂) := RingHom.ext fun _ => rfl
    rw [e1]
    refine (secondExtensionMap_baseParam_eq_embedding (Y := Y) hB b).trans ?_
    rw [hf₁, Z.Qb_Q (inclusion le_sup_left (b : K)) f (by rw [← hb]; simp)]
  · show X.mΘ true (baseParam Y) (productChartRing X.C₁ a).val f₀ = (f₁ : Ω)
    rw [((X.moves_apply_coordinate_eq _ hL1 i f₀ h₀).1 true (baseParam Y) nnnorm_baseParam_le_radius), Subalgebra.coe_val, h₀, h₁]

theorem exists_point_extending_of_inUnitBall_localHenselization (Z : LaterGaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : InUnitBall (normValuation Ω) S R₀.x πS) :
    ∃ P : Point Z, (∀ (f : productChartRing X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : productChartRing X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = parameterAndGaussVariables Z i → P.2 i = πS z := by
  classical
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization_of_mem hf
  have h1S : X.C₁.R ≤ S := fun f hf => hRS (hC₂ (firstChart_subset_secondChart X hf))
  let φ : X.C₁.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h1S)
  have hφ : ∀ f : X.C₁.R, ‖φ f - f‖ < 1 := fun f => by
    have := hπ.1 (Subalgebra.inclusion h1S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨P1, hP, -⟩ := exists_algHom_extend_evalMapped (mem_adjoinTuple_of_mem_firstChart Z) (norm_le_one_of_mem_localRing X.C₁) hGa φ hφ
  refine ⟨(P1, fun i => if h : parameterAndGaussVariables Z i ∈ S then πS ⟨_, h⟩ else parameterAndGaussVariables Z i), fun f z hfz => ?_,
    fun i f hf => apply_eq_tuple_of_coe_eq φ P1 hP f i hf, fun i z hz => ?_⟩
  · exact apply_eq_of_isAlgebraic (mem_adjoinTuple_of_mem_firstChart Z) hGa φ hφ P1 hP S h1S πS (fun _ => rfl) f z
      (isAlgebraic_of_mem_localHenselization (fun _ hf => mem_of_mem_localRing R₀ hf) (by rw [← hS]; exact z.2)) hfz
  · have h : parameterAndGaussVariables Z i ∈ S := by rw [← hz]; exact z.2
    show (if h : parameterAndGaussVariables Z i ∈ S then πS ⟨_, h⟩ else parameterAndGaussVariables Z i) = πS z
    rw [dif_pos h]
    exact congrArg πS (Subtype.ext hz.symm)

end
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
