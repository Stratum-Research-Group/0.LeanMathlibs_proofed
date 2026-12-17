import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.NormOnCenterRing
import Desingularization.LogResolution.StableChartRefinement.FourthChartAdmissibility
import Desingularization.LogResolution.StableChartRefinement.FourthChartPoint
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

theorem letterMove_apply_eq_secondPointMap (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ true s (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) fun i => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph X.ν₂ * s i) b :=
  RingHom.congr_fun ((X.mΘ_eq (centerSubalgebraAdjoin_firstChart_le_secondChart X) (firstChart_le_centerSubalgebraAdjoin X) (secondChart_le_centerSubalgebraAdjoin X) Ph hPh).1 true s hs) b

theorem axisMove_apply_eq_axisPointMap (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph) (l : Fin nA) (c : Ω)
    (hc : ‖c‖₊ ≤ X.ρA) (b : centerSubring X.C₁) :
    X.mA l c (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
      X.TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) fun _ => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph X.νA * c) b :=
  RingHom.congr_fun ((X.mΘ_eq (centerSubalgebraAdjoin_firstChart_le_secondChart X) (firstChart_le_centerSubalgebraAdjoin X) (secondChart_le_centerSubalgebraAdjoin X) Ph hPh).2 l c hc) b

theorem comp_inclusion_apply_eq_restrictToCenterSubring (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (b : centerSubring X.C₁) :
    (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph (inclusionFirstToSecond b) :=
  rfl

theorem norm_eq_one_of_isGaussTuple_adjoinTuple (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (i : Fin N) : ‖a i‖ = 1 :=
  norm_eq_one_of_isGaussTuple hGa i

theorem mem_adjoinTuple_of_mem_secondChart (Z : GaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_of_mem Z (mem_of_mem_centerRing X.C₂ hf)

theorem mem_adjoinTuple_of_mem_firstChart (Z : GaussExtension Y) : ∀ f ∈ X.C₁.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_of_mem Z (mem_of_mem_centerRing X.C₁ hf)

theorem isCenteredPoint_of_norm_sub_lt_one {C : ValuationChart (normValuation Ω) K} (ha1 : ∀ i, ‖a i‖ = 1) (P : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hP : ∀ f, ‖P f - f‖ < 1)
    (hx : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = C.x i → ‖P f‖ = ‖C.x i‖) : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x P :=
  ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebra_sup_adjoin ha1 (norm_le_one_of_mem_centerRing C) f.2) (hP f), fun h => norm_lt_one_of_norm_sub_lt_one h (hP f)⟩, hx⟩

theorem val_comp_inclusion_firstChart_secondChart (X : ChartTower p K a FF ℓA) :
    (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) = (centerSubalgebraSupAdjoin X.C₁ a).val :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem liesOver_val_thetaMap_identityPoint (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) :
    LiesOver Z (centerSubalgebraSupAdjoin Z.R₁ a).val (thetaMap Z true (scaledParameters Y) (identityPoint Z)) := by
  have ha1 := norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa
  have hpt : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := isCenteredPoint_of_norm_sub_lt_one ha1 _ (fun f => by simp) (fun i f hf => by
    rw [Subalgebra.coe_val, hf])
  have hL1 : (centerSubalgebraSupAdjoin X.C₁ a).val ∈ X.Lev 1 := by
    have := X.lev_top (centerSubalgebraAdjoin_firstChart_le_secondChart X) _ hpt
    rw [val_comp_inclusion_firstChart_secondChart] at this
    exact X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ this))))
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => hf⟩
  · obtain ⟨b, hb⟩ := exists_centerSubring_coe_eq hf
    have e0 : f₀ = ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
    show X.mΘ true (scaledParameters Y) (centerSubalgebraSupAdjoin X.C₁ a).val f₀ = (f₁ : Ω)
    rw [e0, ← val_comp_inclusion_firstChart_secondChart X, letterMove_apply_eq_secondPointMap _ hpt (scaledParameters Y) nnnorm_scaledParameters_le_radius b]
    have e1 : restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) (centerSubalgebraSupAdjoin X.C₂ a).val = restrictPoint K.val (centerSubring X.C₂) := RingHom.ext fun _ => rfl
    rw [e1]
    refine (secondPointMap_evalPoint_eq_embedding (Y := Y) hB b).trans ?_
    rw [hf₁, Z.Qb_Q (inclusion le_sup_left (b : K)) f (by rw [← hb]; simp)]
  · show X.mΘ true (scaledParameters Y) (centerSubalgebraSupAdjoin X.C₁ a).val f₀ = (f₁ : Ω)
    rw [((X.moves_apply_eq_of_mem_pointLevel_one _ hL1 i f₀ h₀).1 true (scaledParameters Y) nnnorm_scaledParameters_le_radius), Subalgebra.coe_val, h₀, h₁]

theorem exists_point_of_isInUnitBall_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS) :
    ∃ P : Point Z, (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = πS z := by
  classical
  have hRS : R₀.R ≤ S := fun f hf => by
    show f ∈ (S : Set Ω)
    rw [hS]
    exact mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf
  have h1S : X.C₁.R ≤ S := fun f hf => hRS (hC₂ (firstChart_subset_secondChart X hf))
  let φ : X.C₁.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h1S)
  have hφ : ∀ f : X.C₁.R, ‖φ f - f‖ < 1 := fun f => by
    have := IsInUnitBall.normValuation_sub_lt_one hπ (Subalgebra.inclusion h1S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨P1, hP, -⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_firstChart Z) (norm_le_one_of_mem_centerRing X.C₁) hGa φ hφ
  refine ⟨(P1, fun i => if h : allGaussVars Z i ∈ S then πS ⟨_, h⟩ else allGaussVars Z i), fun f z hfz => ?_,
    fun i f hf => extension_apply_eq_tuple_of_coe_eq φ P1 hP f i hf, fun i z hz => ?_⟩
  · exact extension_apply_eq_of_mem_closure (mem_adjoinTuple_of_mem_firstChart Z) hGa φ hφ P1 hP S h1S πS (fun _ => rfl) f z
      (mem_closure_of_mem_localHenselization R₀ (by rw [← hS]; exact z.2)) hfz
  · have h : allGaussVars Z i ∈ S := by rw [← hz]; exact z.2
    show (if h : allGaussVars Z i ∈ S then πS ⟨_, h⟩ else allGaussVars Z i) = πS z
    rw [dif_pos h]
    exact congrArg πS (Subtype.ext hz.symm)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
