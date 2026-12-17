import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EquivarianceOfGenericity
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IsometricConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.StabilityHypotheses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.ToricRefinementStable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ChartDescent
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability hiding StabilityHypotheses
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding EquivarianceProperty GenericAtIdentity equivarianceProperty_of_genericAtIdentity isRestrictionOfPoint_of_mem_domain_identityPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem isRestrictionOfPoint_of_mem_domain_identityPoint (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (R : BallDynamics.ChartPoint Z) (hR : R ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)) : PointsUnderAutomorphisms.IsRestrictionOfPoint X R.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, hBI, -, -, hMo, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  obtain ⟨π₀, hπ₀, h1, h2, -⟩ := (hBI S₀ hS₀ R).mp hR
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let P : X.C₂.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := π₀.comp (Subalgebra.inclusion hC2S)
  have hPapp : ∀ (f : X.C₂.R) (z : S₀), (z : Ω) = f → P f = π₀ z := fun f z hz => by
    rw [AlgHom.comp_apply]; congr 1; exact Subtype.ext ((Subalgebra.coe_inclusion _ _).trans hz.symm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    rw [hPapp f ⟨f, hC2S f.2⟩ rfl]; exact norm_lt_one_of_normValuation_lt_one (hπ₀.1 ⟨f, hC2S f.2⟩)
  have hRa1 : ∀ i, a i ∈ productChartRing X.C₁ a := fun i => MonomialElements.le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ X.C₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a))
      (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => R.1 ⟨a i, hRa1 i⟩
  have hv : ∀ i, ‖v i - a i‖ < 1 := fun i => h2 i ⟨a i, hRa1 i⟩ rfl
  obtain ⟨π₂, hπC, hπa, hπn⟩ := ProductChartExtension.exists_productChartRing_hom_extend_near X.C₂ hGK P hP v hv
  refine ⟨PointsUnderAutomorphisms.productChartRing_firstChart_le_secondChart X, π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπn f).le (ProductChartExtension.norm_le_one_of_mem_productChartRing X.C₂ hGK f f.2))
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπn f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have ef : f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨X.C₂.x i, hx⟩ :=
      Subtype.ext (hf.trans
        (Subalgebra.coe_inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) (⟨X.C₂.x i, hx⟩ : X.C₂.R)).symm)
    rw [ef, hπC, hPapp _ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ rfl]
    exact norm_eq_of_normValuation_eq (normValuation_map_of_isMonomial R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ (hMo i))
  · refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · rw [AlgHom.comp_apply]
      have ef : Subalgebra.inclusion (PointsUnderAutomorphisms.productChartRing_firstChart_le_secondChart X) f =
          Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, PointsUnderAutomorphisms.firstChart_ring_le_secondChart_ring X hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [ef, hπC, hPapp _ ⟨f, hRS₀ (hC2 (PointsUnderAutomorphisms.firstChart_ring_le_secondChart_ring X hf))⟩ rfl]
      exact h1 f ⟨f, hRS₀ (hC2 (PointsUnderAutomorphisms.firstChart_ring_le_secondChart_ring X hf))⟩ rfl
    · rw [AlgHom.comp_apply, hπa i _ ((Subalgebra.coe_inclusion _ _).trans hf)]
      show R.1 f = R.1 ⟨a i, hRa1 i⟩
      congr 1; exact Subtype.ext hf

theorem identityDiskEquivariant_of_genericAtIdentityPoint (_hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hGI : GenericAtIdentityPoint (X := X) (Y := Y)) :
    IdentityDiskEquivariant (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH h hi ha s hs P' hP'
  obtain ⟨hLev, hTh, -, -, hE0, -, hGen, hB1, hSm, -, -, hCS, hAC, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have : IsAlgClosed Ω := hAC
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hi' : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by
    have := hi (h.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hE : D.E0 (BallDynamics.identityPoint Z) := by
    rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hg : D.Gen (BallDynamics.identityPoint Z) s := by rw [hGen]; exact hs
  have hsD : s ∈ D.small := D.gen_small _ _ hg
  have hsm : ∀ i, ‖s i‖₊ ≤ X.ρ := (hSm s).1 hsD
  have hsm' : ∀ i, ‖h (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖h (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hi _)
    rw [this]; exact hsm i
  have hsD' : (fun i => h (s i)) ∈ D.small := (hSm _).2 hsm'
  have eqTh : ∀ Q : BallDynamics.ChartPoint Z, PointsUnderAutomorphisms.IsRestrictionOfPoint X Q.1 →
      D.Θ (fun i => h (s i)) (mapPointByAut Z h Q) = mapPointByAut Z h (D.Θ s Q) := by
    intro Q hQ
    rw [hTh]
    exact Prod.ext (PointsUnderAutomorphisms.aut_comp_letterMove h hi Q.1 hQ true s hsm).symm rfl
  obtain ⟨Q'', hQ''b, rfl⟩ := hP'
  have hb : D.b1 (D.Θ (fun i => h (s i)) (mapPointByAut Z h (BallDynamics.identityPoint Z))) Q'' := hQ''b
  rw [eqTh _ (isRestrictionOfPoint_identityPoint Z hGK), hB1] at hb
  have hb1 : BallDynamics.SameUnitBall Z (D.Θ s (BallDynamics.identityPoint Z)) (mapPointByAut Z h.symm Q'') := by
    have := PointsUnderAutomorphisms.sameUnitBall_mapPointByAut Z h.symm hi' _ _ hb
    rw [show PointsUnderAutomorphisms.mapPointByAut Z h.symm (mapPointByAut Z h (D.Θ s (BallDynamics.identityPoint Z))) = D.Θ s (BallDynamics.identityPoint Z) from
      PointsUnderAutomorphisms.mapPointByAut_symm_mapPointByAut Z h _] at this
    exact this
  have hb1D : D.b1 (D.Θ s (BallDynamics.identityPoint Z)) (mapPointByAut Z h.symm Q'') := by rw [hB1]; exact hb1
  have hE1 : D.E1 (D.Θ s (BallDynamics.identityPoint Z)) := D.gen_E1 _ _ hE hg
  have hQ'6 : mapPointByAut Z h.symm Q'' ∈ D.Lev 6 := D.b1_lev _ _ hE1 hb1D
  have hQ'2 : mapPointByAut Z h.symm Q'' ∈ D.Lev 2 :=
    D.lev_anti _ (D.lev_anti _ (D.lev_anti _ (D.lev_anti _ hQ'6)))
  have hP''D : D.Θi s (mapPointByAut Z h.symm Q'') ∈ D.domain (BallDynamics.identityPoint Z) s := ⟨_, hb1D, rfl⟩
  obtain ⟨hDeq, -, -, hD5⟩ := domainIndependence _ _ D
  have hgen' : D.Gen (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [hGen]; exact hGI Z D J R₀ A₀ hH
  have hP''D' : D.Θi s (mapPointByAut Z h.symm Q'') ∈ D.domain (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [← hDeq _ _ _ hE hg hgen']; exact hP''D
  have hP''5 := hD5 _ _ _ hE hg hP''D
  have hFC := isRestrictionOfPoint_of_mem_domain_identityPoint hLF Z D J R₀ A₀ hH _ hP''D'
  have hΘP'' : D.Θ s (D.Θi s (mapPointByAut Z h.symm Q'')) = mapPointByAut Z h.symm Q'' := D.Θ_Θi s hsD _ hQ'2
  have hhP2 : mapPointByAut Z h (D.Θi s (mapPointByAut Z h.symm Q'')) ∈ D.Lev 2 := by
    rw [hLev] at hP''5 ⊢
    refine ⟨?_, fun i => ?_⟩
    · exact PointsUnderAutomorphisms.level_subset_of_le X (by norm_num) (PointsUnderAutomorphisms.mem_level_six_of_isRestrictionOfPoint X _ (PointsUnderAutomorphisms.isRestrictionOfPoint_aut_comp X h hi _ hFC))
    · show ‖h ((D.Θi s (mapPointByAut Z h.symm Q'')).2 i)‖ = _
      rw [hi]; exact hP''5.2 i
  refine ⟨_, hP''D, ?_⟩
  have e1 : D.Θ (fun i => h (s i)) (mapPointByAut Z h (D.Θi s (mapPointByAut Z h.symm Q''))) = Q'' := by
    rw [eqTh _ hFC, hΘP'']; exact PointsUnderAutomorphisms.mapPointByAut_mapPointByAut_symm Z h Q''
  have := D.Θi_Θ _ hsD' _ hhP2
  rw [e1] at this
  exact this

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
