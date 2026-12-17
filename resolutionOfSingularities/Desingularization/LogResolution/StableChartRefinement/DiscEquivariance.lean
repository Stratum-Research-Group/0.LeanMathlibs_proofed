import Desingularization.LogResolution.StableChartRefinement.GaussTupleExtensionBounds
import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamics
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem extendsToLargerChartRing_of_mem_disc (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (R : ChartDynamics.Point Z) (hR : R ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)) : AutomorphismAction.ExtendsToLargerChartRing X R.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, ⟨hG₀, hBI⟩, -, -, hMo, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ _ R₀ hG₀
  obtain ⟨π₀, hπ₀, h1, h2, -⟩ := (hBI S₀ hS₀ R).mp hR
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let P : X.C₂.R →ₐ[k] Ω := π₀.comp (Subalgebra.inclusion hC2S)
  have hPapp : ∀ (f : X.C₂.R) (z : S₀), (z : Ω) = f → P f = π₀ z := fun f z hz => by
    rw [AlgHom.comp_apply]; congr 1; exact Subtype.ext ((Subalgebra.coe_inclusion _ _).trans hz.symm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    rw [hPapp f ⟨f, hC2S f.2⟩ rfl]; exact norm_lt_one_of_normValuation_lt_one (hπ₀.normValuation_sub_lt_one ⟨f, hC2S f.2⟩)
  have hRa1 : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i => MonomialElements.le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range a))
      (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => R.1 ⟨a i, hRa1 i⟩
  have hv : ∀ i, ‖v i - a i‖ < 1 := fun i => h2 i ⟨a i, hRa1 i⟩ rfl
  obtain ⟨π₂, hπC, hπa, hπn⟩ := CenterNormBounds.exists_extension_to_centerSubalgebraAdjoin X.C₂ hGK P hP v hv
  refine ⟨AutomorphismAction.centerSubalgebraAdjoin_first_le_second X, π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπn f).le (CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f f.2))
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπn f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have ef : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, hx⟩ :=
      Subtype.ext (hf.trans
        (Subalgebra.coe_inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) (⟨X.C₂.x i, hx⟩ : X.C₂.R)).symm)
    rw [ef, hπC, hPapp _ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ rfl]
    exact norm_eq_of_normValuation_eq (normValuation_map_monomial_of_isInUnitBall R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ (hMo i))
  · refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · rw [AlgHom.comp_apply]
      have ef : Subalgebra.inclusion (AutomorphismAction.centerSubalgebraAdjoin_first_le_second X) f =
          Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, AutomorphismAction.firstChart_centerRing_le_secondChart X hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [ef, hπC, hPapp _ ⟨f, hRS₀ (hC2 (AutomorphismAction.firstChart_centerRing_le_secondChart X hf))⟩ rfl]
      exact h1 f ⟨f, hRS₀ (hC2 (AutomorphismAction.firstChart_centerRing_le_secondChart X hf))⟩ rfl
    · rw [AlgHom.comp_apply, hπa i _ ((Subalgebra.coe_inclusion _ _).trans hf)]
      show R.1 f = R.1 ⟨a i, hRa1 i⟩
      congr 1; exact Subtype.ext hf

theorem extendsToLargerChartRing_identityPoint (Z : GaussExtension Y) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : AutomorphismAction.ExtendsToLargerChartRing X (ChartDynamics.identityPoint Z).1 := by
  refine ⟨AutomorphismAction.centerSubalgebraAdjoin_first_le_second X, (centerSubalgebraSupAdjoin X.C₂ a).val, ⟨fun f => ⟨CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f f.2, id⟩,
    fun i f hf => by rw [Subalgebra.coe_val, hf]⟩, ?_⟩
  exact AlgHom.ext fun x => by
    show (centerSubalgebraSupAdjoin X.C₁ a).val x = _
    rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]

theorem disc_equivariant (_hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGI : IsGenericAtIdentity (X := X) (Y := Y)) :
    DomainEquivariant (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH h hi ha s hs P' hP'
  obtain ⟨hLev, hTh, -, -, hE0, -, hGen, hB1, hSm, -, -, hCS, hAC, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have : IsAlgClosed Ω := hAC
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hi' : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by
    have := hi (h.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hE : D.E0 (ChartDynamics.identityPoint Z) := by
    rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hg : D.Gen (ChartDynamics.identityPoint Z) s := by rw [hGen]; exact hs
  have hsD : s ∈ D.small := D.gen_small _ _ hg
  have hsm : ∀ i, ‖s i‖₊ ≤ X.ρ := (hSm s).1 hsD
  have hsm' : ∀ i, ‖h (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖h (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hi _)
    rw [this]; exact hsm i
  have hsD' : (fun i => h (s i)) ∈ D.small := (hSm _).2 hsm'
  have eqTh : ∀ Q : ChartDynamics.Point Z, AutomorphismAction.ExtendsToLargerChartRing X Q.1 →
      D.Θ (fun i => h (s i)) (mapByAut Z h Q) = mapByAut Z h (D.Θ s Q) := by
    intro Q hQ
    rw [hTh]
    exact Prod.ext (AutomorphismAction.comp_letterMove h hi Q.1 hQ true s hsm).symm rfl
  obtain ⟨Q'', hQ''b, rfl⟩ := hP'
  have hb : D.b1 (D.Θ (fun i => h (s i)) (mapByAut Z h (ChartDynamics.identityPoint Z))) Q'' := hQ''b
  rw [eqTh _ (extendsToLargerChartRing_identityPoint Z hGK), hB1] at hb
  have hb1 : ChartDynamics.SameChartBall Z (D.Θ s (ChartDynamics.identityPoint Z)) (mapByAut Z h.symm Q'') := by
    have := AutomorphismAction.sameChartBall_mapPointByAut Z h.symm hi' _ _ hb
    rw [show AutomorphismAction.mapPointByAut Z h.symm (mapByAut Z h (D.Θ s (ChartDynamics.identityPoint Z))) = D.Θ s (ChartDynamics.identityPoint Z) from
      AutomorphismAction.mapPointByAut_symm_mapPointByAut Z h _] at this
    exact this
  have hb1D : D.b1 (D.Θ s (ChartDynamics.identityPoint Z)) (mapByAut Z h.symm Q'') := by rw [hB1]; exact hb1
  have hE1 : D.E1 (D.Θ s (ChartDynamics.identityPoint Z)) := D.gen_E1 _ _ hE hg
  have hQ'6 : mapByAut Z h.symm Q'' ∈ D.Lev 6 := D.b1_lev _ _ hE1 hb1D
  have hQ'2 : mapByAut Z h.symm Q'' ∈ D.Lev 2 :=
    D.lev_anti _ (D.lev_anti _ (D.lev_anti _ (D.lev_anti _ hQ'6)))
  have hP''D : D.Θi s (mapByAut Z h.symm Q'') ∈ D.disc (ChartDynamics.identityPoint Z) s := ⟨_, hb1D, rfl⟩
  obtain ⟨hDeq, -, -, hD5⟩ := Desingularization.HenselianFunctions.disc_independent_of_param _ _ D
  have hgen' : D.Gen (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [hGen]; exact hGI Z D J R₀ A₀ hH
  have hP''D' : D.Θi s (mapByAut Z h.symm Q'') ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [← hDeq _ _ _ hE hg hgen']; exact hP''D
  have hP''5 := hD5 _ _ _ hE hg hP''D
  have hFC := extendsToLargerChartRing_of_mem_disc hLF Z D J R₀ A₀ hH _ hP''D'
  have hΘP'' : D.Θ s (D.Θi s (mapByAut Z h.symm Q'')) = mapByAut Z h.symm Q'' := D.Θ_Θi s hsD _ hQ'2
  have hhP2 : mapByAut Z h (D.Θi s (mapByAut Z h.symm Q'')) ∈ D.Lev 2 := by
    rw [hLev] at hP''5 ⊢
    refine ⟨?_, fun i => ?_⟩
    · exact AutomorphismAction.pointLevel_subset_pointLevel_of_le X (by norm_num) (AutomorphismAction.mem_pointLevel_six_of_extendsToLargerChartRing X _ (AutomorphismAction.extendsToLargerChartRing_comp X h hi _ hFC))
    · show ‖h ((D.Θi s (mapByAut Z h.symm Q'')).2 i)‖ = _
      rw [hi]; exact hP''5.2 i
  refine ⟨_, hP''D, ?_⟩
  have e1 : D.Θ (fun i => h (s i)) (mapByAut Z h (D.Θi s (mapByAut Z h.symm Q''))) = Q'' := by
    rw [eqTh _ hFC, hΘP'']; exact AutomorphismAction.mapPointByAut_mapPointByAut_symm Z h Q''
  have := D.Θi_Θ _ hsD' _ hhP2
  rw [e1] at this
  exact this

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
