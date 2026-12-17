import Desingularization.SemistableReduction.StableCharts.AlgHomNearIdentity
import Desingularization.SemistableReduction.StableCharts.AutomorphismPoints
import Desingularization.SemistableReduction.StableCharts.FamilyExistenceConditions
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace ConjugationFamilies
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem isRestrictionOfSecondChartPoint_of_mem_disc (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (R : TowerExtensions.Point Z) (hR : R ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u)) : AutomorphismPoints.IsRestrictionOfSecondChartPoint X R.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, hBI, -, -, hMo, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ R₀
  obtain ⟨π₀, hπ₀, h1, h2, -⟩ := (hBI S₀ hS₀ R).mp hR
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let P : X.C₂.R →ₐ[k] Ω := π₀.comp (Subalgebra.inclusion hC2S)
  have hPapp : ∀ (f : X.C₂.R) (z : S₀), (z : Ω) = f → P f = π₀ z := fun f z hz => by
    rw [AlgHom.comp_apply]; congr 1; exact Subtype.ext ((Subalgebra.coe_inclusion _ _).trans hz.symm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    rw [hPapp f ⟨f, hC2S f.2⟩ rfl]; exact norm_lt_one_of_normValuation_lt_one (hπ₀.1 ⟨f, hC2S f.2⟩)
  have hRa1 : ∀ i, a i ∈ productChartRing X.C₁ a := fun i => MonomialElements.le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range a))
      (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => R.1 ⟨a i, hRa1 i⟩
  have hv : ∀ i, ‖v i - a i‖ < 1 := fun i => h2 i ⟨a i, hRa1 i⟩ rfl
  obtain ⟨π₂, hπC, hπa, hπn⟩ := NearIdentityPoints.exists_productChartRing_algHom_near_identity X.C₂ hGK P hP v hv
  refine ⟨AutomorphismPoints.productChartRing_first_le_second X, π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπn f).le (NearIdentityPoints.norm_le_one_of_mem_productChartRing X.C₂ hGK f f.2))
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπn f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have ef : f = Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) ⟨X.C₂.x i, hx⟩ :=
      Subtype.ext (hf.trans
        (Subalgebra.coe_inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) (⟨X.C₂.x i, hx⟩ : X.C₂.R)).symm)
    rw [ef, hπC, hPapp _ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ rfl]
    exact norm_eq_of_normValuation_eq (normValuation_map_of_isMonomial R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ (hMo i))
  · refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · rw [AlgHom.comp_apply]
      have ef : Subalgebra.inclusion (AutomorphismPoints.productChartRing_first_le_second X) f =
          Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing X.C₂ a) ⟨f, AutomorphismPoints.firstChart_localRing_le_secondChart X hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [ef, hπC, hPapp _ ⟨f, hRS₀ (hC2 (AutomorphismPoints.firstChart_localRing_le_secondChart X hf))⟩ rfl]
      exact h1 f ⟨f, hRS₀ (hC2 (AutomorphismPoints.firstChart_localRing_le_secondChart X hf))⟩ rfl
    · rw [AlgHom.comp_apply, hπa i _ ((Subalgebra.coe_inclusion _ _).trans hf)]
      show R.1 f = R.1 ⟨a i, hRa1 i⟩
      congr 1; exact Subtype.ext hf

theorem isRestrictionOfSecondChartPoint_identityPoint (Z : LaterGaussExtension Y) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : AutomorphismPoints.IsRestrictionOfSecondChartPoint X (TowerExtensions.identityPoint Z).1 := by
  refine ⟨AutomorphismPoints.productChartRing_first_le_second X, (productChartRing X.C₂ a).val, ⟨fun f => ⟨NearIdentityPoints.norm_le_one_of_mem_productChartRing X.C₂ hGK f f.2, id⟩,
    fun i f hf => by rw [Subalgebra.coe_val, hf]⟩, ?_⟩
  exact AlgHom.ext fun x => by
    show (productChartRing X.C₁ a).val x = _
    rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]

theorem isEquivariantAtIdentity_of_isGenericAtIdentity (_hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGI : IsGenericAtIdentity (X := X) (Y := Y)) :
    IsEquivariantAtIdentity (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH h hi ha s hs P' hP'
  obtain ⟨hLev, hTh, -, -, hE0, -, hGen, hB1, hSm, -, -, hCS, hAC, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have : IsAlgClosed Ω := hAC
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hi' : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by
    have := hi (h.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hE : D.E0 (TowerExtensions.identityPoint Z) := by
    rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hg : D.Gen (TowerExtensions.identityPoint Z) s := by rw [hGen]; exact hs
  have hsD : s ∈ D.small := D.gen_small _ _ hg
  have hsm : ∀ i, ‖s i‖₊ ≤ X.ρ := (hSm s).1 hsD
  have hsm' : ∀ i, ‖h (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖h (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hi _)
    rw [this]; exact hsm i
  have hsD' : (fun i => h (s i)) ∈ D.small := (hSm _).2 hsm'
  have eqTh : ∀ Q : TowerExtensions.Point Z, AutomorphismPoints.IsRestrictionOfSecondChartPoint X Q.1 →
      D.Θ (fun i => h (s i)) (autPoint Z h Q) = autPoint Z h (D.Θ s Q) := by
    intro Q hQ
    rw [hTh]
    exact Prod.ext (AutomorphismPoints.comp_letterMove h hi Q.1 hQ true s hsm).symm rfl
  obtain ⟨Q'', hQ''b, rfl⟩ := hP'
  have hb : D.b1 (D.Θ (fun i => h (s i)) (autPoint Z h (TowerExtensions.identityPoint Z))) Q'' := hQ''b
  rw [eqTh _ (isRestrictionOfSecondChartPoint_identityPoint Z hGK), hB1] at hb
  have hb1 : TowerExtensions.SameUnitBall Z (D.Θ s (TowerExtensions.identityPoint Z)) (autPoint Z h.symm Q'') := by
    have := AutomorphismPoints.sameUnitBall_autPoint Z h.symm hi' _ _ hb
    rw [show AutomorphismPoints.autPoint Z h.symm (autPoint Z h (D.Θ s (TowerExtensions.identityPoint Z))) = D.Θ s (TowerExtensions.identityPoint Z) from
      AutomorphismPoints.autPoint_symm_autPoint Z h _] at this
    exact this
  have hb1D : D.b1 (D.Θ s (TowerExtensions.identityPoint Z)) (autPoint Z h.symm Q'') := by rw [hB1]; exact hb1
  have hE1 : D.E1 (D.Θ s (TowerExtensions.identityPoint Z)) := D.gen_E1 _ _ hE hg
  have hQ'6 : autPoint Z h.symm Q'' ∈ D.Lev 6 := D.b1_lev _ _ hE1 hb1D
  have hQ'2 : autPoint Z h.symm Q'' ∈ D.Lev 2 :=
    D.lev_anti _ (D.lev_anti _ (D.lev_anti _ (D.lev_anti _ hQ'6)))
  have hP''D : D.Θi s (autPoint Z h.symm Q'') ∈ D.disc (TowerExtensions.identityPoint Z) s := ⟨_, hb1D, rfl⟩
  obtain ⟨hDeq, -, -, hD5⟩ := Desingularization.HenselianFunctions.disc_independent_of_param _ _ D
  have hgen' : D.Gen (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [hGen]; exact hGI Z D J R₀ A₀ hH
  have hP''D' : D.Θi s (autPoint Z h.symm Q'') ∈ D.disc (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [← hDeq _ _ _ hE hg hgen']; exact hP''D
  have hP''5 := hD5 _ _ _ hE hg hP''D
  have hFC := isRestrictionOfSecondChartPoint_of_mem_disc hLF Z D J R₀ A₀ hH _ hP''D'
  have hΘP'' : D.Θ s (D.Θi s (autPoint Z h.symm Q'')) = autPoint Z h.symm Q'' := D.Θ_Θi s hsD _ hQ'2
  have hhP2 : autPoint Z h (D.Θi s (autPoint Z h.symm Q'')) ∈ D.Lev 2 := by
    rw [hLev] at hP''5 ⊢
    refine ⟨?_, fun i => ?_⟩
    · exact AutomorphismPoints.pointLevel_subset_of_le X (by norm_num) (AutomorphismPoints.mem_pointLevel_six_of_isRestrictionOfSecondChartPoint X _ (AutomorphismPoints.isRestrictionOfSecondChartPoint_comp X h hi _ hFC))
    · show ‖h ((D.Θi s (autPoint Z h.symm Q'')).2 i)‖ = _
      rw [hi]; exact hP''5.2 i
  refine ⟨_, hP''D, ?_⟩
  have e1 : D.Θ (fun i => h (s i)) (autPoint Z h (D.Θi s (autPoint Z h.symm Q''))) = Q'' := by
    rw [eqTh _ hFC, hΘP'']; exact AutomorphismPoints.autPoint_autPoint_symm Z h Q''
  have := D.Θi_Θ _ hsD' _ hhP2
  rw [e1] at this
  exact this

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
