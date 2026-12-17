import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AlgHomEqualizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem aut_apply_variables_eq (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hu : g Y.u = Y.u) (hb : ∀ i, g (Z.b i) = Z.b i) :
    ∀ i, g (BallDynamics.allVars Z i) = BallDynamics.allVars Z i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [BallDynamics.allVars] using hu
  · simpa [BallDynamics.allVars] using hb j

theorem mem_level_one_of_mem_level_six {Q : productChartRing X.C₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} (h : Q ∈ X.Lev 6) : Q ∈ X.Lev 1 :=
  X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h))))

theorem exists_subalgebra_eq_henselization_productChartRing (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ S₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) ∧ ∃ hRa2 : productChartRing X.C₁ a ≤ S₂,
      IsCentredPoint S₂ X.C₂.x S₂.val ∧ (productChartRing X.C₁ a).val ∈ X.Lev 6 ∧ S₂.val.comp (Subalgebra.inclusion hRa2) = (productChartRing X.C₁ a).val := by
  have hC12 : X.C₁.R ≤ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_eq_localHenselization_sup_adjoin hP1 hLF K X.C₂ a hGK
  have hS₂' : (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) := by rw [hS₂, localHenselization_centerSubalgebra]
  have hRa2 : productChartRing X.C₁ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    have : f ∈ localHenselization (normValuation Ω) (productChartRing X.C₁ a) := mem_localHenselization_of_mem _ _ f hf
    rw [localHenselization_centerSubalgebra] at this ⊢
    exact localHenselization_mono _ (sup_le_sup_right hC12 _) this
  have hS21 : ∀ f ∈ S₂, normValuation Ω f ≤ 1 := by
    obtain ⟨C', hC', -⟩ := hP1 K X.C₂ N a hGK
    obtain ⟨⟨S', hS', -, h1, -⟩, -⟩ := hLF _ C'
    intro f hf
    apply h1
    rw [← SetLike.mem_coe, hS', hC', ← hS₂']
    exact hf
  have hRa12 : productChartRing X.C₁ a ≤ productChartRing X.C₂ a := fun f hf => localizationAtCenter_mono _ (sup_le_sup_right hC12 _) hf
  have hRa2S : productChartRing X.C₂ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    exact mem_localHenselization_of_mem _ _ f hf
  have hptR : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (productChartRing X.C₂ a).val :=
    ⟨fun f => ⟨norm_le_one_of_normValuation_le_one (hS21 f (hRa2S f.2)), id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩
  refine ⟨S₂, hS₂', hRa2, ⟨fun f => ⟨norm_le_one_of_normValuation_le_one (hS21 f f.2), id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩,
    ?_, AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]⟩
  have e : (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion hRa12) = (productChartRing X.C₁ a).val :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]
  rw [← e]
  exact X.lev_top hRa12 _ hptR

theorem flow_identityPoint_eq_mapPointByAut (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtension Z t g) :
    familyPoint Z true t (BallDynamics.identityPoint Z) = mapPointByAut Z g (BallDynamics.identityPoint Z) ∧ familyPoint Z false t (BallDynamics.identityPoint Z) = mapPointByAut Z g.symm (BallDynamics.identityPoint Z) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := aut_apply_variables_eq Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, hl, hval⟩ := exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  have hl1 := mem_level_one_of_mem_level_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).map_param]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → X.mφ bb t (productChartRing X.C₁ a).val =
        (AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (h : Ω →ₐ[k] Ω)).comp (productChartRing X.C₁ a).val := by
    intro bb h hh ha
    refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
        rw [← SetLike.mem_coe, hS₂']
        cases bb
        · exact (X.g_mem t f hf).2
        · exact (X.g_mem t f hf).1
      have := X.mφ_eq S₂ hRa2 hS₂' S₂.val hpt bb t f ⟨_, hm⟩ rfl
      rw [hval] at this
      rw [this, Subalgebra.val_apply, AlgHom.comp_apply, Subalgebra.val_apply, AlgHom.restrictScalars_apply,
        AlgEquiv.coe_toAlgHom, hh f hf]
    · rw [(X.map_apply_eq_of_eq_param _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgHom.restrictScalars_apply,
        AlgEquiv.coe_toAlgHom, hf, ha]
  exact ⟨Prod.ext (key true g (fun f hf => hg f ((le_sup_left : K ≤ adjoinParams K a) (hK f hf))) ga)
      (funext fun i => (fixv i).symm),
    Prod.ext (key false g.symm (fun f hf => symm_eq_parameterFamily_aut_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm))
      (funext fun i => ((AlgEquiv.symm_apply_eq _).mpr (fixv i).symm).symm)⟩

def FamilyProperty : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtension Z t g → ∃ F : CompatibleFamily D, F.φ = familyPoint Z true t ∧ F.φi = familyPoint Z false t

def GenericAtIdentity : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)

def EquivarianceProperty : Prop := ∀ (Z : LaterGaussExtension Y) (D : ThetaDynamics (BallDynamics.ChartPoint Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ h : Ω ≃ₐ[k] Ω, (∀ y, ‖h y‖ = ‖y‖) → (∀ i, h (a i) = a i) → ∀ s, BallDynamics.IsGenericParameter Z (BallDynamics.identityPoint Z) s →
  ∀ P' ∈ D.domain (mapPointByAut Z h (BallDynamics.identityPoint Z)) (fun i => h (s i)), ∃ P'' ∈ D.domain (BallDynamics.identityPoint Z) s, P' = mapPointByAut Z h P''

theorem conjugationProperty_of_familyProperty (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hF : FamilyProperty (X := X) (Y := Y))
    (hGI : GenericAtIdentity (X := X) (Y := Y)) (hEq : EquivarianceProperty (X := X) (Y := Y)) : ConjugationProperty (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG P hP
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hi, hg, -, -⟩ := id hG
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinParams K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).map_param]
  have ga' : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm
  have hE : D.E0 (BallDynamics.identityPoint Z) := by
    rw [hE0]
    exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hs := hGI Z D J R₀ A₀ hH
  have hg0 : D.Gen (BallDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hGen]
    exact hs
  obtain ⟨F, hF1, hF2⟩ := hF Z D J R₀ A₀ hH t ht g hG
  have hst := domainStableUnderFamily _ _ D F (BallDynamics.identityPoint Z) _ P hE hg0 hP
  obtain ⟨hpi1, hpi2⟩ := flow_identityPoint_eq_mapPointByAut hP1 hLF Z hGa t g hG
  constructor
  · have hgen : D.Gen (F.φ (BallDynamics.identityPoint Z)) (fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF1, hpi1, hGen]
      exact isGenericParameter_mapPointByAut Z g hi _ _ hs
    have h1 := hst.1 _ hgen
    rw [hF1, hpi1] at h1
    exact hEq Z D J R₀ A₀ hH g hi ga _ hs _ h1
  · have hgen : D.Gen (F.φi (BallDynamics.identityPoint Z)) (fun i => g.symm ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF2, hpi2, hGen]
      exact isGenericParameter_mapPointByAut Z g.symm hi' _ _ hs
    have h1 := hst.2 _ hgen
    rw [hF2, hpi2] at h1
    exact hEq Z D J R₀ A₀ hH g.symm hi' ga' _ hs _ h1

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
