import Desingularization.SemistableReduction.StableCharts.AlgHomEqualizer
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

theorem map_variables_eq_of_map_parameter_eq_of_map_gaussVariables_eq (Z : LaterGaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hu : g Y.u = Y.u) (hb : ∀ i, g (Z.b i) = Z.b i) :
    ∀ i, g (TowerExtensions.parameterAndGaussVariables Z i) = TowerExtensions.parameterAndGaussVariables Z i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [TowerExtensions.parameterAndGaussVariables] using hu
  · simpa [TowerExtensions.parameterAndGaussVariables] using hb j

theorem mem_pointLevel_one_of_mem_pointLevel_six {Q : productChartRing X.C₁ a →ₐ[k] Ω} (h : Q ∈ X.Lev 6) : Q ∈ X.Lev 1 :=
  X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h))))

theorem exists_localHenselization_secondChart_subalgebra (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ S₂ : Subalgebra k Ω, (S₂ : Set Ω) = localHenselization (normValuation Ω) (productChartRing X.C₂ a) ∧ ∃ hRa2 : productChartRing X.C₁ a ≤ S₂,
      IsCentredPoint S₂ X.C₂.x S₂.val ∧ (productChartRing X.C₁ a).val ∈ X.Lev 6 ∧ S₂.val.comp (Subalgebra.inclusion hRa2) = (productChartRing X.C₁ a).val := by
  have hC12 : X.C₁.R ≤ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_eq_localHenselization hP1 hLF K X.C₂ a hGK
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
    ?_, AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]⟩
  have e : (productChartRing X.C₂ a).val.comp (Subalgebra.inclusion hRa12) = (productChartRing X.C₁ a).val :=
    AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]
  rw [← e]
  exact X.lev_top hRa12 _ hptR

theorem familyPoint_identityPoint_eq_autPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : LaterGaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsCompatibleAutomorphism Z t g) :
    familyPoint Z true t (TowerExtensions.identityPoint Z) = autPoint Z g (TowerExtensions.identityPoint Z) ∧ familyPoint Z false t (TowerExtensions.identityPoint Z) = autPoint Z g.symm (TowerExtensions.identityPoint Z) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := map_variables_eq_of_map_parameter_eq_of_map_gaussVariables_eq Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_localRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, hl, hval⟩ := exists_localHenselization_secondChart_subalgebra (X := X) hP1 hLF hGK
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → X.mφ bb t (productChartRing X.C₁ a).val = (h : Ω →ₐ[k] Ω).comp (productChartRing X.C₁ a).val := by
    intro bb h hh ha
    refine productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
        rw [← SetLike.mem_coe, hS₂']
        cases bb
        · exact (X.g_mem t f hf).2
        · exact (X.g_mem t f hf).1
      have := X.mφ_eq S₂ hRa2 hS₂' S₂.val hpt bb t f ⟨_, hm⟩ rfl
      rw [hval] at this
      rw [this, Subalgebra.val_apply, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom, hh f hf]
    · rw [(X.moves_apply_coordinate_eq _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom, hf, ha]
  exact ⟨Prod.ext (key true g (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga)
      (funext fun i => (fixv i).symm),
    Prod.ext (key false g.symm (fun f hf => symm_eq_isometricFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm))
      (funext fun i => ((AlgEquiv.symm_apply_eq _).mpr (fixv i).symm).symm)⟩

def FamilyExists : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsCompatibleAutomorphism Z t g → ∃ F : Desingularization.HenselianFunctions.CompatibleBijection D, F.φ = familyPoint Z true t ∧ F.φi = familyPoint Z false t

def IsGenericAtIdentity : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u)

def IsEquivariantAtIdentity : Prop := ∀ (Z : LaterGaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (TowerExtensions.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ h : Ω ≃ₐ[k] Ω, (∀ y, ‖h y‖ = ‖y‖) → (∀ i, h (a i) = a i) → ∀ s, TowerExtensions.IsGenericParameter Z (TowerExtensions.identityPoint Z) s →
  ∀ P' ∈ D.disc (autPoint Z h (TowerExtensions.identityPoint Z)) (fun i => h (s i)), ∃ P'' ∈ D.disc (TowerExtensions.identityPoint Z) s, P' = autPoint Z h P''

theorem familyConjugation_of_familyExists (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hF : FamilyExists (X := X) (Y := Y))
    (hGI : IsGenericAtIdentity (X := X) (Y := Y)) (hEq : IsEquivariantAtIdentity (X := X) (Y := Y)) : FamilyConjugation (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG P hP
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hi, hg, -, -⟩ := id hG
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param]
  have ga' : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm
  have hE : D.E0 (TowerExtensions.identityPoint Z) := by
    rw [hE0]
    exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hs := hGI Z D J R₀ A₀ hH
  have hg0 : D.Gen (TowerExtensions.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hGen]
    exact hs
  obtain ⟨F, hF1, hF2⟩ := hF Z D J R₀ A₀ hH t ht g hG
  have hst := Desingularization.HenselianFunctions.disc_stable_under_bijection _ _ D F (TowerExtensions.identityPoint Z) _ P hE hg0 hP
  obtain ⟨hpi1, hpi2⟩ := familyPoint_identityPoint_eq_autPoint hP1 hLF Z hGa t g hG
  constructor
  · have hgen : D.Gen (F.φ (TowerExtensions.identityPoint Z)) (fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF1, hpi1, hGen]
      exact isGenericParameter_autPoint_of_isometry Z g hi _ _ hs
    have h1 := hst.1 _ hgen
    rw [hF1, hpi1] at h1
    exact hEq Z D J R₀ A₀ hH g hi ga _ hs _ h1
  · have hgen : D.Gen (F.φi (TowerExtensions.identityPoint Z)) (fun i => g.symm ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF2, hpi2, hGen]
      exact isGenericParameter_autPoint_of_isometry Z g.symm hi' _ _ hs
    have h1 := hst.2 _ hgen
    rw [hF2, hpi2] at h1
    exact hEq Z D J R₀ A₀ hH g.symm hi' ga' _ hs _ h1

end ConjugationFamilies
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
