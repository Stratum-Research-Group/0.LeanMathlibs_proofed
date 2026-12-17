import Desingularization.LogResolution.StableChartRefinement.AutomorphismEqualizerSubalgebra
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

theorem apply_variables_eq_of_fixes_gaussVars (Z : GaussExtension Y) (g : Ω ≃ₐ[k] Ω) (hu : g Y.u = Y.u) (hb : ∀ i, g (Z.b i) = Z.b i) :
    ∀ i, g (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [ChartDynamics.allGaussVars] using hu
  · simpa [ChartDynamics.allGaussVars] using hb j

theorem mem_pointLevel_one_of_mem_pointLevel_six {Q : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω} (h : Q ∈ X.Lev 6) : Q ∈ X.Lev 1 :=
  X.lev_anti 1 (X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 h))))

theorem exists_localHenselization_subalgebra_identityPoint [Desingularization.LogResolution.IsPerfectPrimeField k] (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ S₂ : Subalgebra k Ω, (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) ∧ ∃ hRa2 : centerSubalgebraSupAdjoin X.C₁ a ≤ S₂,
      IsCentredPoint S₂ X.C₂.x S₂.val ∧ (centerSubalgebraSupAdjoin X.C₁ a).val ∈ X.Lev 6 ∧ S₂.val.comp (Subalgebra.inclusion hRa2) = (centerSubalgebraSupAdjoin X.C₁ a).val := by
  have hC12 : X.C₁.R ≤ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_eq_localHenselization hP1 hLF K X.C₂ a hGK X.secondChart_isCenterOfFiniteType
  have hS₂' : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := by rw [hS₂, localHenselization_centerSubalgebra]
  have hRa2 : centerSubalgebraSupAdjoin X.C₁ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    have : f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₁ a) :=
      mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₁.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.G₁ c hc))) f hf
    rw [localHenselization_centerSubalgebra] at this ⊢
    exact localHenselization_mono _ (sup_le_sup_right hC12 _) this
  have hS21 : ∀ f ∈ S₂, normValuation Ω f ≤ 1 := by
    obtain ⟨C', hC', -, hG', -⟩ := hP1 K X.C₂ N a hGK
    obtain ⟨⟨S', hS', -, h1, -⟩, -⟩ := hLF _ _ C' (hG' _ X.secondChart_isCenterOfFiniteType)
    intro f hf
    apply h1
    rw [← SetLike.mem_coe, hS', hC', ← hS₂']
    exact hf
  have hRa12 : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := fun f hf => centerLocalization_mono _ (sup_le_sup_right hC12 _) hf
  have hRa2S : centerSubalgebraSupAdjoin X.C₂ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType c hc))) f hf
  have hptR : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val :=
    ⟨fun f => ⟨norm_le_one_of_normValuation_le_one (hS21 f (hRa2S f.2)), id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩
  refine ⟨S₂, hS₂', hRa2, ⟨fun f => ⟨norm_le_one_of_normValuation_le_one (hS21 f f.2), id⟩, fun i f hf => by rw [Subalgebra.coe_val, hf]⟩,
    ?_, AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]⟩
  have e : (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion hRa12) = (centerSubalgebraSupAdjoin X.C₁ a).val :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]
  rw [← e]
  exact X.lev_top hRa12 _ hptR

theorem translate_identityPoint_eq_mapPoint [Desingularization.LogResolution.IsPerfectPrimeField k] (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g) :
    mapByFamily Z true t (ChartDynamics.identityPoint Z) = mapByAut Z g (ChartDynamics.identityPoint Z) ∧ mapByFamily Z false t (ChartDynamics.identityPoint Z) = mapByAut Z g.symm (ChartDynamics.identityPoint Z) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := apply_variables_eq_of_fixes_gaussVars Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, hl, hval⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → X.mφ bb t (centerSubalgebraSupAdjoin X.C₁ a).val = (h : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin X.C₁ a).val := by
    intro bb h hh ha
    refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
        rw [← SetLike.mem_coe, hS₂']
        cases bb
        · exact (X.g_mem t f hf).2
        · exact (X.g_mem t f hf).1
      have := X.mφ_eq S₂ hRa2 hS₂' S₂.val hpt bb t f ⟨_, hm⟩ rfl
      rw [hval] at this
      rw [this, Subalgebra.val_apply, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom, hh f hf]
    · rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom, hf, ha]
  exact ⟨Prod.ext (key true g (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga)
      (funext fun i => (fixv i).symm),
    Prod.ext (key false g.symm (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm))
      (funext fun i => ((AlgEquiv.symm_apply_eq _).mpr (fixv i).symm).symm)⟩

def ExistsFamilyOfDynamics : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g → ∃ F : Desingularization.HenselianFunctions.CompatibleBijection D, F.φ = mapByFamily Z true t ∧ F.φi = mapByFamily Z false t

def IsGenericAtIdentity : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)

def DomainEquivariant : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ h : Ω ≃ₐ[k] Ω, (∀ y, ‖h y‖ = ‖y‖) → (∀ i, h (a i) = a i) → ∀ s, ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) s →
  ∀ P' ∈ D.disc (mapByAut Z h (ChartDynamics.identityPoint Z)) (fun i => h (s i)), ∃ P'' ∈ D.disc (ChartDynamics.identityPoint Z) s, P' = mapByAut Z h P''

theorem conjugatesDomainByAut_of_families [Desingularization.LogResolution.IsPerfectPrimeField k] (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hF : ExistsFamilyOfDynamics (X := X) (Y := Y))
    (hGI : IsGenericAtIdentity (X := X) (Y := Y)) (hEq : DomainEquivariant (X := X) (Y := Y)) : ConjugatesDomainByAut (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG P hP
  obtain ⟨-, -, -, -, hE0, -, hGen, -, -, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hi, hg, -, -⟩ := id hG
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have ga' : ∀ i, g.symm (a i) = a i := fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm
  have hE : D.E0 (ChartDynamics.identityPoint Z) := by
    rw [hE0]
    exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hs := hGI Z D J R₀ A₀ hH
  have hg0 : D.Gen (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [hGen]
    exact hs
  obtain ⟨F, hF1, hF2⟩ := hF Z D J R₀ A₀ hH t ht g hG
  have hst := Desingularization.HenselianFunctions.disc_stable_under_bijection _ _ D F (ChartDynamics.identityPoint Z) _ P hE hg0 hP
  obtain ⟨hpi1, hpi2⟩ := translate_identityPoint_eq_mapPoint hP1 hLF Z hGa t g hG
  constructor
  · have hgen : D.Gen (F.φ (ChartDynamics.identityPoint Z)) (fun i => g ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF1, hpi1, hGen]
      exact isGenericParam_map_aut Z g hi _ _ hs
    have h1 := hst.1 _ hgen
    rw [hF1, hpi1] at h1
    exact hEq Z D J R₀ A₀ hH g hi ga _ hs _ h1
  · have hgen : D.Gen (F.φi (ChartDynamics.identityPoint Z)) (fun i => g.symm ((Y.s' / fun _ => Y.u : Fin X.e → Ω) i)) := by
      rw [hF2, hpi2, hGen]
      exact isGenericParam_map_aut Z g.symm hi' _ _ hs
    have h1 := hst.2 _ hgen
    rw [hF2, hpi2] at h1
    exact hEq Z D J R₀ A₀ hH g.symm hi' ga' _ hs _ h1

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
