import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBalls
import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamicsOfSolvable
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LocalUniformization.ResolutionAndUniformization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.StableChartRefinement.AutomorphismEqualizerSubalgebra
import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.BallNormsOfFamilyMap
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.ChartHenselizationDescent
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.ConjugationByAutomorphism
import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamics
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.LocalHenselization
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.StableChartRefinement.TorusActionEqualizer
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (_root_.Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
open Desingularization.LogResolution.LocalMonomialization

omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem mem_field_of_mem_chart_R {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω}
    (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hBK : ∀ x ∈ B, x ∈ K := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, B.one_mem, (div_one x).symm⟩
  exact div_mem (hBK g hg) (hBK h hh)

theorem familyPreservesGenericPoints_of_existsPointOfHenselization (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) :
    FamilyPreservesGenericPoints (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht _g _hg Q hQ
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, hJ, -⟩ := hH'
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂, hRa2, -, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  obtain ⟨ρ, hρc, hρQ, hρa, -⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂
  obtain ⟨g₁, hg₁i, hg₁F, hg₁b, -⟩ := hJ t ht
  simp only [ChartDynamics.IsConjugateOverChartPoint, ChartDynamics.LiesOver, GaussExtension.LiesUnder] at hQ
  obtain ⟨j, hji, hja, ⟨hL1, hL2⟩, hL3⟩ := hQ
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h23 : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1
  let π : S₂ →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp ρ
  have hπ : IsCentredPoint S₂ X.C₂.x π := isCentredPoint_comp_isometry hρc j hji
  have hQ1 : Q.1 = π.comp (Subalgebra.inclusion hRa2) := by
    apply centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a
    · intro f hf
      have hfK : (f : Ω) ∈ K := mem_field_of_mem_chart_R X.C₁ hf
      let fK : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hfK⟩
      let fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
        ⟨f, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) fK.2⟩
      have hQb : Z.Qb fb = Y.Q fK := Z.Qb_Q fK fb rfl
      have hC3 : (fb : Ω) ∈ X.C₃.R := h23 (h12 hf)
      have hR1 : Z.Qb fb ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) (Z.above fb hC3).1)
      rw [hL1 fb f ⟨_, hR1⟩ hf rfl rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, π]
      rw [hρQ fK (Subalgebra.inclusion hRa2 f) (h12 hf) rfl, hQb]
    · intro i f hf
      have ha1 : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a))
          (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hL2 i f ⟨a i, ha1⟩ hf rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, π]
      rw [hρa i (Subalgebra.inclusion hRa2 f) hf]
  have hQfr : ∀ fK : adjoinTuple K ![Y.u], Y.Q fK ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := fun fK =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) (AlgHom.mem_fieldRange.2 ⟨fK, rfl⟩)
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have hm : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := by
      apply (le_sup_right : adjoin k (Set.range (Fin.append a Y.c)) ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
      apply IntermediateField.subset_adjoin
      exact ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩
    rw [hg₁F _ hm]
    have := (Y.FF₁ t).apply_param_eq (Fin.castAdd _ i)
    rwa [Fin.append_left] at this
  have hg₁u : g₁ Y.u = Y.u := by
    let fu : adjoinTuple K ![Y.u] :=
      ⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin _ _ ⟨0, by simp⟩)⟩
    have hfu : Y.Q fu = Y.u := Y.Q_u fu rfl
    rw [← hfu, hg₁F _ (hQfr fu), hfu]
    exact Y.pushedFamilies_apply_gaussVariable_eq.1 t
  have hg₁v : ∀ i, g₁ (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hg₁u
    · simpa [ChartDynamics.allGaussVars] using hg₁b i
  have key : ∀ (b : Bool) (gb : Ω ≃ₐ[k] Ω), (∀ y, ‖gb y‖ = ‖y‖) → (∀ i, gb (a i) = a i) →
      (∀ i, gb (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) →
      (∀ fK : adjoinTuple K ![Y.u], (fK : Ω) ∈ X.C₁.R → ∀ f' : S₂,
        (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) fK → gb (Y.Q fK) = ρ f') →
      ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z b t Q) := by
    intro b gb hgi hga hgv hgQ
    simp only [ChartDynamics.IsConjugateOverChartPoint, ChartDynamics.LiesOver, GaussExtension.LiesUnder]
    refine ⟨gb.trans j, fun z => by simp [hji, hgi], fun i => by simp [hga, hja], ⟨?_, ?_⟩, ?_⟩
    · intro f f₀ f₁ hf hf0 hf1
      have hC1 : (f₀ : Ω) ∈ X.C₁.R := hf0 ▸ hf
      have hmem : (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ S₂ := by
        have hg := X.g_mem t _ hC1
        show _ ∈ (S₂ : Set Ω)
        rw [hS₂]
        cases b
        · simpa using hg.2
        · simpa using hg.1
      have hfK : (f : Ω) ∈ K := mem_field_of_mem_chart_R X.C₁ hf
      let fK : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hfK⟩
      have hQb : Z.Qb f = Y.Q fK := Z.Qb_Q fK f rfl
      show X.mφ b t Q.1 f₀ = _
      rw [hQ1, X.mφ_eq S₂ hRa2 hS₂ π hπ b t f₀ ⟨_, hmem⟩ rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, π]
      rw [hf1, hQb, hgQ fK hf ⟨_, hmem⟩ (by rw [hf0])]
    · intro i f₀ f₁ h0 h1
      show X.mφ b t Q.1 f₀ = _
      have hφa : ((Subalgebra.inclusion hRa2 f₀ : S₂) : Ω) = (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) := by
        simp only [Subalgebra.coe_inclusion, h0]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          exact ((AlgEquiv.symm_apply_eq _).2 ((FF t).apply_param_eq i).symm).symm
        · simp only [if_true]
          exact ((FF t).apply_param_eq i).symm
      rw [hQ1, X.mφ_eq S₂ hRa2 hS₂ π hπ b t f₀ _ hφa]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, π]
      rw [hρa i _ (by simp [h0]), h1, hga]
    · intro i f hf
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
      rw [hf, hgv]
      have := hL3 i f hf
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom] at this
      rw [hf] at this
      exact this
  refine ⟨key true g₁ hg₁i hg₁a hg₁v ?_, key false g₁.symm ?_ ?_ ?_ ?_⟩
  · intro fK hf f' hf'
    rw [hg₁F _ (hQfr fK)]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t fK hf f').1 (by simpa using hf'))
  · intro y
    rw [← hg₁i (g₁.symm y), AlgEquiv.apply_symm_apply]
  · intro i
    exact (AlgEquiv.symm_apply_eq g₁).2 (hg₁a i).symm
  · intro i
    exact (AlgEquiv.symm_apply_eq g₁).2 (hg₁v i).symm
  · intro fK hf f' hf'
    rw [symm_eq_automorphismFamily_symm (Y.FF₁ t) g₁ hg₁i hg₁F (Y.Q fK) (AlgHom.mem_fieldRange.2 ⟨fK, rfl⟩)]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t fK hf f').2 (by simpa using hf'))

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
