import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPointsOverEtaOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FamilyPropertyOfSolvability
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

theorem familyPreservesPointsOverEtaOne_of_existsHenselizationPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hQP : ExistsHenselizationPointExtendingQ (X := X) (Y := Y)) :
    FamilyPreservesPointsOverEtaOne (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hSt t ht g hg Q hQ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hGa, _, _, hJ, _⟩ := id hSt
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨g₁, hg₁iso, hg₁F, hg₁b, -⟩ := hJ t ht
  obtain ⟨S₂, hS₂, hRa2, -, -, -⟩ :=
    exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  obtain ⟨ρ, hρc, hρQ, hρa, -⟩ := hQP Z D J R₀ A₀ hSt S₂ hS₂
  unfold BallDynamics.IsConjugateOverGenericPoint at hQ
  obtain ⟨j, hjiso, hja, hLO⟩ := hQ
  unfold BallDynamics.LiesOver LaterGaussExtension.LiesUnder at hLO
  obtain ⟨⟨hLU1, hLU2⟩, hvars⟩ := hLO
  let π' := ((j : Ω →ₐ[k] Ω).restrictScalars
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))).comp ρ
  have hπ'c : IsCentredPoint S₂ X.C₂.x π' := isCentredPoint_comp_isometry hρc j hjiso
  have hπ'apply : ∀ f : S₂, π' f = j (ρ f) := fun f => rfl
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC23 : ∀ f ∈ X.C₂.R, f ∈ X.C₃.R := fun f hf => (X.h₃ true).le.1.1 hf
  have hC1K : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_valuationChart_ring X.C₁
  have hKu : ∀ f ∈ K, f ∈ adjoinParams K ![Y.u] := fun f hf =>
    (le_sup_left : K ≤ adjoinParams K ![Y.u]) hf
  have hKub : ∀ f ∈ adjoinParams K ![Y.u], f ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun f hf =>
    (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) hf
  have hQbR : ∀ F : adjoinParams (adjoinParams K ![Y.u]) Z.b, (F : Ω) ∈ X.C₁.R →
      Z.Qb F ∈ productChartRing Z.R₁ a := by
    intro F hF
    exact le_centerSubalgebra (normValuation Ω) _
      ((le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ _) (Z.above F (hC23 _ (hC12 _ hF))).1)
  have hQeq : Q.1 = π'.comp (Subalgebra.inclusion hRa2) := by
    apply productChartRing_algHom_ext X.C₁ a
    · intro f hf
      have hfK := hC1K _ hf
      let F0 : adjoinParams K ![Y.u] := ⟨f, hKu _ hfK⟩
      let F : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨f, hKub _ (hKu _ hfK)⟩
      have hQbF : Z.Qb F = Y.Q F0 := Z.Qb_Q F0 F rfl
      rw [hLU1 F f ⟨Z.Qb F, hQbR F hf⟩ hf rfl rfl]
      show j (Z.Qb F) = j (ρ (Subalgebra.inclusion hRa2 f))
      rw [hρQ F0 (Subalgebra.inclusion hRa2 f) (hC12 _ hf) rfl, hQbF]
    · intro i f hf
      have hai : a i ∈ productChartRing Z.R₁ a :=
        le_centerSubalgebra (normValuation Ω) _
          ((le_sup_right : Algebra.adjoin _ (Set.range a) ≤ Z.R₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hLU2 i f ⟨a i, hai⟩ hf rfl]
      show j (a i) = j (ρ (Subalgebra.inclusion hRa2 f))
      rw [hρa i (Subalgebra.inclusion hRa2 f) hf]
  have main : ∀ (b : Bool) (G : Ω ≃ₐ[k] Ω), (∀ z, ‖G z‖ = ‖z‖) → (∀ i, G (a i) = a i) →
      G Y.u = Y.u → (∀ i, G (Z.b i) = Z.b i) →
      (∀ F0 : adjoinParams K ![Y.u], (F0 : Ω) ∈ X.C₁.R → ∀ f' : S₂,
        (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) F0 → ρ f' = G (Y.Q F0)) →
      BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z b t Q) := by
    intro b G hGiso hGa' hGu hGb hGρ
    have hfix : ∀ i, (if b then (FF t).g else (FF t).g.symm) (a i) = a i := by
      intro i
      cases b
      · exact (FF t).g.symm_apply_eq.mpr ((FF t).map_param i).symm
      · exact (FF t).map_param i
    unfold BallDynamics.IsConjugateOverGenericPoint BallDynamics.LiesOver LaterGaussExtension.LiesUnder
    refine ⟨G.trans j, fun z => by simp [hjiso, hGiso], fun i => by simp [hGa', hja], ⟨?_, ?_⟩, ?_⟩
    · intro F f₀ f₁ hF hFf hf₁
      show X.mφ b t Q.1 f₀ = j (G f₁)
      have hf₀C : (f₀ : Ω) ∈ X.C₁.R := hFf ▸ hF
      have hf₀S : (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ S₂ := by
        rw [← SetLike.mem_coe, hS₂]
        cases b
        · exact (X.g_mem t _ hf₀C).2
        · exact (X.g_mem t _ hf₀C).1
      rw [hQeq, X.mφ_eq S₂ hRa2 hS₂ π' hπ'c b t f₀ ⟨_, hf₀S⟩ rfl, hπ'apply]
      let F0 : adjoinParams K ![Y.u] := ⟨F, hKu _ (hC1K _ hF)⟩
      rw [hGρ F0 hF ⟨_, hf₀S⟩
        (congrArg (fun x => (if b then (FF t).g else (FF t).g.symm) x) hFf.symm),
        hf₁, Z.Qb_Q F0 F rfl]
    · intro i f₀ f₁ hf₀ hf₁
      show X.mφ b t Q.1 f₀ = j (G f₁)
      have hf₀S : (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ S₂ := by
        rw [hf₀, hfix i, ← hf₀]
        exact hRa2 f₀.2
      have hval : ((⟨_, hf₀S⟩ : S₂) : Ω) = a i := by
        show (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) = a i
        rw [hf₀, hfix i]
      rw [hQeq, X.mφ_eq S₂ hRa2 hS₂ π' hπ'c b t f₀ ⟨_, hf₀S⟩ rfl, hπ'apply,
        hρa i ⟨_, hf₀S⟩ hval, hf₁, hGa' i]
    · intro i f hf
      show j (G f) = Q.2 i
      rw [hf, aut_apply_variables_eq Z G hGu hGb i, ← hf]
      exact hvars i f hf
  have hLa : ∀ i, a i ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c) := fun i =>
    (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
      (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd X.e i, Fin.append_left a Y.c i⟩)
  have hg₁a : ∀ i, g₁ (a i) = a i := fun i => by
    rw [hg₁F _ (hLa i)]
    have h := (Y.FF₁ t).map_param (Fin.castAdd X.e i)
    rwa [Fin.append_left] at h
  have huK : Y.u ∈ adjoinParams K ![Y.u] :=
    (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  have huQ : Y.u ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.mpr ⟨⟨Y.u, huK⟩, Y.Q_u _ rfl⟩
  have hg₁u : g₁ Y.u = Y.u := by
    rw [hg₁F _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) huQ)]
    exact Y.pushedFamily_apply_pushedVar.1 t
  have hQr : ∀ F0 : adjoinParams K ![Y.u], Y.Q F0 ∈ Y.Q.fieldRange := fun F0 =>
    AlgHom.mem_fieldRange.mpr ⟨F0, rfl⟩
  refine ⟨main true g₁ hg₁iso hg₁a hg₁u hg₁b ?_, main false g₁.symm ?_ ?_ ?_ ?_ ?_⟩
  · intro F0 hF0 f' hf'
    rw [hg₁F _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) (hQr F0))]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t F0 hF0 f').1 hf').symm
  · intro z
    rw [← hg₁iso (g₁.symm z), AlgEquiv.apply_symm_apply]
  · intro i
    rw [AlgEquiv.symm_apply_eq, hg₁a i]
  · rw [AlgEquiv.symm_apply_eq, hg₁u]
  · intro i
    rw [AlgEquiv.symm_apply_eq, hg₁b i]
  · intro F0 hF0 f' hf'
    rw [symm_eq_parameterFamily_aut_symm (Y.FF₁ t) g₁ hg₁iso hg₁F _ (hQr F0)]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t F0 hF0 f').2 hf').symm

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
