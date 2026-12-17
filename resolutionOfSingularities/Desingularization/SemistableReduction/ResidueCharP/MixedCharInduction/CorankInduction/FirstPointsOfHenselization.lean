import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PointsOverEtaOneOfHenselization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.IdentityDiskConjugation
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamily
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.DynamicalFamilyOfPsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.PsiEquations
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FirstPointsAndBalls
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
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation hiding FamilyPreservesPointsOverEtaOne ExistsHenselizationPointExtendingQ familyPreservesPointsOverEtaOne_of_existsHenselizationPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem familyPreservesFirstPoints_of_existsHenselizationPoint (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hQP : ExistsHenselizationPoint (X := X) (Y := Y)) :
    FamilyPreservesFirstPoints (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hS t ht g₀ _hg₀ Q hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, hJ, -⟩ := id hS
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂, hRa2, -, -, -⟩ :=
    exists_subalgebra_eq_henselization_productChartRing (X := X) hP1 hLF hGK
  obtain ⟨ρ, hρc, hρQ, hρa, -⟩ := hQP Z D J R₀ A₀ hS S₂ hS₂
  obtain ⟨j, hj, hja, ⟨hjC, hjA⟩, hjV⟩ := hQ
  obtain ⟨gt, hgt, hgtF, hgtb, -⟩ := hJ t ht
  have memP : ∀ y ∈ X.C₁.R, y ∈ productChartRing X.C₁ a := fun y hy =>
    le_centerSubalgebra (normValuation Ω) _ ((le_sup_left : X.C₁.R ≤ X.C₁.R ⊔ _) hy)
  have memPa : ∀ i, a i ∈ productChartRing X.C₁ a := fun i =>
    le_centerSubalgebra (normValuation Ω) _ ((le_sup_right : Algebra.adjoin _ _ ≤ X.C₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have memR₁ : ∀ y ∈ Z.R₁.R, y ∈ productChartRing Z.R₁ a := fun y hy =>
    le_centerSubalgebra (normValuation Ω) _ ((le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ _) hy)
  have memR₁a : ∀ i, a i ∈ productChartRing Z.R₁ a := fun i =>
    le_centerSubalgebra (normValuation Ω) _ ((le_sup_right : Algebra.adjoin _ _ ≤ Z.R₁.R ⊔ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have memK : ∀ y ∈ X.C₁.R, y ∈ K := fun y hy => mem_of_mem_valuationChart_ring X.C₁ y hy
  have hC12 : ∀ y ∈ X.C₁.R, y ∈ X.C₂.R := fun y hy => (X.h₂ true).le.1.1 hy
  have hC13 : ∀ y ∈ X.C₁.R, y ∈ X.C₃.R := fun y hy => (X.h₃ true).le.1.1 (hC12 y hy)
  let π := ((j : Ω →ₐ[k] Ω).restrictScalars (groundValuationRing k (normValuation Ω))).comp ρ
  have hπc : IsCentredPoint S₂ X.C₂.x π := isCentredPoint_comp_isometry hρc j hj
  have hgen : ∀ x : productChartRing X.C₁ a,
      (x : Ω) ∈ X.C₁.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) →
      Q.1 x = π.comp (Subalgebra.inclusion hRa2) x := by
    have hle : X.C₁.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) ≤
        (AlgHom.equalizer Q.1 (π.comp (Subalgebra.inclusion hRa2))).map (productChartRing X.C₁ a).val := by
      refine sup_le ?_ ?_
      · intro y hy
        refine ⟨⟨y, memP y hy⟩, ?_, rfl⟩
        obtain ⟨f, hf⟩ : ∃ f : adjoinParams (adjoinParams K ![Y.u]) Z.b, (f : Ω) = y :=
          ⟨⟨y, (le_sup_left.trans le_sup_left : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (memK y hy)⟩, rfl⟩
        obtain ⟨f'', hf''⟩ : ∃ f'' : adjoinParams K ![Y.u], (f'' : Ω) = y :=
          ⟨⟨y, (le_sup_left : K ≤ adjoinParams K ![Y.u]) (memK y hy)⟩, rfl⟩
        have hQb : Z.Qb f = Y.Q f'' := Z.Qb_Q f'' f (hf''.trans hf.symm)
        have h1 := hjC f ⟨y, memP y hy⟩ ⟨Z.Qb f, memR₁ _ (Z.above f (by rw [hf]; exact hC13 y hy)).1⟩
          (by rw [hf]; exact hy) hf rfl
        have h2 := hρQ f'' ⟨y, hRa2 (memP y hy)⟩ (by rw [hf'']; exact hC12 y hy) hf''
        show Q.1 ⟨y, memP y hy⟩ = j (ρ ⟨y, hRa2 (memP y hy)⟩)
        rw [h1, h2]
        show j (Z.Qb f) = j (Y.Q f'')
        rw [hQb]
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        refine ⟨⟨a i, memPa i⟩, ?_, rfl⟩
        have h1 := hjA i ⟨a i, memPa i⟩ ⟨a i, memR₁a i⟩ rfl rfl
        have h2 := hρa i ⟨a i, hRa2 (memPa i)⟩ rfl
        show Q.1 ⟨a i, memPa i⟩ = j (ρ ⟨a i, hRa2 (memPa i)⟩)
        rw [h1, h2]
        show j (a i) = j (a i)
        rfl
    intro x hx
    obtain ⟨x', hx', hxx'⟩ := hle hx
    have hx'x : x' = x := Subtype.ext hxx'
    subst hx'x
    exact hx'
  have hQ1 : Q.1 = π.comp (Subalgebra.inclusion hRa2) := by
    refine AlgHom.ext fun x => ?_
    have hx2 : (x : Ω) ∈ localizationAtCenter (normValuation Ω)
        (X.C₁.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a)) := x.2
    obtain ⟨g1, hg1, h, hh, h1, hx⟩ := hx2
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hB : ∀ y ∈ X.C₁.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a),
        y ∈ productChartRing X.C₁ a := fun y hy => le_centerSubalgebra (normValuation Ω) _ hy
    have hhinv : h⁻¹ ∈ productChartRing X.C₁ a :=
      (show h⁻¹ ∈ localizationAtCenter (normValuation Ω)
        (X.C₁.R ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a)) from
        ⟨1, one_mem _, h, hh, h1, (one_div h).symm⟩)
    have hxe : x = (⟨g1, hB g1 hg1⟩ : productChartRing X.C₁ a) * ⟨h⁻¹, hhinv⟩ :=
      Subtype.ext (by rw [MulMemClass.coe_mul, hx, div_eq_mul_inv])
    have hHH : (⟨h, hB h hh⟩ : productChartRing X.C₁ a) * ⟨h⁻¹, hhinv⟩ = 1 :=
      Subtype.ext (by rw [MulMemClass.coe_mul, OneMemClass.coe_one]; exact mul_inv_cancel₀ hh0)
    have hinv : ∀ φ : productChartRing X.C₁ a →ₐ[groundValuationRing k (normValuation Ω)] Ω,
        φ ⟨h⁻¹, hhinv⟩ = (φ ⟨h, hB h hh⟩)⁻¹ := fun φ =>
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, hHH, map_one])
    rw [hxe, map_mul, map_mul, hinv, hinv, hgen _ hg1, hgen _ hh]
  have hu : Y.u ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.mpr
    ⟨⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have hFF1 : ∀ y ∈ Y.Q.fieldRange, gt y = (Y.FF₁ t).g y := fun y hy =>
    hgtF y ((le_sup_left : Y.Q.fieldRange ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) hy)
  have hgtu : gt Y.u = Y.u := (hFF1 _ hu).trans (Y.pushedFamily_apply_pushedVar.1 t)
  have hgta : ∀ i, gt (a i) = a i := fun i => by
    have hm : a i ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
      (le_sup_right : adjoin k (Set.range (Fin.append a Y.c)) ≤ adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
        (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd X.e i, Fin.append_left a Y.c i⟩)
    rw [hgtF _ hm]
    have := (Y.FF₁ t).map_param (Fin.castAdd X.e i)
    rwa [Fin.append_left] at this
  have hV : ∀ i, gt (BallDynamics.allVars Z i) = BallDynamics.allVars Z i :=
    aut_apply_variables_eq Z gt hgtu hgtb
  have hsymm : ∀ y ∈ Y.Q.fieldRange, gt.symm y = (Y.FF₁ t).g.symm y :=
    symm_eq_parameterFamily_aut_symm (Y.FF₁ t) gt hgt hgtF
  have key : ∀ (b : Bool) (G : Ω ≃ₐ[k] Ω), (∀ z, ‖G z‖ = ‖z‖) → (∀ i, G (a i) = a i) →
      (∀ i, G (BallDynamics.allVars Z i) = BallDynamics.allVars Z i) →
      (∀ y ∈ Y.Q.fieldRange, G y = (if b then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) y) →
      BallDynamics.IsConjugateOverGenericPoint Z (familyPoint Z b t Q) := by
    intro b G hG hGa' hGV hGF
    refine ⟨G.trans j, fun z => by rw [AlgEquiv.trans_apply, hj, hG],
      fun i => by rw [AlgEquiv.trans_apply, hGa', hja], ⟨?_, ?_⟩, ?_⟩
    · intro f f₀ f₁ hfC hf₀ hf₁
      obtain ⟨f'', hf''⟩ : ∃ f'' : adjoinParams K ![Y.u], (f'' : Ω) = f :=
        ⟨⟨f, (le_sup_left : K ≤ adjoinParams K ![Y.u]) (memK _ hfC)⟩, rfl⟩
      have hQb : Z.Qb f = Y.Q f'' := Z.Qb_Q f'' f hf''
      have hfC' : (f'' : Ω) ∈ X.C₁.R := by rw [hf'']; exact hfC
      have hmem : (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ (S₂ : Set Ω) := by
        rw [hS₂, ← hf₀]
        cases b
        · simpa using (X.g_mem t _ hfC).2
        · simpa using (X.g_mem t _ hfC).1
      obtain ⟨f', hf'⟩ : ∃ f' : S₂, (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) :=
        ⟨⟨_, hmem⟩, rfl⟩
      have hm := X.mφ_eq S₂ hRa2 hS₂ π hπc b t f₀ f' hf'
      have hind := Y.ind S₂ hS₂ ρ hρc hρQ hρa t f'' hfC' f'
      show X.mφ b t Q.1 f₀ = j (G f₁)
      rw [hQ1, hm]
      show j (ρ f') = j (G f₁)
      rw [hf₁, hQb, hGF _ (AlgHom.mem_fieldRange.mpr ⟨f'', rfl⟩)]
      cases b
      · have e := hind.2 (by rw [hf', hf'', hf₀]; simp)
        rw [← e]; simp
      · have e := hind.1 (by rw [hf', hf'', hf₀]; simp)
        rw [← e]; simp
    · intro i f₀ f₁ hf₀ hf₁
      have hmem : (f₀ : Ω) ∈ S₂ := hRa2 f₀.2
      have hfix : (f₀ : Ω) = (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) := by
        rw [hf₀]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          rw [eq_comm, AlgEquiv.symm_apply_eq]
          exact ((FF t).map_param i).symm
        · simp only [if_true]
          exact ((FF t).map_param i).symm
      have hm := X.mφ_eq S₂ hRa2 hS₂ π hπc b t f₀ ⟨f₀, hmem⟩ hfix
      show X.mφ b t Q.1 f₀ = j (G f₁)
      rw [hQ1, hm]
      show j (ρ ⟨f₀, hmem⟩) = j (G f₁)
      rw [hρa i ⟨f₀, hmem⟩ hf₀, hf₁, hGa']
    · intro i f hf
      show j (G f) = Q.2 i
      rw [show G (f : Ω) = f by rw [hf, hGV i]]
      exact hjV i f hf
  refine ⟨key true gt hgt hgta hV (fun y hy => by simpa using hFF1 y hy), key false gt.symm ?_ ?_ ?_ ?_⟩
  · intro z
    have := hgt (gt.symm z)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · intro i
    rw [AlgEquiv.symm_apply_eq]
    exact (hgta i).symm
  · intro i
    rw [AlgEquiv.symm_apply_eq]
    exact (hV i).symm
  · intro y hy
    simpa using hsymm y hy

end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
