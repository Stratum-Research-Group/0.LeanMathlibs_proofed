import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CommonDenominator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace CompatibleIsometry
open Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem isGaussTuple_append_shiftVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val (Fin.append a Y.c) 1 := by
  have hle : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) ≤
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine sup_le le_sup_right ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      have h1 : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a :=
        (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
      exact (le_sup_left : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange)
        ((le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c))) h1)
    | right i =>
      rw [Fin.append_right]
      have h1 : Y.c i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) :=
        (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
          (IntermediateField.subset_adjoin k _
            ⟨Fin.natAdd 1 (Fin.natAdd X.e i), by rw [Fin.append_right, Fin.append_right]⟩)
      exact (le_sup_left : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange) h1
  exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.fieldRange_le_adjoinParams Z.Qb Y.Q Z.Qb_Q Z.Qb_b)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_adjoinParams_swap Y.gauss₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_of_le hle Z.gauss))

variable {Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y}

theorem adjoinParams_map_le_adjoin_evalThroughPoint (j : Ω ≃ₐ[k] Ω) (hja : ∀ i, j (a i) = a i) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z)
    (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) P) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)) a ≤
      IntermediateField.adjoin k (Set.range (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalThroughPoint P.1 P.2)) := by
  set Mf := IntermediateField.adjoin k (Set.range (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalThroughPoint P.1 P.2)) with hMf
  have memC : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, P.1 f ∈ Mf := fun f =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.C f, by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalThroughPoint_apply]⟩
  have memX : ∀ i, P.2 i ∈ Mf := fun i =>
    IntermediateField.subset_adjoin k _ ⟨MvPolynomial.X i, by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalThroughPoint_apply]⟩
  have hvars : ∀ i, j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = P.2 i := fun i => hP.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩ rfl
  have jQ : ∀ g (hgR : g ∈ X.C₁.R) (hgu : g ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]), j (Y.Q ⟨g, hgu⟩) ∈ Mf := by
    intro g hgR hgu
    have h3 : g ∈ X.C₃.R := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X hgR)
    have l := hP.1.1 ⟨g, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z h3⟩ ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hgR⟩ ⟨_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z h3)⟩ hgR rfl rfl
    have e : Z.Qb ⟨g, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_thirdChart Z h3⟩ = Y.Q ⟨g, hgu⟩ := Z.Qb_Q ⟨g, hgu⟩ _ rfl
    have e2 : P.1 ⟨g, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X hgR⟩ = j (Y.Q ⟨g, hgu⟩) := by rw [l, ← e]; rfl
    rw [← e2]; exact memC _
  have hK : ∀ (f : K) (f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]), (f : Ω) = f' → j (Y.Q f') ∈ Mf := by
    intro f f' hff'
    obtain ⟨B, hB, hR⟩ := X.C₁.aff
    obtain ⟨g, hg, h, hh, hfe⟩ := (hB.2.2 f).1 f.2
    have hBR : ∀ x ∈ B, x ∈ X.C₁.R := fun x hx => by
      have : x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      rw [← hR] at this; exact this
    have hKu : ∀ x ∈ B, x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := fun x hx =>
      (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ (hBR x hx))
    have ef : f' = ⟨g, hKu g hg⟩ / ⟨h, hKu h hh⟩ := Subtype.ext (by
      rw [← hff', hfe]; rfl)
    rw [ef, map_div₀, map_div₀]
    exact div_mem (jQ g (hBR g hg) _) (jQ h (hBR h hh) _)
  have hQ : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], j (Y.Q f) ∈ Mf := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.adjoinParams_algHom_mem ((j : Ω →ₐ[k] Ω).comp Y.Q) Mf hK (fun i f' hf' => ?_)
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have hu : Y.Q f' = Y.u := Y.Q_u f' (by simpa using hf')
    show j (Y.Q f') ∈ Mf
    rw [hu, show Y.u = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0 from rfl, hvars]; exact memX 0
  have hL : ∀ x, j (Z.Qb x) ∈ Mf := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.adjoinParams_algHom_mem ((j : Ω →ₐ[k] Ω).comp Z.Qb) Mf (fun f f' hff' => ?_) (fun i f' hf' => ?_)
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_Q f f' hff']; exact hQ f
    · show j (Z.Qb f') ∈ Mf
      rw [Z.Qb_b i f' hf', show Z.b i = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i.succ from rfl, hvars]; exact memX _
  refine sup_le ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := AlgHom.mem_fieldRange.1 hx
    exact hL z
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have l := hP.1.2 i ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩ rfl rfl
    have e : P.1 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ = a i := by rw [l]; exact hja i
    rw [← e]; exact memC _

set_option maxHeartbeats 850000 in
theorem isGaussTuple_append_parameter_mul_of_liesOver (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z)
    (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) P) (s : Fin X.e → Ω) (hs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsGenericParameter Z P s) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)).val (Fin.append a fun i => s i * P.2 0) 1 := by
  let F : IntermediateField k Ω := Z.Qb.fieldRange.map (j : Ω →ₐ[k] Ω)
  let x : Fin X.e → Ω := fun i => s i * P.2 0
  have ha : (fun i => j (a i)) = a := funext hja
  have hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) F.val a 1 := by
    rw [← ha]
    exact isGaussTuple_map_of_isometry Z.Qb.fieldRange
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z) j hj
  let G : IntermediateField k Ω := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams F a
  let ev := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.evalThroughPoint P.1 P.2
  have hle : G ≤ IntermediateField.adjoin k (Set.range ev) :=
    adjoinParams_map_le_adjoin_evalThroughPoint j hja P hP
  have hfr := exists_eq_div_of_le_adjoin_range ev G hle
  have hGs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) G.val x 1 :=
    isGaussTuple_of_ring ev.toRingHom G hfr x hs.2.1 (fun q d => hs.2.2 q d)
  have h := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isGaussTuple_append (L := F) (x := a) (y := x) hGa hGs
  have e : (Fin.append (1 : Fin N → ℝ≥0) (1 : Fin X.e → ℝ≥0)) = 1 := by
    funext i
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; rfl
    | right i => rw [Fin.append_right]; rfl
  rwa [e] at h

end
end CompatibleIsometry
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
