import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.LetterVarNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem firstChart_ring_le_thirdChart_ring (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₃.R := fun _ h => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_secondChart_ring X h)

theorem letterMove_eq_secondExtension_evalPoint (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (hP1 : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a, P.1 f = j f) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁) :
    X.mΘ true s P.1 ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ =
      X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)))
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂))) X.ν₂ * s i) b := by
  have hπ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y X.C₂ j hj
  have hm := (X.mΘ_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) _ hπ).1 true s hs
  have e := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.eq_comp_inclusion_of_apply_eq Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.productChartRing_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) hP1
  have hκ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictToChartRing X.C₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_productChartRing X) ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val) =
      ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) := RingHom.ext fun _ => rfl
  rw [hκ] at hm
  rw [e, ← hm]
  rfl

theorem genericPushLiesOverEtaOne_of_isGaussTuple [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω)
    (hTC : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ExtensionsCompatible (X := X)) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hGs : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) Z.b).val Y.s' 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.GenericPushLiesOverEtaOne Z := by
  intro P s hP hgen
  obtain ⟨j, hj, hja, hP1, hP2⟩ := hP
  set L := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) Z.b
  have htr : Algebra.trdeg k L < Cardinal.aleph0 :=
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.trdeg_adjoinParams_lt_of_trdeg_lt (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.trdeg_finite_of_chart X.C₁) _) _) _
  have hσ : ∀ z : L, ‖((j : Ω →ₐ[k] Ω).comp L.val) z‖ = ‖(z : Ω)‖ := fun z => hj _
  have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isGaussTuple_adjoinParams_of_isGenericParameter hB Z P j hj hja hP1 hP2 s hgen
  obtain ⟨ι, hι, hιL, hιs⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.exists_isometry_extending_isGaussTuple hB htr _ hσ Y.s' (fun i => s i * P.2 0) hGs hx'
  have hKL : K ≤ L := le_trans (le_trans (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) le_sup_left) le_sup_left
  have haL : ∀ i, a i ∈ L := fun i => (le_trans (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) le_sup_left)
    ((le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩))
  have huL : Y.u ∈ L := (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u] ≤ L)
    ((le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩))
  have hbL : ∀ i, Z.b i ∈ L := fun i => (le_sup_right : _ ≤ L) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hvL : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ L := fun i => by
    rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact huL
    · exact hbL l
  have hιz : ∀ z ∈ L, ι z = j z := fun z hz => hιL ⟨z, hz⟩
  have hP0 : P.2 0 = j Y.u := by rw [hP2, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]
  have hu0 : j Y.u ≠ 0 := by
    intro h; have := congrArg j.symm h; simp only [AlgEquiv.symm_apply_apply, map_zero] at this
    have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y; rw [this, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hs := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_closedBallSubgroup_of_isGenericParameter Z P s hgen
  refine ⟨ι, hι, fun i => by rw [hιz _ (haL i)]; exact hja i, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
    let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    let b₃ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₃ := ⟨⟨f, hK⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_thirdChart_ring X hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true s P.1 f₀ = ι f₁
    rw [e₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.letterMove_eq_secondExtension_evalPoint hB Z P j hj hP1 s hs b]
    let f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨f, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hT4 := Y.Q_eq b₃ f' rfl
    have hC := hTC hB inferInstance inferInstance inferInstance (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄)) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isAdmissiblePoint_restrictPoint_span_norm_lt_one X.C₄)
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) (fun b b' hbb => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [hbb])
      (fun i => Y.s' i / Y.u) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_letterVar_div_distinguishedVar_le_radius Y) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.norm_fourthScale_mul_letterVar_div_le_one Y) b b₃ rfl
    have hC' : X.T₄ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)) b₃ =
        X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) b :=
      hC.symm
    rw [hQb, hT4, hC']
    have hιr : X.T₂ true (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂))
        fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Y.s' i / Y.u))) b =
        ι (X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) b) :=
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondExtension_comp_isometry X true ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) hι _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isAdmissiblePoint_evalPoint_restrictPoint X.C₂ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_secondScale_mul_letterVar_div_le_one Y)) b
    rw [← hιr, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.comp_evalPoint]
    have hρ : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) =
        ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂)) :=
      RingHom.ext fun r => hιz _ (hKL (r : K).2)
    have ht : (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) =
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂))) X.ν₂ * s i := by
      funext i
      show ι (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ * (Y.s' i / Y.u)) = j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂) * s i
      have e1 : ι ((X.ν₂ : K) : Ω) = j ((X.ν₂ : K) : Ω) := hιz _ (hKL (X.ν₂ : K).2)
      have e2 : ι Y.u = j Y.u := hιz _ huL
      rw [show Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.restrictPoint K.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₂) X.ν₂ = ((X.ν₂ : K) : Ω) from rfl, map_mul, map_div₀, e1, hιs, e2, hP0]
      field_simp
    rw [hρ, ht]
  · intro i f₀ f₁ hf₀ hf₁
    have hL : P.1 ∈ X.Lev 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTower_level_subset_of_le X (by omega) (_root_.Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_centredIsometryLevel_of_isConjugateOfIdentity hB Z P ⟨j, hj, hja, hP1, hP2⟩).1
    show X.mΘ true s P.1 f₀ = ι f₁
    rw [(X.map_apply_eq_of_eq_param P.1 hL i f₀ hf₀).1 true s hs, hP1, hf₀, hf₁, hιz _ (haL i)]
  · intro i f hf
    show ι f = P.2 i
    rw [hf, hιz _ (hvL i), hP2]
