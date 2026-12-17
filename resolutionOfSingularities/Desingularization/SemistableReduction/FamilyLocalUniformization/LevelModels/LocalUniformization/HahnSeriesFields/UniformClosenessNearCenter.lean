import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.TransportedPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UniformClosenessNearPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem nnnorm_lt_one_of_norm_lt_one {x : Ω} (h : ‖x‖ < 1) : ‖x‖₊ < 1 := by
  rw [← NNReal.coe_lt_coe, coe_nnnorm]; exact h

theorem nearPointUniformlyClose_of_preservesCenter [CompleteSpace Ω] [IsAlgClosed Ω]
    (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hEps : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hCor : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NearPointExtendsToField k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hEK : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBoundFor p K a FF ℓA) (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallLemmaAcrossValuationsFor p K a FF ℓA)
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hE₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange) (hF₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.UniformlyCloseInHahnField.NearPointUniformlyClose Y := by
  classical
  intro Q' hQ' π hπ1 hπ2
  have hE₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.fieldRange_pointOnAdjoinEmpty]; exact hE₁
  have hF₁' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.fieldRange_pointOnAdjoinEmpty]; exact hF₁
  obtain ⟨A₁, hA₁, hA₁R⟩ := X.C₁.aff
  have hε1 : X.C₁.expNegEps ≤ 1 := (hEps K hEK X.C₁).1
  have hεpos : 0 < X.C₁.expNegEps := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pos_of_lt_pow_four X.θ_lt
  have hθε : X.θ / X.C₁.expNegEps < 1 := by
    rw [div_lt_one hεpos]
    calc X.θ < X.C₁.expNegEps ^ 4 := X.θ_lt
      _ ≤ X.C₁.expNegEps := pow_le_of_le_one zero_le hε1 (by norm_num)
  have hθ₀1 : NNReal.sqrt (X.θ / X.C₁.expNegEps) < 1 := by
    calc _ < NNReal.sqrt 1 := NNReal.sqrt_lt_sqrt.2 hθε
      _ = 1 := NNReal.sqrt_one
  obtain ⟨R₁, hDen, hAbove, huM, hR₁ε⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_chart_fieldRange_pointOnAdjoinEmpty hw hEps Y hY hE₁' hF₁' A₁ hA₁ hA₁R _ hθ₀1
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hE, hJmem, hJmono⟩ :=
    hJ X Y 0 ![] (fun _ => 0) (fun i => Fin.elim0 i) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isGaussTuple_empty _ _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y)
      (fun i => Fin.elim0 i) R₁ hAbove huM (fun i => Fin.elim0 i) A₁ hA₁ hA₁R hDen
  set Jv := Matrix.det (Matrix.of fun i j => d (e j) (τ i) / (ν i : Ω)) with hJv
  have hK : R₁.R ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring R₁ hf
  set P : R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q').restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hK) with hPdef
  have hPn : ∀ f : R₁.R, ‖P f‖ = ‖(f : Ω)‖ := fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.norm_transportedPoint Y Q' hQ' (Subalgebra.inclusion hK f)
  have hPnn : ∀ f : R₁.R, ‖P f‖₊ = ‖(f : Ω)‖₊ := fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.nnnorm_transportedPoint Y Q' hQ' (Subalgebra.inclusion hK f)
  have hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint R₁.R R₁.x P := by
    refine ⟨fun f => ⟨?_, fun h => by rw [hPn]; exact h⟩, fun i f hf => by rw [hPn, hf]⟩
    rw [hPn, ← coe_nnnorm]; exact_mod_cast Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring R₁ f.2
  let J : R₁.R := ⟨Jv, hJmem⟩
  have hPJ : ‖P J‖₊ = ‖Jv‖₊ := hPnn J
  have hPJpos : 0 < ‖P J‖₊ := by rw [hPJ]; exact hεpos.trans_le hE
  have hPJle : ‖P J‖₊ ≤ 1 := by rw [hPJ]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring R₁ hJmem
  have hδ : X.θ < ‖P J‖₊ ^ 2 := by
    calc X.θ < X.C₁.expNegEps ^ 4 := X.θ_lt
      _ ≤ X.C₁.expNegEps ^ 2 := pow_le_pow_of_le_one zero_le hε1 (by norm_num)
      _ ≤ ‖Jv‖₊ ^ 2 := pow_le_pow_left₀ zero_le hE 2
      _ = ‖P J‖₊ ^ 2 := by rw [hPJ]
  have hR : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₁.R → Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f ∈ R₁.R :=
    fun f hf => (hAbove f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hf)).1
  have hmonoC : ∀ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω), (f : Ω) ∈ X.C₁.R → X.C₁.IsMonomial f →
      R₁.IsMonomial (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y f) :=
    fun f hf hm => (hAbove f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hf)).2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X hm)
  have hPG : ∀ (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) (G : R₁.R), (G : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g →
      P G = Q' (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) g) :=
    fun g G hG => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint_eq_of_eq_pointOnAdjoinEmpty Y Q' _ g hG
  have hnear : ∀ (f : X.C₁.R) (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) (g' : R₁.R), (g : Ω) = f →
      (g' : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g → ‖π f - P g'‖ < 1 := by
    intro f g g' hg hg'
    rw [hPG g g' hg']; exact hπ1 f _ ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.coe_inclusion_adjoinParams_empty Y g).trans hg)
  have ht : ∀ i (f : X.C₁.R) (n : X.C₁.R) (g g' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)) (G G' : R₁.R),
      (f : Ω) = X.C₁.coord i → (n : Ω) = X.C₁.logScale i → (g : Ω) = f → (g' : Ω) = n → (G : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g →
      (G' : Ω) = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g' → ‖π f - P G‖₊ ≤ X.θ * ‖P G'‖₊ := by
    intro i f n g g' G G' hf hn hg hg' hG hG'
    have hnm := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.logScale_mem_ring X.C₁ i
    have hnK : X.C₁.logScale i ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hnm
    have hq := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ContinuousDerivations.norm_embedding_of_isMonomial Y ⟨⟨X.C₁.logScale i, hnK⟩, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hnm⟩ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_logScale _ i))
      (IntermediateField.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.adjoinParams_empty_le K Y.u) g') ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.coe_inclusion_adjoinParams_empty Y g').trans (hg'.trans hn))
    have h2 : ‖P G'‖₊ = ‖X.C₁.logScale i‖₊ := by
      rw [hPnn, hG', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_apply, ← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]; exact hq
    rw [hPG g G hG, h2]
    exact hπ2 i f _ hf ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.coe_inclusion_adjoinParams_empty Y g).trans hg)
  let ζ : Fin (0 + 1) → Ω := fun j =>
    if h : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R then P ⟨_, h⟩ else 0
  have hζ : ∀ j (G : R₁.R), (G : Ω) = (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j →
      ‖ζ j - P G‖₊ ≤ X.θ * ‖P G‖₊ := by
    intro j G hG
    have hmem : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R := hG ▸ G.2
    have e' : ζ j = P G := by
      show (if h : (Fin.cons Y.u ![] : Fin (0 + 1) → Ω) j ∈ R₁.R then P ⟨_, h⟩ else 0) = P G
      rw [dif_pos hmem]; exact congrArg P (Subtype.ext hG.symm)
    rw [e', sub_self, nnnorm_zero]; exact zero_le
  obtain ⟨P', hP'1, -, hP'3, hP'4⟩ := hB X Y 0 ![] (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y) R₁ hR e d τ ν hdual hτ hν hτν hmonoC huM
    (fun i => Fin.elim0 i) J rfl P hP π ζ X.θ hnear ht hζ hδ
  set δ' : ℝ≥0 := X.θ / ‖P J‖₊ with hδ'
  have hNear : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IsNear (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₁ P P' δ' := by
    refine ⟨fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.nnnorm_lt_one_of_norm_lt_one (hP'3 f), fun i f n hf hn => ?_⟩
    show ‖P' f - P f‖₊ ≤ δ' * ‖P n‖₊
    rw [hδ', div_mul_eq_mul_div, le_div_iff₀ hPJpos]
    exact hP'4 i f n hf hn
  have hε₁L : R₁.expNegEps ≤ 1 := (hEps _ hE₁' R₁).1
  have hR₁pos : 0 < R₁.expNegEps := lt_of_le_of_lt zero_le hR₁ε
  have hδ'2 : δ' < R₁.expNegEps ^ 2 := by
    calc δ' ≤ X.θ / X.C₁.expNegEps := by
          rw [hδ']; exact div_le_div_of_nonneg_left zero_le hεpos (hE.trans_eq hPJ.symm)
      _ = NNReal.sqrt (X.θ / X.C₁.expNegEps) ^ 2 := (NNReal.sq_sqrt _).symm
      _ < R₁.expNegEps ^ 2 := pow_lt_pow_left₀ hR₁ε zero_le two_ne_zero
  obtain ⟨Q'', hQ''1, hQ''2⟩ := hCor (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange hE₁' R₁ Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q') P P' δ'
    (fun f => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.nnnorm_transportedPoint Y Q' hQ' f)
    (fun f g hfg => congrArg (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q') (Subtype.ext hfg : (⟨(f : Ω), hK f.2⟩ : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) = g)) hNear hδ'2
  have hδ'ε : δ' < R₁.expNegEps := hδ'2.trans_le (pow_le_of_le_one zero_le hε₁L (by norm_num))
  refine ⟨((δ' / R₁.expNegEps : ℝ≥0) : ℝ), ?_, fun f g hg => ?_⟩
  · have : δ' / R₁.expNegEps < 1 := (div_lt_one hR₁pos).2 hδ'ε
    exact_mod_cast this
  · let g₀ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) := ⟨g, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) g.2⟩
    have hg₀ : (g₀ : Ω) = f := hg
    let G : R₁.R := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g₀, hR g₀ (hg₀ ▸ f.2)⟩
    have h1 : P' G = π f := hP'1 f g₀ G hg₀ rfl
    have h2 := hQ''2 ⟨(G : Ω), hK G.2⟩
    rw [show Q'' ⟨(G : Ω), hK G.2⟩ = π f from (hQ''1 G ⟨(G : Ω), hK G.2⟩ rfl).trans h1] at h2
    have h3 : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint Y Q' ⟨(G : Ω), hK G.2⟩ = Q' g := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint.transportedPoint_eq_of_eq_embedding Y Q' _ g (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y g g₀ rfl)
    rw [h3] at h2
    have h4 : ‖π f - Q' g‖₊ ≤ δ' / R₁.expNegEps * ‖Q' g‖₊ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR₁pos]; exact h2
    have h5 : ((‖π f - Q' g‖₊ : ℝ≥0) : ℝ) ≤ ((δ' / R₁.expNegEps * ‖Q' g‖₊ : ℝ≥0) : ℝ) := by
      exact_mod_cast h4
    rw [NNReal.coe_mul, coe_nnnorm, coe_nnnorm] at h5
    exact h5

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.TransportedPoint
