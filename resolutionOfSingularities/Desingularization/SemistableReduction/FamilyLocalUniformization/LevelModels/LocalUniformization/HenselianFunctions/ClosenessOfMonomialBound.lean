import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.BasePointHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem isClose_of_norm_sub_le_monomialBound [IsAlgClosed Ω] (hw : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω)))
    (hEps : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.ExpNegEpsBoundedMonotoneTendsToOne k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (hCor : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NearPointExtendsToField k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.JacobianBoundFor p K a FF ℓA) (hBQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallLemmaAcrossValuationsFor p K a FF ℓA)
    (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hE₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange) (hF₁ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange)
    (Q₂ Q₃ : Y.Q.fieldRange →ₐ[k] Ω) (h₂ : ∀ z, ‖Q₂ z‖ = ‖(z : Ω)‖)
    (hu₂ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₂ z = Y.u)
    (hu₃ : ∀ z : Y.Q.fieldRange, (z : Ω) = Y.u → Q₃ z = Y.u)
    (hlt : ∀ x : K, (x : Ω) ∈ X.C₁.R → ‖Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) - Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x)‖ < 1)
    (hco : ∀ i (x ν : K), (x : Ω) = X.C₁.coord i → (ν : Ω) = X.C₁.logScale i →
      ‖Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) - Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x)‖ ≤ X.θ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsClose Q₂ Q₃ := by
  classical
  have hLK : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange = Y.Q.fieldRange := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.fieldRange_pointOnAdjoinEmpty Y
  have hE : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.HasMonomialLocalUniformization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange := by rw [hLK]; exact hE₁
  have hF : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsFull (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange := by rw [hLK]; exact hF₁
  let incL : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange →ₐ[k] Y.Q.fieldRange := IntermediateField.inclusion hLK.le
  have hincl : ∀ (z : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange) (x : K), (z : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x → incL z = Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x := fun z x h =>
    Subtype.ext (by rw [IntermediateField.coe_inclusion]; exact h)
  obtain ⟨B₁, hA₁, hA₁R⟩ := X.C₁.aff
  obtain ⟨R₀, hR₀den, hR₀ab, hR₀u, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_chart_fieldRange_pointOnAdjoinEmpty hw hEps Y hY hE hF B₁ hA₁ hA₁R 0 zero_lt_one
  obtain ⟨e0, d0, τ0, ν0, -, -, -, -, hdet0, hdetR0, -⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isGaussTuple_empty _ _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y) (fun i => Fin.elim0 i) R₀ hR₀ab hR₀u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₀den
  have he1 : X.C₁.expNegEps ≤ 1 := hdet0.trans (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring R₀ hdetR0)
  have he1p : 0 < X.C₁.expNegEps := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pos_of_lt_pow_four X.θ_lt
  set e₁ := X.C₁.expNegEps with he₁def
  have hθe : X.θ / e₁ < 1 := by
    rw [div_lt_one he1p]
    calc X.θ < e₁ ^ 4 := X.θ_lt
      _ ≤ e₁ ^ 1 := pow_le_pow_of_le_one (by positivity) he1 (by norm_num)
      _ = e₁ := pow_one _
  set θ₀ := NNReal.sqrt (X.θ / e₁) with hθ₀def
  have hθ₀ : θ₀ < 1 := by
    rw [hθ₀def, ← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.2 hθe
  obtain ⟨R₁, hR₁den, hR₁ab, hR₁u, hR₁e⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_chart_fieldRange_pointOnAdjoinEmpty hw hEps Y hY hE hF B₁ hA₁ hA₁R θ₀ hθ₀
  obtain ⟨e, d, τ, ν, hdual, hτ, hν, hτν, hdet, hdetR, hdetM⟩ := hJ X Y 0 ![] ![] (fun i => Fin.elim0 i)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.isGaussTuple_empty _ _) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y) (fun i => Fin.elim0 i) R₁ hR₁ab hR₁u (fun i => Fin.elim0 i)
    B₁ hA₁ hA₁R hR₁den
  have hR₁L : R₁.R ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring R₁ hf
  let P : R₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := ((Q₂.comp incL).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hR₁L)
  have hPn : ∀ f : R₁.R, ‖P f‖ = ‖(f : Ω)‖ := fun f => h₂ _
  have hPapp : ∀ (g' : R₁.R) (x : K), (g' : Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x → P g' = Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y x) := fun g' x h =>
    congrArg Q₂ (hincl _ x h)
  have hPt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint R₁.R R₁.x P := by
    refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
    · rw [hPn]; exact_mod_cast Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring R₁ f.2
    · rw [hPn]; exact h
    · rw [hPn, hf]
  have hC₁K : X.C₁.R ≤ K.toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ hf
  let π : X.C₁.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω :=
    ((Q₃.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointHom Y)).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion hC₁K)
  have hπ : ∀ f : X.C₁.R, π f = Q₃ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ f.2⟩) := fun f => rfl
  have hQg : ∀ (f : X.C₁.R) (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω)), (g : Ω) = f →
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ f.2⟩ := fun f g hg =>
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ f.2⟩) g hg.symm
  let J : R₁.R := ⟨_, hdetR⟩
  have hPJ : e₁ ≤ ‖P J‖₊ := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact hdet
  have hPJ1 : ‖P J‖₊ ≤ 1 := by
    have : ‖P J‖₊ = ‖(J : Ω)‖₊ := Subtype.ext (hPn J)
    rw [this]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.nnnorm_le_one_of_mem_chart_ring R₁ hdetR
  obtain ⟨P', hP'π, hP'ζ, hP'1, hP'co⟩ := hBQ X Y 0 ![] (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y) R₁
    (fun f hf => (hR₁ab f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hf)).1) e d τ ν hdual hτ hν hτν
    (fun f hf hm => (hR₁ab f (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hf)).2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_thirdChart_of_isMonomial_firstChart X hm)) hR₁u (fun i => Fin.elim0 i) J rfl P hPt π
    ![Y.u] X.θ
    (fun f g g' hg hg' => by
      rw [hπ, hPapp g' _ (hg'.trans (hQg f g hg))]; exact hlt _ f.2)
    (fun i f n g g' G G' hf hn hg hg' hG hG' => by
      rw [hπ, hPapp G _ (hG.trans (hQg f g hg)), hPapp G' _ (hG'.trans (hQg n g' hg'))]
      have h1 := hco i ⟨f, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ f.2⟩ ⟨n, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ n.2⟩ hf hn
      have h2 : ‖Q₂ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.basePointValue Y ⟨n, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ n.2⟩)‖ = ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨n, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₁ n.2⟩‖ := h₂ _
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h2]; exact h1)
    (fun j G hG => by
      fin_cases j
      have hG' : (G : Ω) = Y.u := hG
      have : P G = Y.u := hu₂ _ hG'
      simp [this])
    (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.lt_sq_of_lt_pow_four X.θ_lt hPJ hPJ1)
  have hPJpos : 0 < ‖P J‖₊ := lt_of_lt_of_le he1p hPJ
  set δ' : ℝ≥0 := X.θ / ‖P J‖₊ with hδ'def
  have hNear : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IsNear (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) R₁ P P' δ' := by
    refine ⟨fun f => ?_, fun i f n hf hn => ?_⟩
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, ← NNReal.coe_lt_coe, coe_nnnorm]; exact hP'1 f
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm]
      have := hP'co i f n hf hn
      rw [hδ'def, div_mul_eq_mul_div, le_div_iff₀ hPJpos]; exact this
  have hδe : δ' ≤ X.θ / e₁ := div_le_div_of_nonneg_left (by positivity) he1p hPJ
  have hδ' : δ' < R₁.expNegEps ^ 2 := by
    calc δ' ≤ X.θ / e₁ := hδe
      _ = θ₀ ^ 2 := by rw [hθ₀def, NNReal.sq_sqrt]
      _ < R₁.expNegEps ^ 2 := pow_lt_pow_left₀ hR₁e (by positivity) two_ne_zero
  have hiso : ∀ f : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((Q₂.comp incL) f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (f : Ω) := fun f => by
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply]
    exact NNReal.eq (by rw [coe_nnnorm, coe_nnnorm, h₂, IntermediateField.coe_inclusion])
  obtain ⟨Q', hQ'P', hQ'b⟩ := hCor (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange hE R₁ Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Q₂.comp incL) P P' δ' hiso
    (fun f g h => congrArg (Q₂.comp incL) (Subtype.ext h : Subalgebra.inclusion hR₁L f = g)) hNear hδ'
  have hKL : ∀ x ∈ K, x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) := fun x hx =>
    (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hx)
  have hag : Q' = Q₃.comp incL := by
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.algHom_ext_of_eq_on_affineModel_of_eq_on_gaussVariable hw Y hY B₁ hA₁ hA₁R Q' (Q₃.comp incL) (fun z x hx hz => ?_) (fun z hz => ?_)
    · have hxR : (x : Ω) ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]; exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      let g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) := ⟨(x : Ω), hKL x x.2⟩
      have hgQ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y g = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y x :=
        Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y (IntermediateField.inclusion le_sup_left x) g (by rw [IntermediateField.coe_inclusion])
      have hzR : (z : Ω) ∈ R₁.R := by rw [hz, ← hgQ]; exact (hR₁ab g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.firstChart_ring_le_thirdChart_ring X hxR)).1
      have h1 := hQ'P' ⟨z, hzR⟩ z rfl
      have h2 := hP'π ⟨x, hxR⟩ g ⟨z, hzR⟩ rfl (hz.trans hgQ.symm)
      replace h1 : Q' z = P' ⟨z, hzR⟩ := h1
      rw [h1, h2, hπ]
      rw [AlgHom.comp_apply, hincl z x hz]
    · have huA : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      have huL : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (![] : Fin 0 → Ω) := (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ _) huA
      have huB : Y.u ∈ B₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (insert Y.u (range (![] : Fin 0 → Ω))) :=
        (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) _ ≤ _) (Algebra.subset_adjoin (Set.mem_insert _ _))
      have hzR : (z : Ω) ∈ R₁.R := by
        rw [hz]
        have : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y ⟨Y.u, huL⟩ = Y.u := by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty_eq_embedding Y ⟨Y.u, huA⟩ _ rfl, Y.Q_u ⟨Y.u, huA⟩ rfl]
        have hm : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y ⟨Y.u, huL⟩ ∈ R₁.R := hR₁den.1 ⟨⟨Y.u, huL⟩, huB, rfl⟩
        rw [this] at hm; exact hm
      have h1 := hQ'P' ⟨z, hzR⟩ z rfl
      have h2 := hP'ζ 0 ⟨z, hzR⟩ (by show (z : Ω) = _; rw [Fin.cons_zero]; exact hz)
      replace h1 : Q' z = P' ⟨z, hzR⟩ := h1
      rw [h1, h2]
      rw [AlgHom.comp_apply, hu₃ (incL z) (by rw [IntermediateField.coe_inclusion]; exact hz)]; rfl
  have heR1 : R₁.expNegEps ≤ 1 := (hEps _ hE R₁).1
  have heRp : 0 < R₁.expNegEps := lt_of_le_of_lt (by positivity) hR₁e
  have hlt1 : δ' / R₁.expNegEps < 1 := by
    rw [div_lt_one heRp]
    calc δ' < R₁.expNegEps ^ 2 := hδ'
      _ ≤ R₁.expNegEps ^ 1 := pow_le_pow_of_le_one (by positivity) heR1 (by norm_num)
      _ = R₁.expNegEps := pow_one _
  refine ⟨((δ' / R₁.expNegEps : ℝ≥0) : ℝ), by exact_mod_cast hlt1, fun f => ?_⟩
  have hfL : (f : Ω) ∈ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.pointOnAdjoinEmpty Y).fieldRange := by rw [hLK]; exact f.2
  have hb := hQ'b ⟨f, hfL⟩
  rw [hag] at hb
  have e2 : incL ⟨f, hfL⟩ = f := Subtype.ext (by rw [IntermediateField.coe_inclusion])
  rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.normValuation_eq_nnnorm, AlgHom.comp_apply, AlgHom.comp_apply, e2] at hb
  have : ‖Q₃ f - Q₂ f‖₊ ≤ δ' / R₁.expNegEps * ‖Q₂ f‖₊ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ heRp]; exact hb
  exact_mod_cast this

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
