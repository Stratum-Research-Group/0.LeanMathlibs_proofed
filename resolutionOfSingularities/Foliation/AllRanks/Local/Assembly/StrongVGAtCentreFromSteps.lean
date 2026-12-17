import Foliation.Statement.RationalCharts

universe u

namespace Foliation.AllRanks.Local.Assembly

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

theorem chartRootPowers_mem_K {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
    {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValidWithoutGoodOrDensity n ρ) {C : RationalChart D} (hR : C.IsOfRationalType) (i : Fin (C.r + D.numBoundary)) :
    C.kummerRadicands i ∈ D.K := by
  obtain ⟨-, hA, -, -, ⟨hm, -⟩⟩ := hR
  obtain ⟨hx, -, hxp, heps, -, -, -, -, -, hsg⟩ := hA
  have hOK : ∀ z ∈ D.localRing, z ∈ D.K := by
    intro z hz
    refine (Algebra.adjoin_le (S := D.K.toSubalgebra) ?_) hz
    rintro _ ⟨a, b, -, rfl⟩
    exact D.K.div_mem (hV.A_subset_K a.2) (hV.A_subset_K b.2)
  obtain ⟨-, hG, hn, -⟩ := hV.isWeakKummerData
  have hxpK : ∀ j, ((C.monomialParam j : C.R) : E) ^ C.chartRootOrder ∈ D.K := fun j => by
    rw [hxp j]; exact prod_mem fun l _ => zpow_mem (hx l).1 _
  have hxp0 : ∀ j, ((C.monomialParam j : C.R) : E) ≠ 0 := fun j h => heps j (by
    have : C.monomialParam j = 0 := Subtype.ext h
    rw [this, map_zero])
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [RationalChart.kummerRadicands, Fin.append_left]
    exact hxpK i
  · simp only [RationalChart.kummerRadicands, Fin.append_right]
    have hmon0 : C.laurentMonomial (C.boundaryExponent i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hxp0 j)
    have hs : ((C.boundaryParam i : C.R) : E) = D.n i / C.laurentMonomial (C.boundaryExponent i) := by rw [hsg i, mul_div_cancel_right₀ _ hmon0]
    have hden : C.laurentMonomial (C.boundaryExponent i) ^ C.chartRootOrder ∈ D.K := by
      unfold RationalChart.laurentMonomial
      rw [← Finset.prod_pow]
      refine prod_mem fun j _ => ?_
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      exact zpow_mem (hxpK j) _
    rw [hs, div_pow]
    refine D.K.div_mem ?_ hden
    obtain ⟨q, hq⟩ := hm
    rw [hq, pow_mul, hn i]
    exact pow_mem (hOK _ (hG i)) _

def EnlargedListsAtCentre (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValid n ρ →
  ∀ (s : ℕ) (AX : Fin s → Subalgebra k D.K), Statement.CompleteModels.IsCompleteModel k AX → Statement.CompleteModels.IsSmoothModel k AX →
  ∀ π : IdealSheaf k D.K, IsCoherentIdeal (spaceOfAffineCharts AX) π →
  ∀ (W : Model k D.K) (β : IdealSheaf k D.K) (hF : Statement.RationalCharts.IsFrame (spaceOfAffineCharts AX) π W β) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K),
    w ∈ (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).normalizedTubePoints → IsLinkedToModel D W AK w →
  ∀ fπ : D.K, fπ ∈ AK → (∀ R ∈ spec AK, pullback (spaceOfAffineCharts AX) π R = spanIn R {fπ}) →
    IsStronglyVeryGood D.K D.F D.localRing D.G D.n D.rootOrder (fπ : E) →
  ∃ (Mon' : Finset D.A) (Pos' : Finset ℝ) (Div' : Finset D.A), D.monomials ⊆ Mon' ∧ D.positiveValues ⊆ Pos' ∧ D.divisorEquations ⊆ Div' ∧
    (D.withLists Mon' Pos' Div').IsValid n ρ ∧ (D.withLists Mon' Pos' Div').StandingConventions ∧
    ∀ C : RationalChart (D.withLists Mon' Pos' Div'), C.IsOfRationalType →
      C.FrameIdealInMonomialIdeal W β w ∧
      (ChartConclusions (D.withLists Mon' Pos' Div') C W AK w (fun W₁ => (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).IsModel W₁) →
        ∀ W₁ : Model k D.K, (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).IsModel W₁ → ∀ y₁ ∈ W₁, w.HasCenter y₁ →
          ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) →
          ∃ fπ₁ ∈ y₁, pullback (spaceOfAffineCharts AX) π y₁ = spanIn y₁ {fπ₁} ∧ ∃ a : Fin (C.r + D.numBoundary) → ℕ, (∀ i, 0 < a i) ∧
            ∀ M : Ideal (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder), M.IsMaximal →
              ∃ v ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M, v⁻¹ ∈ Statement.RationalCharts.localizationAt (kummerNormalization D.K (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M ∧
                (fπ₁ : E) = v * ∏ i, C.kummerRoots i ^ a i)

def GoodAtNormalisationOfCentre (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType → C.IsFreeStronglyGood →
  ∀ (W : Model k D.K) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K) (IsBlow : Model k D.K → Prop),
    ChartConclusions D C W AK w IsBlow →
  ∀ y₁ : Subalgebra k D.K, w.HasCenter y₁ → ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) →
    IsFreeStronglyGoodAfterKummer D.K D.F (Statement.mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder

theorem strongVGAtCentre_of_steps {n ρ : ℕ} (hP1 : Statement.ChartConclusionsHoldWithFrame.{u} n ρ) (hL : EnlargedListsAtCentre.{u} n ρ) (hG : GoodAtNormalisationOfCentre.{u} n ρ) :
    RelativeUniformizationOfRationalCharts.{u} n ρ := by
  intro hRL k Ω E _ _ _ _ _ _ _ D hD s AX hc hs π hπ W β hF AK w hw hLink fπ hfπ hpull hVG
  obtain ⟨Mon', Pos', Div', h1, h2, h3, hV', hC', hLC⟩ :=
    hL k Ω E D hD s AX hc hs π hπ W β hF AK w hw hLink fπ hfπ hpull hVG
  obtain ⟨C, hR, hGG⟩ := hRL k Ω E (D.withLists Mon' Pos' Div') hV' hC'
  obtain ⟨hβ, hv3⟩ := hLC C hR
  have hG1 := chartRootPowers_mem_K hV'.1.toIsValidWithoutGoodOrDensity hR
  have hLink' : IsLinkedToModel (D.withLists Mon' Pos' Div') W AK w := hLink
  have hP := hP1 k Ω E (D.withLists Mon' Pos' Div') hV'.1.toIsValidWithoutGoodOrDensity hC' C hR s AX hc hs π hπ W β hF AK w hw
    hLink' hβ
  obtain ⟨W₁, hW₁, y₁, hy₁, hcy, hS, JA, -, -, -, hnote⟩ := hP.blowup
  obtain ⟨-, -, -, -, hwd⟩ := hP.Sn_isWeakKummerData y₁ hcy hS
  have hgg := hG k Ω E (D.withLists Mon' Pos' Div') hV' hC' C hR hGG W AK w _ hP y₁ hcy hS
  obtain ⟨fπ₁, hfπ₁, hpull₁, a, ha, hu⟩ := hv3 hP W₁ hW₁ y₁ hy₁ hcy hS
  exact ⟨W₁, hW₁, Mon', Pos', Div', h1, h2, h3, hV', hC', C, hR, hGG, y₁, hy₁, hcy, hS, hG1,
    ⟨fπ₁, hfπ₁, hpull₁, ⟨hwd, hgg⟩, a, ha, hu⟩, hβ, hnote⟩

theorem strongVGAtCentre_all_of_given (hRL : Statement.RationalChartsExistAllDims.{u}) (hP2 : ∀ n ρ : ℕ, RelativeUniformizationOfRationalCharts.{u} n ρ) : RelativeUniformization.{u} :=
  fun n ρ => hP2 n ρ (hRL n ρ)

theorem strongVGAtCentre_all_of_steps (hRL : Statement.RationalChartsExistAllDims.{u}) (hP1 : ∀ n ρ : ℕ, Statement.ChartConclusionsHoldWithFrame.{u} n ρ) (hL : ∀ n ρ : ℕ, EnlargedListsAtCentre.{u} n ρ)
    (hG : ∀ n ρ : ℕ, GoodAtNormalisationOfCentre.{u} n ρ) : RelativeUniformization.{u} :=
  strongVGAtCentre_all_of_given hRL fun n ρ => strongVGAtCentre_of_steps (hP1 n ρ) (hL n ρ) (hG n ρ)

end Foliation.AllRanks.Local.Assembly
