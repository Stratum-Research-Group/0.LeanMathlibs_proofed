import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

structure IsGoodIdeal (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop where
  idl : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y J
  pow : ContainsUniformizerPow L Y J
  sst : IsStrictlyStable A L Y J

def IsGoodIdealClosedUnderOps (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y (levelModel A L 𝔰) → ∀ I J, IsGoodIdeal A L Y I → IsGoodIdeal A L Y J →
    IsGoodIdeal A L Y (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul I J) ∧ IsGoodIdeal A L Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd I J) ∧ ∀ n, IsGoodIdeal A L Y (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow I n)

def ClosureIsGoodIdeal (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → IsGoodIdeal A L Y (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ)

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

noncomputable def dilatationSumIdeal (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e Lc : ℕ) (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  hs.foldr (fun h acc => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul h.1 (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow J0 (Lc - 4 * e * h.2))) acc)
    (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow J0 (Lc - 2 * e)) I) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow J0 Lc))

noncomputable def dilatationIdeal (J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (e : ℕ) (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul J0 (dilatationSumIdeal J0 I e (4 * e * (hs.map Prod.snd).foldr max 0) hs)

def dilatationBaseIdeal {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K')
    (π' a : Desingularization.LogRegularModels.IdealSheaf kk K') (s d : ℕ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField :=
  preimageIdeal Y ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal π' s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d)))
end

theorem goodIdeal_dilatationIdeal_of_goodIdeal (hO : IsGoodIdealClosedUnderOps g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
    (hok : IsAdmissibleLevel A L) (hm : DefinesLevelModel A L 𝔰) (hY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y (levelModel A L 𝔰)) {J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (h0 : IsGoodIdeal A L Y J0) (hI : IsGoodIdeal A L Y I)
    (e : ℕ) (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) (hh : ∀ h ∈ hs, IsGoodIdeal A L Y h.1) : IsGoodIdeal A L Y (dilatationIdeal J0 I e hs) := by
  have ops := hO A L 𝔰 Y hok hm hY
  have key : ∀ (Lc : ℕ) (l : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)), (∀ h ∈ l, IsGoodIdeal A L Y h.1) → IsGoodIdeal A L Y (dilatationSumIdeal J0 I e Lc l) := by
    intro Lc l
    induction l with
    | nil =>
      intro _
      exact (ops _ _ (ops _ _ ((ops J0 J0 h0 h0).2.2 _) hI).1 ((ops J0 J0 h0 h0).2.2 _)).2.1
    | cons h t ih =>
      intro hl
      exact (ops _ _ (ops _ _ (hl h (List.mem_cons_self ..)) ((ops J0 J0 h0 h0).2.2 _)).1
        (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))).2.1
  exact (ops _ _ h0 (key _ hs hh)).1

def PreimageIntegralClosureGood [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (J' : Desingularization.LogRegularModels.IdealSheaf kk K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → c'.IsStable F'.X J' →
    IsGoodIdeal A L Y (preimageIdeal Y ρ (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal J'))

def StableBoundaryPowMulIntegralClosure (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (T : Desingularization.SemistableReduction.Cubes.LocalizedFrame kk) (a : Desingularization.LogRegularModels.IdealSheaf kk T.K) (s d : ℕ), T.IsStable a →
    T.IsStable (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal T.F.π s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d))

def ExistsLogGoodDilatation [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → ∃ (xs : List (L.FormField × ℕ)) (𝒬 : List L.FormField), (∀ x ∈ xs, x.1 ∈ monomialsAtPoint L ξ) ∧ (∀ x ∈ 𝒬, x ∈ monomialsAtPoint L ξ) ∧
    ∀ (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X) (a : Desingularization.LogRegularModels.IdealSheaf kk K'),
      IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' → c'.IsStable F'.X a →
      (∀ T ∈ Desingularization.LogRegularModels.normalizedBlowup F'.X a, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F'.X F'.π) T ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback F'.X (deltaProdIdeal Y ρ 𝒬)) T) →
      ∃ s d e₀ : ℕ, ∀ e ≥ e₀,
        (∀ R ∈ Y, (1 : L.FormField) ∈ φ R → (1 : L.FormField) ∈ dilatationIdeal (dilatationBaseIdeal Y ρ F'.π a s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) e (xs.map fun x => (monomialMultipleIdeal L ξ x.1, x.2)) R) ∧
        ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y (dilatationIdeal (dilatationBaseIdeal Y ρ F'.π a s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) e (xs.map fun x => (monomialMultipleIdeal L ξ x.1, x.2))), R' ≤ ξ →
          IsLogChartPoint L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup Y (dilatationIdeal (dilatationBaseIdeal Y ρ F'.π a s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) e (xs.map fun x => (monomialMultipleIdeal L ξ x.1, x.2)))) R'

def DilatationIdealMonomial [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (a : Desingularization.LogRegularModels.IdealSheaf kk K') (xs : List (L.FormField × ℕ)) (s d e : ℕ), VerticalSetting A L 𝔰 G Y ξ φ → PrincipalStableEnlargement A L Y φ σ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' →
    c'.IsStable F'.X a → (∀ x ∈ xs, x.1 ∈ monomialsAtPoint L ξ) →
    (∀ R' ∈ F'.X, residueIdeal Y ρ σ R' ⊆ F'.π R' → Desingularization.LogRegularModels.IsMonomialIdeal F'.π (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) R') →
    ∀ R ∈ Y, IsLogChartPoint L Y R → σ R ⊆ φ R → IsMonomialAt L (dilatationIdeal (dilatationBaseIdeal Y ρ F'.π a s d) (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ) e (xs.map fun x => (monomialMultipleIdeal L ξ x.1, x.2))) R

theorem verticalDilatation_of_monomial [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hO : IsGoodIdealClosedUnderOps g) (hC : ClosureIsGoodIdeal g) (hH : MonomialIdealsCoherentStable g) (hR : PreimageIntegralClosureGood g) (hBoundaryPowMulIntegralClosure : StableBoundaryPowMulIntegralClosure kk) (h0 : ExistsLogGoodDilatation g)
    (hM : DilatationIdealMonomial g) : VerticalDilatation g := by
  intro A L 𝔰 G Y ξ φ σ h hσ
  obtain ⟨xs, 𝒬, hxs, h𝒬, hD⟩ := h0 A L 𝔰 G Y ξ φ h
  refine ⟨𝒬, h𝒬, ?_⟩
  intro K' _ _ ρ F' c' a hρ hres pp ha hsnc hmono
  obtain ⟨s, d, e₀, he⟩ := hD K' ρ F' c' a hρ hres pp ha hsnc
  have hst : c'.IsStable F'.X (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal F'.π s) (Desingularization.SemistableReduction.BallPresentations.powIdeal (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal a) d)) :=
    hBoundaryPowMulIntegralClosure ⟨K', A.j, F', c', pp⟩ a s d ha
  have hJ0 : IsGoodIdeal A L Y (dilatationBaseIdeal Y ρ F'.π a s d) := hR A L 𝔰 G Y ξ φ K' ρ F' c' _ h hρ hres hst
  have hgd := goodIdeal_dilatationIdeal_of_goodIdeal hO h.ok h.mod h.op hJ0 (hC A L 𝔰 G Y ξ φ h) e₀ (xs.map fun x => (monomialMultipleIdeal L ξ x.1, x.2)) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a1, a2, a3, -, -⟩ := hH A L 𝔰 G Y ξ φ h x.1 (hxs x hx)
    exact ⟨a1, a2, a3⟩)
  exact ⟨_, ⟨hgd.idl, hgd.sst, hgd.pow, (he e₀ le_rfl).1, (he e₀ le_rfl).2,
    hM A L 𝔰 G Y ξ φ σ K' ρ F' c' a xs s d e₀ h hσ hρ hres ha hxs hmono⟩⟩

end Desingularization.SemistableReduction.LevelIdeals
