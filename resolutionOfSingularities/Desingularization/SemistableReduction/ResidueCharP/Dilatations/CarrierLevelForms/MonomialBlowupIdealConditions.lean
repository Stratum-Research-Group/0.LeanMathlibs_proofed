import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationContext
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {X : DilatationContext g} (D : MonomialData X.L) (h : X.L.FormField → X.L.FormField)

def hPlus (k : Fin D.l) : X.L.FormField := h (D.generatorMonomial k) * X.L.uniformizerForm ^ (-(D.constantCoeff k)).toNat * ∏ k', h (D.generatorMonomial k') ^ (-(D.coefMatrix k k')).toNat

def hMinus (k : Fin D.l) : X.L.FormField := X.L.uniformizerForm ^ (D.constantCoeff k).toNat * ∏ k', h (D.generatorMonomial k') ^ (D.coefMatrix k k').toNat

def hPlusIdeal (R : Subalgebra X.L.valuation.integer X.L.FormField) (k : Fin D.l) : Submodule R X.L.FormField :=
  Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) * Submodule.span R {X.L.uniformizerForm ^ (-(D.constantCoeff k)).toNat} * ∏ k', Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k') R) ^ (-(D.coefMatrix k k')).toNat

def hMinusIdeal (R : Subalgebra X.L.valuation.integer X.L.FormField) (k : Fin D.l) : Submodule R X.L.FormField :=
  Submodule.span R {X.L.uniformizerForm ^ (D.constantCoeff k).toNat} * ∏ k', Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k') R) ^ (D.coefMatrix k k').toNat

def MonomialResiduesBounded {P : LocalData X} (co : LogCoordChoice P) (M : ℕ) : Prop :=
  ∀ k, ∀ H, (H = hPlus D h k ∨ H = hMinus D h k) → ∃ ν : Fin co.C.r → ℕ, (∀ i, ν i ≤ M) ∧ ∃ ū : X.K', Desingularization.LogRegularModels.IsUnitIn P.residueImage ū ∧
    X.IsLiftOf (H / h (D.monomial (D.dominatingGenerator k))) (ū * ∏ i, (co.C.e i : X.K') ^ ν i)
end

def ArtinReesHIdealProducts [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, 1 ≤ s → ∃ c : ℕ, ∀ k, ∀ R ∈ X.Y, R ≤ X.ξ → ∀ a ∈ X.baseIdeal s d R,
    ∀ f ∈ monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R,
      a ^ c * f ∈ hPlusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R) ∧
      a ^ c * f ∈ hMinusIdeal D R k ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) * Submodule.span R (monomialMultipleIdeal X.L X.ξ (D.monomial (D.dominatingGenerator k)) R)

def BoundedDivisibilityOrder (kk : Type u) [Field kk] : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra kk K'] (W : Desingularization.LogRegularModels.Model kk K'), Desingularization.LogRegularModels.IsNormalVariety W → ∀ z : K', z ≠ 0 → ∃ M : ℕ, ∀ T ∈ W, ∀ e ∈ Desingularization.LogRegularModels.nonUnits T, e ≠ 0 →
    ∀ n : ℕ, z / e ^ n ∈ T → n ≤ M

def ExistsBoundedMonomialResidues [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ s d : ℕ, 1 ≤ s → ∃ M : ℕ, ∀ P : LocalData X, P.s = s → P.d = d →
    P.IsAdapted D.monomialLevelList → ∀ (M₁ : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField), MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf 0 co h → MonomialResiduesBounded D h co M

def ExistsMonomialExponentsOfGenerators [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ (P : LocalData X) (M : ℕ), P.IsAdapted D.monomialLevelList → M ≤ P.e →
    ∀ (M₁ : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField), MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → MonomialResiduesBounded D h co M → ∃ ν, MonomialUnitData D co h M ν

theorem PrincipalGeneratorData.mono {X : DilatationContext g} {P : LocalData X} {𝒬 : List X.L.FormField} {Hf : Set X.L.FormField} {M M' : ℕ} {co : LogCoordChoice P} {h : X.L.FormField → X.L.FormField} (c : PrincipalGeneratorData 𝒬 Hf M co h) (hM : M' ≤ M) :
    PrincipalGeneratorData 𝒬 Hf M' co h :=
  ⟨c.mem, c.unit, c.gen, fun x hx H hH ν hν => c.mon x hx H hH ν fun i => (hν i).trans hM⟩

theorem monomialGenerators_of_boundedResidues_of_exponents [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hM : ExistsBoundedMonomialResidues g) (hA : ExistsMonomialExponentsOfGenerators g) : ExistsMonomialUnitData g := by
  intro X D hD hX Hf hHf s d hs
  obtain ⟨M, hM⟩ := hM X D hD hX Hf hHf s d hs
  refine ⟨M, M, M, fun P h1 h2 he hP M₁ co h c1 c2 => ?_⟩
  exact hA X D hD hX Hf hHf P M hP he M₁ co h c1 c2 (hM P h1 h2 hP M₁ co h c1 (c2.mono (Nat.zero_le _)))

def NonUnitIdealKilledAt (X : DilatationContext g) (D : MonomialData X.L) (c : ℕ) (R : Subalgebra X.L.valuation.integer X.L.FormField) (a : X.L.FormField) : Prop :=
  ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R, a ^ c * f ∈ Submodule.span R (⋃ k, monomialMultipleIdeal X.L X.ξ (D.generatorMonomial k) R) ⊔ Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R) ^ 2

def ArtinReesNonUnitIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, 1 ≤ s → ∃ c : ℕ, ∀ R ∈ X.Y, R ≤ X.ξ → ∀ a ∈ X.baseIdeal s d R, NonUnitIdealKilledAt X D c R a

def NonUnitIdealFG [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ R ∈ X.Y, (Submodule.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ R)).FG

def BlowupIdealGeneratedByMonomials [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ (P : LocalData X) (c M' : ℕ), P.IsAdapted D.monomialLevelList → (Submodule.span P.R P.idealInMaximal).FG →
    NonUnitIdealKilledAt X D c P.R P.j → c + M' ≤ P.e → ∀ (M₁ M : ℕ) (co : LogCoordChoice P) (h : X.L.FormField → X.L.FormField) ν, MarginLiftData M₁ co → PrincipalGeneratorData D.monomialList Hf M co h → MonomialUnitData D co h M' ν → IsSpannedByNormalizedMonomials D co h

theorem normalizedMonomialsSpanIdeal_of_artinReesNonUnitIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hK : ArtinReesNonUnitIdeal g) (hF : NonUnitIdealFG g) (hA : BlowupIdealGeneratedByMonomials g) : NormalizedMonomialsSpanIdeal g := by
  intro X D hD hX Hf hHf s d hs M'
  obtain ⟨c, hc⟩ := hK X D hD hX s d hs
  refine ⟨c + M', fun P h1 h2 he hP M₁ M co h ν c1 c2 c3 => ?_⟩
  have hj : P.j ∈ X.baseIdeal s d P.R := by
    have := hP.jmem
    rw [← h1, ← h2]; exact this
  exact hA X D hD hX Hf hHf P c M' hP (hF X D hD hX P.R hP.memY) (hc P.R hP.memY (hP.dom.1.trans hP.le) P.j hj) he M₁ M co h ν c1 c2 c3

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
