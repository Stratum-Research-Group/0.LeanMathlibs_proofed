import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]

theorem coeff_composedExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d₁ : σ₁ →₀ ℕ) (d₂ : σ₂ →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂)) (composeExpansions τ₁ τ₂ f) = coeff d₁ (τ₁ (coeff d₂ (τ₂ f))) := by
  show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).1
    (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.sumFinsuppEquivProdFinsupp.symm (d₁, d₂))).2 (τ₂ f))) = _
  rw [Equiv.apply_symm_apply]

theorem isDeformationMap_word (l : List (LocalPresentation vk K)) : IsDeformationMap (expansionOfList l).τ := by
  induction l with
  | nil => intro f; show constantCoeff (C f) = f; simp
  | cons p l ih =>
    intro f
    show constantCoeff (composeExpansions p.τ (expansionOfList l).τ f) = f
    have h : (Finsupp.sumFinsuppEquivProdFinsupp (0 : (Fin p.N ⊕ (expansionOfList l).σ) →₀ ℕ)) = (0, 0) := by
      ext a <;> simp
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff _ (p.τ (coeff _ ((expansionOfList l).τ f))) = _
    rw [h]
    simp only [coeff_zero_eq_constantCoeff_apply, p.id0, ih f]

theorem exists_coeff_word_eq_of_sublist {l₁ l₂ : List (LocalPresentation vk K)} (h : l₁.Sublist l₂) (f : K) :
    ∀ d, ∃ e, coeff d ((expansionOfList l₁).τ f) = coeff e ((expansionOfList l₂).τ f) := by
  induction h generalizing f with
  | slnil => intro d; exact ⟨d, rfl⟩
  | cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f d
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm (0, e), ?_⟩
    show _ = coeff _ (composeExpansions a.τ _ f)
    rw [coeff_composedExpansion, coeff_zero_eq_constantCoeff_apply, a.id0, he]
  | cons_cons a _ ih =>
    intro d
    obtain ⟨e, he⟩ := ih f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    refine ⟨Finsupp.sumFinsuppEquivProdFinsupp.symm ((Finsupp.sumFinsuppEquivProdFinsupp d).1, e), ?_⟩
    show coeff d (composeExpansions a.τ _ f) = coeff _ (composeExpansions a.τ _ f)
    rw [coeff_composedExpansion, ← he]
    rfl

theorem exists_coeff_word_eq_of_mem {l : List (LocalPresentation vk K)} {p : LocalPresentation vk K} (hp : p ∈ l) (f : K) :
    ∀ d, ∃ e, coeff d (p.τ f) = coeff e ((expansionOfList l).τ f) := by
  intro d
  obtain ⟨e, he⟩ := exists_coeff_word_eq_of_sublist (List.singleton_sublist.2 hp) f (Finsupp.sumFinsuppEquivProdFinsupp.symm (d, 0))
  refine ⟨e, ?_⟩
  rw [← he]
  show _ = coeff _ (composeExpansions p.τ (expansionOfList []).τ f)
  rw [coeff_composedExpansion]
  show _ = coeff d (p.τ (coeff 0 (C f)))
  rw [coeff_zero_C]

theorem gaussNorm_le_of_forall_coeff_le {σ : Type} (w : SeminormPoint vk K) (F : MvPowerSeries σ K) {t : ℝ} (h : ∀ d, w.v (coeff d F) ≤ t) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F ≤ t := ciSup_le h

theorem valuation_coeff_le_gaussNorm (hG : GaussNormProperties vk) {σ : Type} {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) (d) : w.v (coeff d F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F :=
  (hG.le_gaussNorm (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hF).1 d

theorem gaussNorm_of_mem_word_eq (hG : GaussNormProperties vk) {w : SeminormPoint vk K} {R : Subalgebra vk.integer K} (hw : w.HasCenter R) {l : List (LocalPresentation vk K)}
    {p : LocalPresentation vk K} (hp : p ∈ l) (f : K) (hF : HasCoeffsIn R ((expansionOfList l).τ f)) (hpF : HasCoeffsIn R (p.τ f))
    (hfix : w.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w ((expansionOfList l).τ f)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (p.τ f) = w.v f := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_coeff_le
    intro d
    obtain ⟨e, he⟩ := exists_coeff_word_eq_of_mem hp f d
    rw [he, hfix]; exact valuation_coeff_le_gaussNorm hG hw hF e
  · have := valuation_coeff_le_gaussNorm hG hw hpF 0
    rwa [coeff_zero_eq_constantCoeff_apply, p.id0] at this

theorem gaussNorm_subst_le (hA : CoeffSpanProperties vk) (hG : GaussNormProperties vk) {σ σ' : Type} [Finite σ] {w : SeminormPoint vk K} {R : Subalgebra vk.integer K}
    (hw : w.HasCenter R) {g : σ → MvPowerSeries σ' K} (hg : HasCoeffsInWithoutConstant R g) {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (subst g F) ≤ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F := by
  set t := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w F
  have ht0 : 0 ≤ t := (hG.le_gaussNorm (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) hF).2.2
  let S : Set K := {x | x ∈ R ∧ w.v x ≤ t}
  have hS : HasCoeffsIn (span R S) F := fun d => Submodule.subset_span ⟨hF d, valuation_coeff_le_gaussNorm hG hw hF d⟩
  have h2 := hA.coefIn_subst hg hS
  apply gaussNorm_le_of_forall_coeff_le
  intro d
  exact (hG.span_le (hG.isBoundedMulSeminorm_toFun_of_hasCenter hw) (by intro x hx; exact hx.1) ht0 (by intro x hx; exact hx.2)).1 _ (h2 d)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
