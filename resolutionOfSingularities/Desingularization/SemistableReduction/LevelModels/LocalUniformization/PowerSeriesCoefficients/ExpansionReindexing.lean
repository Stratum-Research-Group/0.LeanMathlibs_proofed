import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.RankConditionExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExpansionReindexing
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

theorem sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {α β α' β' : Type} (a : α ≃ α') (b : β ≃ β') (d : (α ⊕ β) →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d) =
      (Finsupp.equivMapDomain a (Finsupp.sumFinsuppEquivProdFinsupp d).1,
        Finsupp.equivMapDomain b (Finsupp.sumFinsuppEquivProdFinsupp d).2) := by
  ext x <;> simp [Finsupp.equivMapDomain_apply]

theorem exists_forall₂_of_forall₂ {α β γ δ : Type*} {R1 : α → β → Prop} {R2 : α → γ → Prop}
    {R3 : β → δ → Prop} {R4 : γ → δ → Prop}
    (H : ∀ m m' p, R1 m m' → R2 m p → ∃ p', R3 m' p' ∧ R4 p p') :
    ∀ {M : List α} {M' : List β} {l : List γ}, List.Forall₂ R1 M M' → List.Forall₂ R2 M l →
      ∃ l' : List δ, List.Forall₂ R3 M' l' ∧ List.Forall₂ R4 l l' := by
  intro M M' l h1 h2
  induction h1 generalizing l with
  | nil => cases h2; exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | @cons m m' M M' hm _ ih =>
    cases h2 with
    | cons hp hl =>
      obtain ⟨p', h3, h4⟩ := H _ _ _ hm hp
      obtain ⟨l', h5, h6⟩ := ih hl
      exact ⟨p' :: l', List.Forall₂.cons h3 h5, List.Forall₂.cons h4 h6⟩

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_equiv_coeff_expansionOfList_of_forall₂ (ξ : Subalgebra vk.integer K) (ρ : ξ →ₐ[vk.integer] K') :
    ∀ {l : List (LocalPresentation vk K)} {l' : List (LocalPresentation vk K')}, List.Forall₂ (InducesPresentation ξ ρ) l l' →
      ∃ e : (expansionOfList l).σ ≃ (expansionOfList l').σ, ∀ f : ξ, ∀ d, ∃ h : coeff d ((expansionOfList l).τ f) ∈ ξ,
        coeff (Finsupp.equivMapDomain e d) ((expansionOfList l').τ (ρ f)) = ρ ⟨_, h⟩ := by
  intro l l' hl
  induction hl with
  | nil =>
    refine ⟨Equiv.refl Empty, fun f d => ?_⟩
    have hd : d = 0 := Subsingleton.elim (α := Empty →₀ ℕ) d 0
    subst hd
    have h0 : coeff (0 : Empty →₀ ℕ) ((expansionOfList (k := k) ([] : List (LocalPresentation vk K))).τ (f : K)) = f := by
      show coeff 0 (C (f : K)) = _
      simp
    refine ⟨h0 ▸ f.2, ?_⟩
    have hf : ρ ⟨_, h0 ▸ f.2⟩ = ρ f := congrArg ρ (Subtype.ext h0)
    refine Eq.trans ?_ hf.symm
    have hz : Finsupp.equivMapDomain (Equiv.refl Empty) (0 : Empty →₀ ℕ) = 0 :=
      Finsupp.equivMapDomain_zero
    show coeff (Finsupp.equivMapDomain (Equiv.refl Empty) (0 : Empty →₀ ℕ)) (C (ρ f)) = ρ f
    rw [hz]
    simp
  | @cons p p' l l' hp _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨hN, -, -, hτ⟩ := hp
    refine ⟨Equiv.sumCongr (finCongr hN.symm) e, fun f d => ?_⟩
    obtain ⟨h2, e2⟩ := he f (Finsupp.sumFinsuppEquivProdFinsupp d).2
    obtain ⟨h1, e1⟩ := hτ ⟨_, h2⟩
      (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
    have hd1 : Finsupp.equivMapDomain (finCongr hN)
        (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1) =
          (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
      ext i; simp [Finsupp.equivMapDomain_apply]
    have hw : coeff d ((expansionOfList (p :: l)).τ f) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
        (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((expansionOfList l).τ f))) := rfl
    have hmem : coeff d ((expansionOfList (p :: l)).τ f) ∈ ξ := by rw [hw, ← hd1]; exact h1
    refine ⟨hmem, ?_⟩
    have key : coeff (Finsupp.equivMapDomain (finCongr hN.symm) (Finsupp.sumFinsuppEquivProdFinsupp d).1)
        (p'.τ (coeff (Finsupp.equivMapDomain e (Finsupp.sumFinsuppEquivProdFinsupp d).2)
          ((expansionOfList l').τ (ρ f)))) = ρ ⟨_, hmem⟩ := by
      rw [e2, e1]
      congr 1
      apply Subtype.ext
      exact congrArg (fun q => coeff q
        (p.τ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 ((expansionOfList l).τ f)))) hd1
    have hs := sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr (finCongr hN.symm) e d
    have := congrArg (fun q : (Fin p'.N →₀ ℕ) × ((expansionOfList l').σ →₀ ℕ) =>
      coeff q.1 (p'.τ (coeff q.2 ((expansionOfList l').τ (ρ f))))) hs
    exact this.trans key
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExpansionReindexing
