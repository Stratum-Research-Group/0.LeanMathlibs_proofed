import Desingularization.SemistableReduction.SeriesFamilies.InducedReparametrization
import Desingularization.SemistableReduction.SncBlowups.RenameVariables
import Desingularization.LogResolution.PresentationChains.PresentationFamilies
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem rename_subst {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    (φ : σ → MvPowerSeries ν K) (hφ : ∀ i, constantCoeff (φ i) = 0) (F : MvPowerSeries σ K) :
    _root_.MvPowerSeries.rename E.symm (subst φ F) = subst (fun j => _root_.MvPowerSeries.rename E.symm (φ (e j))) (_root_.MvPowerSeries.rename e.symm F) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero hφ
  have hψ : HasSubst (fun j => _root_.MvPowerSeries.rename (R := K) E.symm (φ (e j))) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [constantCoeff_rename]; exact hφ _)
  rw [rename_eq_subst E.symm (subst φ F), rename_eq_subst e.symm F,
    subst_comp_subst_apply hφs (HasSubst.X_comp _), subst_comp_subst_apply (HasSubst.X_comp _) hψ]
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [subst_X hψ, Equiv.apply_symm_apply, rename_eq_subst]

theorem fst_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).1 =
      Finsupp.equivMapDomain a (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem snd_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).2 =
      Finsupp.equivMapDomain b (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem rename_doubleCoord {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (τ₁ : K → MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    _root_.MvPowerSeries.rename (Equiv.sumCongr a b).symm (_root_.Desingularization.SemistableReduction.BallPresentations.compExpand τ₁ τ₂ f) =
      _root_.Desingularization.SemistableReduction.BallPresentations.compExpand (fun g => _root_.MvPowerSeries.rename a.symm (τ₁ g)) (fun g => _root_.MvPowerSeries.rename b.symm (τ₂ g)) f := by
  ext d
  rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv, Equiv.symm_symm]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = coeff _ (_root_.MvPowerSeries.rename a.symm (τ₁ (coeff _ (_root_.MvPowerSeries.rename b.symm (τ₂ f)))))
  rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv, Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv, Equiv.symm_symm, Equiv.symm_symm,
    Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.fst_equivMapDomain_sumCongr, Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.snd_equivMapDomain_sumCongr]

theorem inducedSeries_congr {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ τ₂ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ τ τ') (he : ∀ f, τ₂ f = τ f) : Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ τ₂ τ' := by
  have : τ₂ = τ := funext he
  rw [this]; exact h

theorem inducedSeries_of_induces {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {p' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'}
    (hp : Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p') : ∃ h : p'.N = p.N, Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ (fun f => _root_.MvPowerSeries.rename (finCongr h).symm (p.τ f)) p'.τ := by
  obtain ⟨hN, -, -, hc⟩ := hp
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨hf, eq⟩ := hc f d
  have key : coeff d (_root_.MvPowerSeries.rename (finCongr hN).symm (p.τ f)) =
      coeff (Finsupp.equivMapDomain (finCongr hN) d) (p.τ f) := by
    rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv, Equiv.symm_symm]
  refine ⟨key ▸ hf, ?_⟩
  rw [eq]
  exact congrArg ρ (Subtype.ext key.symm)

theorem word_induced {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)} {l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')}
    (h : List.Forall₂ (Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ) l l') : ∃ e : (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').σ ≃ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).σ,
      Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ (fun f => _root_.MvPowerSeries.rename e.symm ((_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f)) (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l').τ := by
  induction h with
  | nil =>
    refine ⟨Equiv.refl _, Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.isInducedAlong_of_exists_series fun f => ⟨C f, ?_, ?_⟩⟩
    · show map _ (C f) = _root_.MvPowerSeries.rename _ (C (f : K))
      rw [map_C, rename_C]; rfl
    · show map _ (C f) = C (ρ f)
      rw [map_C]; rfl
  | @cons p p' l l' hp _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨hN, hpS⟩ := Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.inducedSeries_of_induces hp
    refine ⟨Equiv.sumCongr (finCongr hN) e, ?_⟩
    exact Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.inducedSeries_congr (hpS.compExpand he) (fun f => Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.rename_doubleCoord (finCongr hN) e p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList l).τ f)

theorem absorption_transfer (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ' K'} {D : K → MvPowerSeries ν K}
    {D' : K' → MvPowerSeries ν' K'}
    (hτ : Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ (fun f => _root_.MvPowerSeries.rename e.symm (τ f)) τ') (hD : Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.IsInducedAlong ξ ρ (fun f => _root_.MvPowerSeries.rename E.symm (D f)) D')
    (φ : σ → MvPowerSeries ν K)
    (hφ : ∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0)
    (hid : ∀ f, D f = subst φ (τ f)) :
    ∃ φ' : σ' → MvPowerSeries ν' K',
      (∀ i, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn ((⊥ : Subalgebra k K') : Set K') (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, D' f = subst φ' (τ' f) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hcψ : ∀ j d, coeff d (_root_.MvPowerSeries.rename E.symm (φ (e j))) = coeff (Finsupp.equivMapDomain E d) (φ (e j)) :=
    fun j d => by rw [Desingularization.SemistableReduction.SingularLocusIdeals.Rename.coeff_rename_equiv, Equiv.symm_symm]
  have hψξ : ∀ j, _root_.Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (ξ : Set K) (_root_.MvPowerSeries.rename E.symm (φ (e j))) := fun j d => by
    rw [hcψ]
    exact (bot_le : (⊥ : Subalgebra k K) ≤ ξ) ((hφ (e j)).1 _)
  let ψξ : σ' → MvPowerSeries ν' ξ := fun j => Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.liftCoeffs (hψξ j)
  have hψ0 : ∀ j, constantCoeff (ψξ j) = 0 := fun j =>
    Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.constantCoeff_liftCoeffs _ (by rw [constantCoeff_rename]; exact (hφ (e j)).2)
  refine ⟨fun j => map ρ.toRingHom (ψξ j), fun j => ⟨fun d => ?_, ?_⟩, fun f' => ?_⟩
  · rw [coeff_map]
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 ((hφ (e j)).1 (Finsupp.equivMapDomain E d))
    have h1 : coeff d (ψξ j) = algebraMap k ξ a := Subtype.ext (by
      show coeff d (_root_.MvPowerSeries.rename E.symm (φ (e j))) = algebraMap k K a
      rw [hcψ, ha])
    rw [h1]
    show ρ (algebraMap k ξ a) ∈ ((⊥ : Subalgebra k K') : Set K')
    rw [ρ.commutes]
    exact Subalgebra.algebraMap_mem _ a
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ0, map_zero]
  · obtain ⟨f, rfl⟩ := hs f'
    rw [hD.apply_eq_map_liftCoeffs f, hτ.apply_eq_map_liftCoeffs f]
    have key : Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.liftCoeffs (hD.hasCoeffsIn f) = subst ψξ (Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.liftCoeffs (hτ.hasCoeffsIn f)) := Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.map_val_injective ξ _ (by
      rw [_root_.Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.map_subst _ ψξ hψ0, Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.map_val_liftCoeffs, Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.map_val_liftCoeffs, hid, Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.rename_subst e E φ (fun i => (hφ i).2)]
      congr 1)
    rw [key, _root_.Desingularization.SemistableReduction.BallFamilies.ResidueMapInducedPresentationProperties.map_subst _ ψξ hψ0]

theorem absorbs_of_induced (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {L : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K)} {L' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')} {p : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} {p' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K'}
    (hL : List.Forall₂ (Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ) L L') (hp : Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ p p') (h : _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs L p) : _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs L' p' := by
  obtain ⟨e, he⟩ := Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.word_induced hL
  obtain ⟨hN, hpS⟩ := Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.inducedSeries_of_induces hp
  have := (_root_.Desingularization.SemistableReduction.BallPresentations.composeList L).fin
  obtain ⟨⟨φ, hφ, hid⟩, ⟨φ', hφ', hid'⟩⟩ := h
  exact ⟨Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.absorption_transfer ξ ρ hs e (Equiv.sumCongr e (finCongr hN)) he
      (Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.inducedSeries_congr (he.compExpand hpS) (fun f => Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.rename_doubleCoord e (finCongr hN) (_root_.Desingularization.SemistableReduction.BallPresentations.composeList L).τ p.τ f)) φ hφ hid,
    Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.absorption_transfer ξ ρ hs e (Equiv.sumCongr (finCongr hN) e) he
      (Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.inducedSeries_congr (hpS.compExpand he) (fun f => Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.rename_doubleCoord (finCongr hN) e p.τ (_root_.Desingularization.SemistableReduction.BallPresentations.composeList L).τ f)) φ' hφ' hid'⟩

theorem forall₂_exists_mem_left {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ P l l') : ∀ b ∈ l', ∃ a ∈ l, P a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | @cons a b l l' hab _ ih =>
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨a, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', h'⟩ := ih c hc
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem absorption_of_restriction (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hρ : Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap ξ ρ) (tor : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K) (l : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K))
    (tor' : _root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K') (l' : List (_root_.Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K')) :
    List.Forall₂ (Desingularization.SemistableReduction.BallPresentations.Induces ξ ρ) (tor :: l) (tor' :: l') → (∀ p ∈ tor :: l, _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor :: l) p) →
      ∀ p' ∈ tor' :: l', _root_.Desingularization.SemistableReduction.BallPresentations.WordAbsorbs (tor' :: l') p' := by
  intro hL hA p' hp'
  obtain ⟨p, hp, hind⟩ := Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.forall₂_exists_mem_left hL p' hp'
  exact Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption.absorbs_of_induced ξ ρ hρ.1 hL hind (hA p hp)

theorem forall₂_compose_exists {α β γ δ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → δ → Prop} {T : δ → γ → Prop}
    (H : ∀ a b c, P a b → Q b c → ∃ d, S a d ∧ T d c) :
    ∀ {A : List α} {B : List β} {L' : List γ}, List.Forall₂ P A B → List.Forall₂ Q B L' →
      ∃ L : List δ, List.Forall₂ S A L ∧ List.Forall₂ T L L' := by
  intro A B L' h1 h2
  induction h1 generalizing L' with
  | nil => cases h2; exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    cases h2 with
    | cons hbc hrest =>
      obtain ⟨d, hd1, hd2⟩ := H _ _ _ hab hbc
      obtain ⟨L, hL1, hL2⟩ := ih hrest
      exact ⟨d :: L, List.Forall₂.cons hd1 hL1, List.Forall₂.cons hd2 hL2⟩

end Desingularization.SemistableReduction.BallFamilies.RestrictionAbsorption
