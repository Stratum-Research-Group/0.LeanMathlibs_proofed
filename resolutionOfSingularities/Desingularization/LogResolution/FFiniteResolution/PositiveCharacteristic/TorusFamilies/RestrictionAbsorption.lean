import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.InducedReparametrizations
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RenameVariables
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedSeriesMaps
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem rename_subst {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    (φ : σ → MvPowerSeries ν K) (hφ : ∀ i, constantCoeff (φ i) = 0) (F : MvPowerSeries σ K) :
    rename E.symm (subst φ F) = subst (fun j => rename E.symm (φ (e j))) (rename e.symm F) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hφs : HasSubst φ := hasSubst_of_constantCoeff_zero hφ
  have hψ : HasSubst (fun j => rename (R := K) E.symm (φ (e j))) :=
    hasSubst_of_constantCoeff_zero (fun j => by rw [constantCoeff_rename]; exact hφ _)
  rw [rename_eq_subst E.symm (subst φ F), rename_eq_subst e.symm F,
    subst_comp_subst_apply hφs (HasSubst.X_comp _), subst_comp_subst_apply (HasSubst.X_comp _) hψ]
  congr 1
  funext s
  simp only [Function.comp_apply]
  rw [subst_X hψ, Equiv.apply_symm_apply, rename_eq_subst]

theorem fst_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).1 =
      Finsupp.equivMapDomain a (Finsupp.sumFinsuppEquivProdFinsupp d).1 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem snd_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (d : σ₁' ⊕ σ₂' →₀ ℕ) :
    (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.equivMapDomain (Equiv.sumCongr a b) d)).2 =
      Finsupp.equivMapDomain b (Finsupp.sumFinsuppEquivProdFinsupp d).2 := by
  ext i
  simp [Finsupp.sumFinsuppEquivProdFinsupp, Finsupp.equivMapDomain_apply]

theorem rename_compExpansion {σ₁ σ₁' σ₂ σ₂' : Type} (a : σ₁' ≃ σ₁) (b : σ₂' ≃ σ₂) (τ₁ : K → MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (f : K) :
    rename (Equiv.sumCongr a b).symm (compExpansion τ₁ τ₂ f) =
      compExpansion (fun g => rename a.symm (τ₁ g)) (fun g => rename b.symm (τ₂ g)) f := by
  ext d
  rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  show coeff _ (τ₁ (coeff _ (τ₂ f))) = coeff _ (rename a.symm (τ₁ (coeff _ (rename b.symm (τ₂ f)))))
  rw [VariableRenaming.coeff_rename_equiv, VariableRenaming.coeff_rename_equiv, Equiv.symm_symm, Equiv.symm_symm,
    fst_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr, snd_sumFinsuppEquivProdFinsupp_equivMapDomain_sumCongr]

theorem isInducedSeriesMap_congr {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ τ₂ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedSeriesMap ξ ρ τ τ') (he : ∀ f, τ₂ f = τ f) : IsInducedSeriesMap ξ ρ τ₂ τ' := by
  have : τ₂ = τ := funext he
  rw [this]; exact h

theorem isInducedSeriesMap_of_inducesPresentation {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (hp : InducesPresentation ξ ρ p p') : ∃ h : p'.N = p.N, IsInducedSeriesMap ξ ρ (fun f => rename (finCongr h).symm (p.τ f)) p'.τ := by
  obtain ⟨hN, -, -, hc⟩ := hp
  refine ⟨hN, fun f d => ?_⟩
  obtain ⟨hf, eq⟩ := hc f d
  have key : coeff d (rename (finCongr hN).symm (p.τ f)) =
      coeff (Finsupp.equivMapDomain (finCongr hN) d) (p.τ f) := by
    rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  refine ⟨key ▸ hf, ?_⟩
  rw [eq]
  exact congrArg ρ (Subtype.ext key.symm)

theorem exists_isInducedSeriesMap_wordExpansion {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {l : List (LocalPresentation k K)} {l' : List (LocalPresentation k K')}
    (h : List.Forall₂ (InducesPresentation ξ ρ) l l') : ∃ e : (wordExpansion l').σ ≃ (wordExpansion l).σ,
      IsInducedSeriesMap ξ ρ (fun f => rename e.symm ((wordExpansion l).τ f)) (wordExpansion l').τ := by
  induction h with
  | nil =>
    refine ⟨Equiv.refl _, isInducedSeriesMap_of_exists fun f => ⟨C f, ?_, ?_⟩⟩
    · show map _ (C f) = rename _ (C (f : K))
      rw [map_C, rename_C]; rfl
    · show map _ (C f) = C (ρ f)
      rw [map_C]; rfl
  | @cons p p' l l' hp _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨hN, hpS⟩ := isInducedSeriesMap_of_inducesPresentation hp
    refine ⟨Equiv.sumCongr (finCongr hN) e, ?_⟩
    exact isInducedSeriesMap_congr (hpS.compExpansion he) (fun f => rename_compExpansion (finCongr hN) e p.τ (wordExpansion l).τ f)

theorem exists_subst_primeSubfield_of_isInducedSeriesMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {σ σ' ν ν' : Type} [Finite σ] (e : σ' ≃ σ) (E : ν' ≃ ν)
    {τ : K → MvPowerSeries σ K} {τ' : K' → MvPowerSeries σ' K'} {D : K → MvPowerSeries ν K}
    {D' : K' → MvPowerSeries ν' K'}
    (hτ : IsInducedSeriesMap ξ ρ (fun f => rename e.symm (τ f)) τ') (hD : IsInducedSeriesMap ξ ρ (fun f => rename E.symm (D f)) D')
    (φ : σ → MvPowerSeries ν K)
    (hφ : ∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (φ i) ∧ constantCoeff (φ i) = 0)
    (hid : ∀ f, D f = subst φ (τ f)) :
    ∃ φ' : σ' → MvPowerSeries ν' K',
      (∀ i, HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K') (φ' i) ∧ constantCoeff (φ' i) = 0) ∧
      ∀ f, D' f = subst φ' (τ' f) := by
  have : Finite σ' := Finite.of_equiv σ e.symm
  have hcψ : ∀ j d, coeff d (rename E.symm (φ (e j))) = coeff (Finsupp.equivMapDomain E d) (φ (e j)) :=
    fun j d => by rw [VariableRenaming.coeff_rename_equiv, Equiv.symm_symm]
  have hψξ : ∀ j, HasCoeffsIn (ξ : Set K) (rename E.symm (φ (e j))) := fun j d => by
    rw [hcψ]
    exact GlobalPresentations.mem_of_mem_primeSubfield_bot ξ ((hφ (e j)).1 _)
  let ψξ : σ' → MvPowerSeries ν' ξ := fun j => liftCoeffs (hψξ j)
  have hψ0 : ∀ j, constantCoeff (ψξ j) = 0 := fun j =>
    constantCoeff_liftCoeffs_eq_zero _ (by rw [constantCoeff_rename]; exact (hφ (e j)).2)
  refine ⟨fun j => map ρ.toRingHom (ψξ j), fun j => ⟨fun d => ?_, ?_⟩, fun f' => ?_⟩
  · rw [coeff_map]
    obtain ⟨a, ha⟩ := Algebra.mem_bot.1 ((hφ (e j)).1 (Finsupp.equivMapDomain E d))
    have h1 : coeff d (ψξ j) = algebraMap k ξ a := Subtype.ext (by
      show coeff d (rename E.symm (φ (e j))) = algebraMap k K a
      rw [hcψ, ← ha]; rfl)
    rw [h1]
    show ρ (algebraMap k ξ a) ∈ ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') : Set K')
    rw [ρ.commutes]
    exact Subalgebra.algebraMap_mem (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') a
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hψ0, map_zero]
  · obtain ⟨f, rfl⟩ := hs f'
    rw [hD.apply_eq_map_liftCoeffs f, hτ.apply_eq_map_liftCoeffs f]
    have key : liftCoeffs (hD.hasCoeffsIn f) = subst ψξ (liftCoeffs (hτ.hasCoeffsIn f)) := map_val_injective ξ _ (by
      rw [map_subst_of_constantCoeff_eq_zero _ ψξ hψ0, map_liftCoeffs, map_liftCoeffs, hid, rename_subst e E φ (fun i => (hφ i).2)]
      congr 1)
    rw [key, map_subst_of_constantCoeff_eq_zero _ ψξ hψ0]

theorem absorbsBySubstitution_induced (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hs : Function.Surjective ρ)
    {L : List (LocalPresentation k K)} {L' : List (LocalPresentation k K')} {p : LocalPresentation k K} {p' : LocalPresentation k K'}
    (hL : List.Forall₂ (InducesPresentation ξ ρ) L L') (hp : InducesPresentation ξ ρ p p') (h : AbsorbsBySubstitution L p) : AbsorbsBySubstitution L' p' := by
  obtain ⟨e, he⟩ := exists_isInducedSeriesMap_wordExpansion hL
  obtain ⟨hN, hpS⟩ := isInducedSeriesMap_of_inducesPresentation hp
  have := (wordExpansion L).fin
  obtain ⟨⟨φ, hφ, hid⟩, ⟨φ', hφ', hid'⟩⟩ := h
  exact ⟨exists_subst_primeSubfield_of_isInducedSeriesMap ξ ρ hs e (Equiv.sumCongr e (finCongr hN)) he
      (isInducedSeriesMap_congr (he.compExpansion hpS) (fun f => rename_compExpansion e (finCongr hN) (wordExpansion L).τ p.τ f)) φ hφ hid,
    exists_subst_primeSubfield_of_isInducedSeriesMap ξ ρ hs e (Equiv.sumCongr (finCongr hN) e) he
      (isInducedSeriesMap_congr (hpS.compExpansion he) (fun f => rename_compExpansion (finCongr hN) e p.τ (wordExpansion L).τ f)) φ' hφ' hid'⟩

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

theorem absorbsBySubstitution_of_isResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ) (tor : LocalPresentation k K) (l : List (LocalPresentation k K))
    (tor' : LocalPresentation k K') (l' : List (LocalPresentation k K')) :
    List.Forall₂ (InducesPresentation ξ ρ) (tor :: l) (tor' :: l') → (∀ p ∈ tor :: l, AbsorbsBySubstitution (tor :: l) p) →
      ∀ p' ∈ tor' :: l', AbsorbsBySubstitution (tor' :: l') p' := by
  intro hL hA p' hp'
  obtain ⟨p, hp, hind⟩ := forall₂_exists_mem_left hL p' hp'
  exact absorbsBySubstitution_induced ξ ρ hρ.1 hL hind (hA p hp)

theorem exists_forall₂_forall₂_of_forall₂_forall₂ {α β γ δ : Type*} {P : α → β → Prop} {Q : β → γ → Prop} {S : α → δ → Prop} {T : δ → γ → Prop}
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

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedSeriesMaps
