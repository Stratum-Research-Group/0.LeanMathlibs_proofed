import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.InducedSeries

variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K']

def IsInducedSeries (ι : Ξ →+* K) (r : Ξ →+* K') {σ : Type} (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ K') : Prop :=
  ∀ f : Ξ, ∃ G : MvPowerSeries σ Ξ, map ι G = τ (ι f) ∧ map r G = τ' (r f)

theorem map_injective {ι : Ξ →+* K} (hι : Function.Injective ι) (σ : Type) : Function.Injective (map (σ := σ) ι) := by
  intro F G h
  ext d
  have := congrArg (coeff d) h
  simp only [coeff_map] at this
  exact hι this

def seriesOfCoeffs {σ : Type} (c : (σ →₀ ℕ) → Ξ) : MvPowerSeries σ Ξ := c
theorem coeff_seriesOfCoeffs {σ : Type} (c : (σ →₀ ℕ) → Ξ) (d) : coeff d (seriesOfCoeffs c) = c d := rfl

theorem exists_map_eq_of_coeff_mem_range {ι : Ξ →+* K} {σ : Type} {F : MvPowerSeries σ K} (h : ∀ d, ∃ c, ι c = coeff d F) : ∃ G : MvPowerSeries σ Ξ, map ι G = F := by
  choose c hc using h
  refine ⟨seriesOfCoeffs c, ?_⟩
  ext d
  rw [coeff_map, coeff_seriesOfCoeffs]
  exact hc d

theorem IsInducedSeries.composeExpansions {ι : Ξ →+* K} {r : Ξ →+* K'} {σ₁ σ₂ : Type} {τ₁ : K → MvPowerSeries σ₁ K} {τ₁' : K' → MvPowerSeries σ₁ K'}
    {τ₂ : K → MvPowerSeries σ₂ K} {τ₂' : K' → MvPowerSeries σ₂ K'} (h1 : IsInducedSeries ι r τ₁ τ₁') (h2 : IsInducedSeries ι r τ₂ τ₂') :
    IsInducedSeries ι r (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.composeExpansions τ₁ τ₂) (Desingularization.SemistableReduction.BallPresentations.compExpand τ₁' τ₂') := by
  intro f
  obtain ⟨G₂, a2, b2⟩ := h2 f
  choose G₁ a1 b1 using fun e => h1 (coeff e G₂)
  refine ⟨seriesOfCoeffs fun d => coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 (G₁ (Finsupp.sumFinsuppEquivProdFinsupp d).2), ?_, ?_⟩
  · ext d
    rw [coeff_map, coeff_seriesOfCoeffs]
    show ι (coeff _ (G₁ _)) = coeff _ (τ₁ (coeff _ (τ₂ (ι f))))
    rw [← coeff_map, a1, ← a2, coeff_map]
  · ext d
    rw [coeff_map, coeff_seriesOfCoeffs]
    show r (coeff _ (G₁ _)) = coeff _ (τ₁' (coeff _ (τ₂' (r f))))
    rw [← coeff_map, b1, ← b2, coeff_map]

theorem map_subst {S : Type u} [CommRing S] (φ : Ξ →+* S) {σ τ : Type} [Finite σ]
    (c : σ → MvPowerSeries τ Ξ) (hc : ∀ i, constantCoeff (c i) = 0) (G : MvPowerSeries σ Ξ) :
    map φ (subst c G) = subst (fun i => map φ (c i)) (map φ G) :=
  MvPowerSeries.map_subst (hasSubst_of_constantCoeff_zero hc) G

theorem mapDomain_finCast_self {N : ℕ} (h : N = N) (d : Fin N →₀ ℕ) : d.mapDomain (Fin.cast h) = d := by
  have : (Fin.cast h : Fin N → Fin N) = id := by funext a; rfl
  rw [this, Finsupp.mapDomain_id]

variable {kk : Type u} [Field kk] [Algebra kk K'] {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K]

theorem isInducedPresentation_mk_iff {ι : Ξ →+* K} {r : Ξ →+* K'} {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {τ' : K' →ₐ[kk] MvPowerSeries (Fin p.N) K'}
    {i0' : ∀ f, constantCoeff (τ' f) = f} {T' : K'} {ε' : Fin p.N → Bool} {fT' : τ' T' = C T'} :
    IsInducedPresentation ι r p ⟨p.N, τ', i0', T', ε', fT'⟩ ↔ (∀ a, ε' a = p.ε a) ∧ (∃ t : Ξ, ι t = p.T ∧ T' = r t) ∧ IsInducedSeries ι r p.τ τ' := by
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨fun a => h1 a, h2, fun f => ?_⟩
    choose c hc hc' using h3 f
    refine ⟨seriesOfCoeffs c, ?_, ?_⟩
    · ext d
      rw [coeff_map, coeff_seriesOfCoeffs]
      exact hc d
    · ext d
      rw [coeff_map, coeff_seriesOfCoeffs]
      have := hc' d
      rw [mapDomain_finCast_self] at this
      exact this.symm
  · rintro ⟨h1, h2, h3⟩
    refine ⟨rfl, fun a => h1 a, h2, fun f d => ?_⟩
    obtain ⟨G, a, b⟩ := h3 f
    refine ⟨coeff d G, by rw [← coeff_map, a], ?_⟩
    rw [mapDomain_finCast_self]
    show coeff d (τ' (r f)) = _
    rw [← b, coeff_map]

end Desingularization.SemistableReduction.LevelIdeals.InducedSeries

namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries

variable {Ξ K K' : Type u} [CommRing Ξ] [Field K] [Field K'] {kk : Type u} [Field kk] [Algebra kk K'] {k : Type u} [Field k] {vk : Valuation k ℝ≥0}
  [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Algebra k K] {ι : Ξ →+* K} {r : Ξ →+* K'}

theorem IsInducedPresentation.isGroupLaw {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hι : Function.Injective ι) (hr : Function.Surjective r)
    (hind : IsInducedPresentation ι r p p') (hg : p.HasGroupLaw) : p'.IsGroupLaw := by
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h, -⟩ := id hind
  dsimp only at h
  subst h
  rw [isInducedPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨T, hT, rfl⟩, hI⟩ := hind
  dsimp only [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation.HasGroupLaw] at hg
  dsimp only [Desingularization.SemistableReduction.BallPresentations.LocalPresentation.IsGroupLaw]
  intro x
  obtain ⟨f, rfl⟩ := hr x
  let Lw : Fin p.N → MvPowerSeries (Fin p.N ⊕ Fin p.N) Ξ := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if p.ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hL0 : ∀ i, constantCoeff (Lw i) = 0 := by
    intro i; by_cases hi : p.ε i <;> simp [Lw, hi]
  have hLv : (fun i => map ι (Lw i)) = fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if p.ε i then C p.T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin p.N ⊕ Fin p.N) K) := by
    funext i; by_cases hi : p.ε i <;> simp [Lw, hi, hT]
  obtain ⟨G, hG1, hG2⟩ := hI f
  obtain ⟨H, hH1, hH2⟩ := (hI.composeExpansions hI) f
  have hHG : H = subst Lw G := map_injective hι _ (by
    rw [Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ Lw hL0, hH1, hG1, hLv]; exact hg (ι f))
  rw [← hH2, hHG, Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ Lw hL0, hG2]
  congr 1
  funext i
  by_cases hi : p.ε i <;> simp [Lw, hi, hε i]

theorem IsInducedPresentation.isUnitIn_map (hι : Function.Injective ι) {R : Subalgebra vk.integer K} {R' : Subalgebra kk K'} (hR : ∀ x ∈ R, ∃ c, ι c = x)
    (hR' : ∀ c, ι c ∈ R → r c ∈ R') (δ : Ξ) (hδ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (ι δ)) : Desingularization.LogRegularModels.IsUnitIn R' (r δ) := by
  obtain ⟨h1, h2, h3⟩ := hδ
  obtain ⟨e, he⟩ := hR _ h3
  have hm : δ * e = 1 := hι (by rw [map_mul, he, map_one, mul_inv_cancel₀ h2])
  have hm' : r δ * r e = 1 := by rw [← map_mul, hm, map_one]
  refine ⟨hR' _ h1, left_ne_zero_of_mul_eq_one hm', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hm']
  exact hR' _ (he ▸ h3)

theorem IsInducedPresentation.exists_isReparametrization {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hι : Function.Injective ι) (hr : Function.Surjective r)
    {R : Subalgebra vk.integer K} {R' : Subalgebra kk K'} (hR : ∀ x ∈ R, ∃ c, ι c = x) (hR' : ∀ c, ι c ∈ R → r c ∈ R')
    (hp : IsInducedPresentation ι r p p') (hq : IsInducedPresentation ι r q q') (hc : ∃ c, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsChangeOfParameters R c ∧ ∀ f, q.τ f = subst c (p.τ f)) :
    ∃ c, Desingularization.SemistableReduction.BallPresentations.IsReparametrization R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f) := by
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  rcases q' with ⟨M', υ', j0', U', η', fU'⟩
  obtain ⟨hN, -⟩ := id hp
  obtain ⟨hM, -⟩ := id hq
  dsimp only at hN hM
  subst hN hM
  rw [isInducedPresentation_mk_iff] at hp hq
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨-, -, hq⟩ := hq
  obtain ⟨c, ⟨hc, hIndexBound, hdet⟩, heq⟩ := hc
  choose cξ hcξ using fun i => exists_map_eq_of_coeff_mem_range (ι := ι) (F := c i) (fun d => hR _ ((hc i).1 d))
  have hc0 : ∀ i, constantCoeff (cξ i) = 0 := fun i => hι (by
    rw [map_zero, ← coeff_zero_eq_constantCoeff_apply, ← coeff_map, hcξ, coeff_zero_eq_constantCoeff_apply]; exact (hc i).2.1)
  refine ⟨fun i => map r (cξ i), ⟨fun i => ⟨fun d => ?_, ?_⟩, hIndexBound, ?_⟩, ?_⟩
  · rw [coeff_map]
    refine hR' _ ?_
    rw [← coeff_map, hcξ]
    exact (hc i).1 d
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc0 i, map_zero]
  · let Mξ : Matrix (Fin p.N) (Fin p.N) Ξ := Matrix.of fun i l => coeff (Finsupp.single (Fin.cast hIndexBound.symm l) 1) (cξ i)
    have h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (ι Mξ.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      convert hdet using 3
      ext i l
      simp only [Matrix.map_apply, Matrix.of_apply, Mξ]
      rw [← coeff_map, hcξ]
    have h2 : Desingularization.LogRegularModels.IsUnitIn R' (r Mξ.det) := IsInducedPresentation.isUnitIn_map hι hR hR' Mξ.det h1
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h2
    exact h2
  · intro x
    obtain ⟨f, rfl⟩ := hr x
    obtain ⟨Gp, hp1, hp2⟩ := hp f
    obtain ⟨Gq, hq1, hq2⟩ := hq f
    have key : Gq = subst cξ Gp := map_injective hι _ (by
      rw [Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ cξ hc0, hq1, hp1]
      have : (fun i => map ι (cξ i)) = c := funext fun i => hcξ i
      rw [this]
      exact heq (ι f))
    show υ' (r f) = subst (fun i => map r (cξ i)) (τ' (r f))
    rw [← hq2, ← hp2, key, Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ cξ hc0]

theorem IsInducedPresentation.commutes {p q : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' q' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hι : Function.Injective ι) (hr : Function.Surjective r)
    {R : Subalgebra vk.integer K} {R' : Subalgebra kk K'} (hR : ∀ x ∈ R, ∃ c, ι c = x) (hR' : ∀ c, ι c ∈ R → r c ∈ R')
    (hp : IsInducedPresentation ι r p p') (hq : IsInducedPresentation ι r q q') (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.CommuteUpToSubstitution R p q) : Desingularization.SemistableReduction.BallPresentations.Commutes R' p' q' := by
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  rcases q' with ⟨M', υ', j0', U', η', fU'⟩
  obtain ⟨hN, -⟩ := id hp
  obtain ⟨hM, -⟩ := id hq
  dsimp only at hN hM
  subst hN hM
  rw [isInducedPresentation_mk_iff] at hp hq
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨-, -, hq⟩ := hq
  obtain ⟨g, hg1, hg2, hg3⟩ := hc
  choose gξ hgξ using fun i => exists_map_eq_of_coeff_mem_range (ι := ι) (F := g i) (fun d => hR _ ((hg1 i).2.1 d))
  have hcoef : ∀ i d, ι (coeff d (gξ i)) = coeff d (g i) := fun i d => by rw [← coeff_map, hgξ]
  have hg0 : ∀ i, constantCoeff (gξ i) = 0 := fun i => hι (by
    rw [map_zero, ← coeff_zero_eq_constantCoeff_apply, hcoef]; exact hg2 i 0 (by simp))
  let S : Fin p.N ⊕ Fin q.N → MvPowerSeries (Fin p.N ⊕ Fin q.N) Ξ := Sum.elim (fun i => X (Sum.inl i)) gξ
  have hS0 : ∀ s, constantCoeff (S s) = 0 := by
    intro s; cases s with
    | inl i => simp [S]
    | inr i => simpa [S] using hg0 i
  have hSv : (fun s => map ι (S s)) = Sum.elim (fun i => X (Sum.inl i)) g := by
    funext s; cases s with
    | inl i => simp [S]
    | inr i => exact hgξ i
  have hSr : (fun s => map r (S s)) = Sum.elim (fun i => X (Sum.inl i)) (fun i => map r (gξ i)) := by
    funext s; cases s with
    | inl i => simp [S]
    | inr i => rfl
  refine ⟨fun i => map r (gξ i), fun i => ⟨fun d => ?_, fun d hd => ?_⟩, fun i d hd => ?_, fun x => ?_⟩
  · rw [coeff_map]
    exact hR' _ (by rw [hcoef]; exact (hg1 i).2.1 d)
  · have h : coeff d (gξ i) = coeff d (X (Sum.inr i)) := hι (by
      rw [hcoef, (hg1 i).2.2 d hd, ← coeff_map, map_X])
    rw [coeff_map, h, ← coeff_map, map_X]
  · have h : coeff d (gξ i) = 0 := hι (by rw [hcoef, map_zero]; exact hg2 i d hd)
    rw [coeff_map, h, map_zero]
  · obtain ⟨f, rfl⟩ := hr x
    obtain ⟨H1, h11, h12⟩ := (hq.composeExpansions hp) f
    obtain ⟨H2, h21, h22⟩ := (hp.composeExpansions hq) f
    have key : (seriesOfCoeffs fun d => coeff (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) H1 :
        MvPowerSeries (Fin p.N ⊕ Fin q.N) Ξ) = subst S H2 := map_injective hι _ (by
      rw [Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ S hS0, h21, hSv, ← hg3 (ι f), ← h11]
      ext d
      rw [coeff_map, coeff_seriesOfCoeffs, ← coeff_map]
      rfl)
    show (fun d => Desingularization.SemistableReduction.BallPresentations.compExpand υ' τ' (r f) (Finsupp.equivMapDomain (Equiv.sumComm _ _) d)) =
      subst (Sum.elim (fun i => X (Sum.inl i)) fun i => map r (gξ i)) (Desingularization.SemistableReduction.BallPresentations.compExpand τ' υ' (r f))
    rw [← h12, ← h22, ← hSr, ← Desingularization.SemistableReduction.LevelIdeals.InducedSeries.map_subst _ S hS0, ← key]
    funext d
    show coeff (Finsupp.equivMapDomain (Equiv.sumComm _ _) d) (map r H1) = coeff d (map r (seriesOfCoeffs _))
    rw [coeff_map, coeff_map, coeff_seriesOfCoeffs]

theorem IsInducedPresentation.coeff_expand_mem_map {p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K} {p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} (hι : Function.Injective ι) (hind : IsInducedPresentation ι r p p') (S : Set Ξ) (f : Ξ)
    (hS : ∀ d, ∃ c ∈ S, ι c = coeff d (p.τ (ι f))) : ∀ d, ∃ c ∈ S, coeff d (p'.τ (r f)) = r c := by
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h, -⟩ := id hind
  dsimp only at h
  subst h
  rw [isInducedPresentation_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  intro d
  obtain ⟨G, a, b⟩ := hI f
  obtain ⟨c, hc, e⟩ := hS d
  refine ⟨c, hc, ?_⟩
  show coeff d (τ' (r f)) = r c
  rw [← b, coeff_map]
  congr 1
  exact hι (by rw [e, ← a, coeff_map])

end Desingularization.SemistableReduction.LevelIdeals
