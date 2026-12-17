import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

variable (p : ℕ) [Fact p.Prime]

theorem inValuationClosure_singleton_of_mem {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {a : Ω} {S : Set Ω} (h : a ∈ S) :
    InValuationClosure w {a} S := by
  intro x hx ε hε
  rw [Set.mem_singleton_iff] at hx
  refine ⟨a, h, ?_⟩
  rw [hx, sub_self, map_zero]
  exact hε

theorem isPBasis_comp_equivFin_symm {R : Type u} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R)
    (h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i : Fin (Fintype.card ι) => t ((Fintype.equivFin ι).symm i)) :=
  isPBasis_comp_equiv _ h

theorem le_one_of_mem_centerRing {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (D : Subalgebra κ Ω)
    (hD : ∀ x ∈ D, w x ≤ 1) : ∀ x ∈ centerLocalizationSubring w D, w x ≤ 1 := by
  rintro _ ⟨g, hg, h, _, hw, rfl⟩
  rw [map_div₀, hw, div_one]
  exact hD g hg

def subfieldToCenterLocalization {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (D : Subalgebra κ Ω)
    : κ →+* centerLocalizationSubring w D where
  toFun a := ⟨(a : Ω), (a : Ω), D.algebraMap_mem a, 1, D.one_mem, by simp, by simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

set_option maxHeartbeats 1000000 in
theorem changeOfGroundFieldOfPBasisLemmas_of_conjuncts (h1 : ExistsCenterSubalgebraAdaptedPBasis.{u} p) (h2 : ExistsTrivialSubfieldLiftOfCenterResidue.{u} p) (h3 : MutuallyDenseSameRatRankAndPBases.{u} p)
    (h4 : ThickPBasisTransferToClosure.{u} p) (h5 : IsPBasisOfPIndepCardEq.{u} p) (h6 : ResTrdegEqOfResiduallyIndep.{u} p) (h7 : CoefficientFieldExchange.{u} p) :
    ChangeOfGroundFieldOfPBasisLemmas.{u} p := by
  intro hLA _hLN hNA hPF hFP hFO _hU Ω _ _ _ w hc κ L hκ hL ht hpos
  obtain ⟨D, ρ₀, d₁, a, b, c, d, M, sI, W, x', s', t'', hDfg, hDL, hρ₀, hρ₀b, hRPI, htB, htw, hRPB, hVPB,
    hWind, hWalg, htr, hrt⟩ := h1 hFP hPF Ω w hc κ L hκ hL ht
  have hu : ∀ i, ((Sum.elim sI s' i : L) : Ω) ∈ centerLocalizationSubring w D := fun i => (hRPI.1 i).1
  obtain ⟨κ', ι₀, ρ, hρ, hsurj, hker, hmove, hfix, hκ'B, hκ'cl, hκ'triv⟩ :=
    h2 hLA Ω w hc κ L D hDfg hDL ρ₀ hρ₀ hρ₀b _ hu hRPI
  have hκtriv : ∀ c : κ, c ≠ 0 → w (c : Ω) = 1 := fun c hc0 => hL.2.1 c hc0
  let jκ := subfieldToCenterLocalization w D
  let ι : κ →+* κ' := ι₀.comp jκ
  have hι : ∀ a : κ, w (((ι a : κ') : Ω) - (a : Ω)) ≤ ρ := fun a => hmove (jκ a)
  let T : Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) → L :=
    Sum.elim sI (Sum.elim W (Sum.elim x' (Sum.elim s' t'')))
  let e0 : Fin b ⊕ (Fin c ⊕ Fin M) ≃ Fin (b + (c + M)) :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv
  let t₀ : Fin (b + (c + M)) → Ω := fun j => ((Sum.elim W (Sum.elim x' t'') (e0.symm j) : L) : Ω)
  have ht₀ : ∀ j, t₀ (e0 j) = ((Sum.elim W (Sum.elim x' t'') j : L) : Ω) := fun j => by
    simp only [t₀, Equiv.symm_apply_apply]
  have hmemAdj : ∀ j, ((T j : L) : Ω) ∈ IntermediateField.adjoin κ' (Set.range t₀) := by
    intro j
    rcases j with i | i | i | i | i
    · have := hfix (Sum.inl i)
      simp only [Sum.elim_inl] at this
      show ((sI i : L) : Ω) ∈ _
      rw [← this]
      exact IntermediateField.algebraMap_mem _ _
    · apply IntermediateField.subset_adjoin
      exact ⟨e0 (Sum.inl i), by rw [ht₀]; rfl⟩
    · apply IntermediateField.subset_adjoin
      exact ⟨e0 (Sum.inr (Sum.inl i)), by rw [ht₀]; rfl⟩
    · have := hfix (Sum.inr i)
      simp only [Sum.elim_inr] at this
      show ((s' i : L) : Ω) ∈ _
      rw [← this]
      exact IntermediateField.algebraMap_mem _ _
    · apply IntermediateField.subset_adjoin
      exact ⟨e0 (Sum.inr (Sum.inr i)), by rw [ht₀]; rfl⟩
  let N := Fintype.card (Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))))
  let eN := Fintype.equivFin (Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))))
  let τ : Fin N → L := fun i => T (eN.symm i)
  have hτB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ := isPBasis_comp_equivFin_symm p T htB
  have ht₀L : ∀ i, InValuationClosure w {t₀ i} (L : Set Ω) := fun i => inValuationClosure_singleton_of_mem w (SetLike.coe_mem _)
  have hτcl : ∀ i, InValuationClosure w {((τ i : L) : Ω)} (IntermediateField.adjoin κ' (Set.range t₀) : Set Ω) :=
    fun i => inValuationClosure_singleton_of_mem w (hmemAdj _)
  obtain ⟨y, hyint, _hysep, hcl1, hcl2⟩ :=
    hNA Ω w hc κ L hκ hL κ' ι ρ hρ hι hκ'triv hκ'cl t₀ τ hτB ht₀L hτcl
  set L' := IntermediateField.adjoin κ' (insert y (Set.range t₀)) with hL'
  have hle : IntermediateField.adjoin κ' (Set.range t₀) ≤ L' :=
    IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  let T' : Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) → L' := fun j => ⟨(T j : Ω), hle (hmemAdj j)⟩
  obtain ⟨hindep, hthick⟩ := h4 Ω w κ κ' L L' hcl2 ht T T' (fun _ => rfl) htB
  have hpdeg : HasPDegree p κ' (a + d) :=
    ⟨fun i => ι₀ ⟨_, hu (finSumFinEquiv.symm i)⟩, isPBasis_comp_equiv finSumFinEquiv.symm hκ'B⟩
  have hcard : Fintype.card (Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M)))) = (a + d) + (b + (c + M)) := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨hTB', htr', hEssFiniteType⟩ := h5 hPF hFP Ω κ' t₀ y hpdeg hyint T' hindep hcard
  have hFF' : IsFFinite κ' p := hFO κ' (a + d) hpdeg
  obtain ⟨hrr, htrans⟩ := h3 Ω w κ κ' L L' hcl1 hcl2
  let sI'' : Fin a → κ' := fun i => ι₀ ⟨_, hu (Sum.inl i)⟩
  let s'' : Fin d → κ' := fun i => ι₀ ⟨_, hu (Sum.inr i)⟩
  let W'' : Fin b → L' := fun i => T' (Sum.inr (Sum.inl i))
  let x'' : Fin c → L' := fun i => T' (Sum.inr (Sum.inr (Sum.inl i)))
  let t''' : Fin M → L' := fun i => T' (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
  have hsI : ∀ i, ((sI'' i : κ') : Ω) = ((sI i : L) : Ω) := fun i => hfix (Sum.inl i)
  have hs' : ∀ i, ((s'' i : κ') : Ω) = ((s' i : L) : Ω) := fun i => hfix (Sum.inr i)
  have hNormEq : (Sum.elim (fun i => algebraMap κ' L' (sI'' i))
      (Sum.elim W'' (Sum.elim x'' (Sum.elim (fun i => algebraMap κ' L' (s'' i)) t''')))) = T' := by
    funext j
    apply Subtype.ext
    rcases j with i | i | i | i | i
    · exact hsI i
    · rfl
    · rfl
    · exact hs' i
    · rfl
  have hκ'PB : IsPBasis p (Sum.elim sI'' s'') := by
    have : Sum.elim sI'' s'' = fun i => ι₀ ⟨_, hu i⟩ := by
      funext i; rcases i with i | i <;> rfl
    rw [this]; exact hκ'B
  have hAball : ∀ x ∈ centerLocalizationSubring w D, w x ≤ 1 := le_one_of_mem_centerRing w D (fun x hx => (hDL x hx).2)
  obtain ⟨hResiduesAlgIndep, hrt'⟩ := h6 Ω w (centerLocalizationSubring w D) hAball κ' ι₀ hsurj (fun y => lt_of_le_of_lt (hmove y) hρ)
    hκ'triv (L : Set Ω) L' hcl2 W'' hWind hWalg
  have hRes : IsResiduePBasis p (Desingularization.restrict w L') (Sum.elim (fun i => algebraMap κ' L' (sI'' i)) W'') := by
    refine ((htrans (Sum.elim sI W) _ ?_).1 hRPB)
    intro j; rcases j with i | i
    · exact (hsI i).symm
    · rfl
  have hVal : IsValueGroupModPBasis p (Desingularization.restrict w L') x'' := (htrans x' x'' (fun _ => rfl)).2 hVPB
  have hNorm : IsNormalized p w κ' L' :=
    ⟨a, b, c, d, M, sI'', W'', x'', s'', t''', by rw [hNormEq]; exact hTB', hκ'PB, hRes, hVal, hResiduesAlgIndep⟩
  have hVFF' : Desingularization.IsRankOneFunctionFieldValuation κ' (Desingularization.restrict w L') := by
    refine ⟨hEssFiniteType, fun c hc0 => hκ'triv c hc0, ?_⟩
    obtain ⟨x, hx0, hx1⟩ := hL.2.2
    have hxpos : 0 < w (x : Ω) := by
      rcases eq_or_ne (w (x : Ω)) 0 with h | h
      · exact absurd h hx0
      · exact pos_iff_ne_zero.mpr h
    obtain ⟨z, hz, hxz⟩ := hcl1 (x : Ω) x.2 (w (x : Ω)) hxpos
    have hzx : w z = w (x : Ω) := by
      have := Valuation.map_eq_of_sub_lt w (x := (x : Ω)) (y := z)
        (by rw [← Valuation.map_neg, neg_sub]; exact hxz)
      exact this
    exact ⟨⟨z, hz⟩, by show w z ≠ 0; rw [hzx]; exact hx0, by show w z ≠ 1; rw [hzx]; exact hx1⟩
  have hthick' : IsThick p (Desingularization.restrict w L') := hthick hTB'
  have hposL : Desingularization.rationalRank (Desingularization.restrict w L) + (d₁ + b) < d₁ + b + c + M := by
    have := hpos
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank at this
    rw [htr, hrt] at this
    exact_mod_cast this
  have hpos' : Desingularization.LogResolution.LocalMonomialization.HasPosCorank w L' := by
    unfold Desingularization.LogResolution.LocalMonomialization.HasPosCorank
    rw [htr', hrt', ← hrr]
    exact_mod_cast (by omega : _root_.Desingularization.rationalRank (_root_.Desingularization.restrict w L) + b < b + (c + M))
  have htrle : Algebra.trdeg κ' L' ≤ Algebra.trdeg κ L := by
    rw [htr', htr]
    exact_mod_cast (by omega : b + (c + M) ≤ d₁ + b + c + M)
  obtain ⟨hdir1, hdir2⟩ := h7 Ω w κ L hκtriv D hDfg hDL ρ₀ hρ₀ hρ₀b κ' ι₀ ρ hρ hsurj hker hmove hκ'triv L'
  let τ' : Fin N → L' := fun i => T' (eN.symm i)
  have hτ'B : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p τ' := isPBasis_comp_equivFin_symm p T' hTB'
  refine ⟨κ', L', hFF', hVFF', hthick', hNorm, hpos', htrle, hcl1, hcl2, ⟨⟨hκ, hFF', hL, hVFF', hcl1, hcl2,
    N, τ, τ', fun i => ⟨rfl, htw _⟩, hτB, hτ'B⟩, hdir1, hdir2⟩, ht, hthick'⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange
