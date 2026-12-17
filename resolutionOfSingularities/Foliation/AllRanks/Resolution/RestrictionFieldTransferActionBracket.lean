import Foliation.AllRanks.Resolution.RestrictionFieldTransfer

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

section main
variable {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {Δ' : DerivationDatum M'}
  (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank)
  (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
  (h0 : 0 < ci.numContacts) (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway)
  {v : List ℚ} (π : M →+* M') (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (DtM : Fin Δ'.rank → IntDerivation ciM.AdjoinRadicalAway)

lemma transferFieldDropFirst_actionLocal (hH : ci.ChartHypotheses Δ rfl v)
    (htact : ∀ g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ z,
      τL (ci.actionLocal Dt (ci.fieldToLocal g) z) = ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (τL z))
    (A : Fin Δ.rank → ci.AdjoinRadicalAway) (hA : τL (adaptedBasisCoordsLaurent ci hdec A (firstWeightedIndex ci h0)) = 0) (z : ci.AdjoinRadicalAway) :
    ciM.actionLocal DtM (transferFieldDropFirst ci ciM hdec h0 ρ τL A) (τL z) = τL (ci.actionLocal Dt A z) := by
  conv_rhs => rw [eq_sum_adaptedBasisCoordsLaurent_smul ci hdec A]
  rw [transferFieldDropFirst, actionLocal_finsetSum_smul_chartField, actionLocal_finsetSum_smul_chartField, _root_.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = firstWeightedIndex ci h0
  · subst hj; rw [_root_.map_mul, hA]; simp
  · rw [transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ hj, _root_.map_mul, htact _ (blowupBasisField_mem_G_firstCoordinate ci h0 hH j hj)]

lemma transferFieldDropFirst_bracketLocal (hH : ci.ChartHypotheses Δ rfl v) (hD : Δ.IsLieDatum) (hE : ci.IsActionExtension Δ rfl Dt)
    (hEM : ciM.IsActionExtension Δ' rfl DtM)
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f))
    (hbrk : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ (Δ.bracket η ζ) = Δ'.bracket (ρ η) (ρ ζ))
    (htact : ∀ g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ z,
      τL (ci.actionLocal Dt (ci.fieldToLocal g) z) = ciM.actionLocal DtM (ciM.fieldToLocal (ρ g)) (τL z))
    (A B : Fin Δ.rank → ci.AdjoinRadicalAway) (hA : τL (adaptedBasisCoordsLaurent ci hdec A (firstWeightedIndex ci h0)) = 0)
    (hB : τL (adaptedBasisCoordsLaurent ci hdec B (firstWeightedIndex ci h0)) = 0) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (ci.bracketLocal Δ rfl Dt A B) =
      ciM.bracketLocal Δ' rfl DtM (transferFieldDropFirst ci ciM hdec h0 ρ τL A) (transferFieldDropFirst ci ciM hdec h0 ρ τL B) := by
  have eL : ci.bracketLocal Δ rfl Dt A B = (Δ.baseChange ci.toAdjoinRadicalAway Dt).bracket
      (∑ i, adaptedBasisCoordsLaurent ci hdec A i • ci.fieldToLocal (blowupBasisField ci i))
      (∑ j, adaptedBasisCoordsLaurent ci hdec B j • ci.fieldToLocal (blowupBasisField ci j)) := by
    rw [← eq_sum_adaptedBasisCoordsLaurent_smul ci hdec A, ← eq_sum_adaptedBasisCoordsLaurent_smul ci hdec B]; rfl
  have eR : ciM.bracketLocal Δ' rfl DtM (transferFieldDropFirst ci ciM hdec h0 ρ τL A) (transferFieldDropFirst ci ciM hdec h0 ρ τL B) =
      (Δ'.baseChange ciM.toAdjoinRadicalAway DtM).bracket (∑ i, τL (adaptedBasisCoordsLaurent ci hdec A i) • transferredBasisField ci ciM h0 ρ i)
        (∑ j, τL (adaptedBasisCoordsLaurent ci hdec B j) • transferredBasisField ci ciM h0 ρ j) := rfl
  have hEa : ∀ V z, (Δ.baseChange ci.toAdjoinRadicalAway Dt).action V z = ci.actionLocal Dt V z := fun _ _ => rfl
  have hEa' : ∀ V z, (Δ'.baseChange ciM.toAdjoinRadicalAway DtM).action V z = ciM.actionLocal DtM V z := fun _ _ => rfl
  have hEb : ∀ V W, (Δ.baseChange ci.toAdjoinRadicalAway Dt).bracket V W = ci.bracketLocal Δ rfl Dt V W := fun _ _ => rfl
  have hEb' : ∀ V W, (Δ'.baseChange ciM.toAdjoinRadicalAway DtM).bracket V W = ciM.bracketLocal Δ' rfl DtM V W := fun _ _ => rfl
  rw [eL, eR, datum_brk_sum_smul_sum_smul, datum_brk_sum_smul_sum_smul, transferFieldDropFirst_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [transferFieldDropFirst_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [transferFieldDropFirst_sub, transferFieldDropFirst_add, transferFieldDropFirst_smul, transferFieldDropFirst_smul, transferFieldDropFirst_smul, transferFieldDropFirst_fieldToLocal_blowupBasisField, transferFieldDropFirst_fieldToLocal_blowupBasisField]
  simp only [hEa, hEa', hEb, hEb']
  by_cases hi : i = firstWeightedIndex ci h0
  · subst hi; simp [_root_.map_mul, hA, transferredBasisField_firstWeightedIndex]
  · by_cases hj : j = firstWeightedIndex ci h0
    · subst hj; simp [_root_.map_mul, hB, transferredBasisField_firstWeightedIndex]
    · have gi := blowupBasisField_mem_G_firstCoordinate ci h0 hH i hi
      have gj := blowupBasisField_mem_G_firstCoordinate ci h0 hH j hj
      rw [transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ hi, transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ hj, bracketLocal_fieldToLocal_eq_fieldToLocal_brk ci Dt hE,
        transferFieldDropFirst_fieldToLocal_of_mem_G ci ciM hdec h0 ρ τL π hsemi hH hτι _ (brk_mem_G_singleton Δ hD _ gi gj), hbrk _ gi _ gj,
        ← bracketLocal_fieldToLocal_eq_fieldToLocal_brk ciM DtM hEM, _root_.map_mul, _root_.map_mul, _root_.map_mul, htact _ gi, htact _ gj]

lemma adaptedBasisCoordsLaurent_firstWeightedIndex (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (A : Fin Δ.rank → ci.AdjoinRadicalAway) :
    adaptedBasisCoordsLaurent ci hdec A (firstWeightedIndex ci h0) = ci.actionLocal Dt A (ci.toAdjoinRadicalAway (ci.contact ⟨0, h0⟩)) := by
  conv_rhs => rw [eq_sum_adaptedBasisCoordsLaurent_smul ci hdec A]
  rw [actionLocal_finsetSum_smul_chartField]
  simp only [actionLocal_fieldToLocal_ι_eq_ι_act Δ ci Dt hE, act_blowupBasisField_firstCoordinate ci h0 hH]
  rw [Finset.sum_eq_single (firstWeightedIndex ci h0)]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma blowupBasisExponent_firstWeightedIndex (hH : ci.ChartHypotheses Δ rfl v) (ha : ci.invariant ⟨0, h0⟩ = 1) : blowupBasisExponent ci (firstWeightedIndex ci h0) = ci.denominator := by
  simp only [blowupBasisExponent, firstWeightedIndex, Fin.addCases_left]
  exact wa_zero_eq_w_of_a_eq_one hH h0 ha

include hdec in

lemma blowupCoord_firstWeightedIndex_mul_kummerRootPow (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η : Fin D1.rank → ci.chartRing) (hη : η ∈ D1.fieldsVanishingOn [⟨_, hx⟩]) :
    (η (Fin.cast h.symm (firstWeightedIndex ci h0)) : ci.AdjoinRadicalAway) * ci.radical ^ ci.denominator =
      ci.chartContact ⟨0, h0⟩ * ci.actionLocal Dt (blowupFieldOfCoords ci D1 h η) (ci.radical ^ ci.denominator) := by
  have e1 := adaptedBasisCoordsLaurent_blowupFieldOfCoords ci D1 hdec h η (firstWeightedIndex ci h0)
  rw [adaptedBasisCoordsLaurent_firstWeightedIndex ci hdec h0 Dt hH hE, blowupBasisExponent_firstWeightedIndex ci h0 hH ha, ← x'_zero_mul_radical_pow_w hH h0 ha, actionLocal_apply_mul] at e1
  have h1 : ci.actionLocal Dt (blowupFieldOfCoords ci D1 h η) (ci.chartContact ⟨0, h0⟩) = 0 := by
    have := datum_act_eq_actionLocal_blowupFieldOfCoords ci D1 Dt h hD η ⟨_, hx⟩
    rw [(mem_G_singleton_iff_act_eq_zero D1 _ η).1 hη] at this
    simpa using this.symm
  rw [h1, mul_zero, add_zero] at e1
  exact e1.symm

lemma laurentChartTransfer_firstAdaptedCoord_blowupFieldOfCoords_eq_zero (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt) (ha : ci.invariant ⟨0, h0⟩ = 1)
    (hτx : τL (ci.chartContact ⟨0, h0⟩) = 0)
    (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (hx : ci.chartContact ⟨0, h0⟩ ∈ ci.chartRing) (η : Fin D1.rank → ci.chartRing) (hη : η ∈ D1.fieldsVanishingOn [⟨_, hx⟩]) :
    τL (adaptedBasisCoordsLaurent ci hdec (blowupFieldOfCoords ci D1 h η) (firstWeightedIndex ci h0)) = 0 := by
  rw [adaptedBasisCoordsLaurent_blowupFieldOfCoords, blowupBasisExponent_firstWeightedIndex ci h0 hH ha, blowupCoord_firstWeightedIndex_mul_kummerRootPow ci hdec h0 Dt hH hE ha D1 h hD hx η hη, _root_.map_mul, hτx,
    zero_mul]

lemma hasDegree_fieldRestriction (hs : Function.Surjective π) (hJ : ∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π)
    (hact : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f))
    (g : Fin Δ.rank → M) (hg : g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩]) (d : ℚ) (hd : Δ.HasDegree ci.reesIdeal g d) :
    Δ'.HasDegree ciM.reesIdeal (ρ g) d := by
  intro e y hy
  rw [hJ] at hy ⊢
  rw [Ideal.mem_map_iff_of_surjective π hs] at hy
  obtain ⟨y0, hy0, rfl⟩ := hy
  rw [hact g hg]
  exact Ideal.mem_map_of_mem π (hd e y0 hy0)

lemma transferFieldDropFirst_blowupFieldOfCoords_mem_chartFields {v' : List ℚ} (hH : ci.ChartHypotheses Δ rfl v) (hHM : ciM.ChartHypotheses Δ' rfl v')
    (hw : ciM.denominator = ci.denominator) (hs : Function.Surjective π) (hJ : ∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π)
    (hact : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f))
    (hτs : τL ci.radical = ciM.radical) (hmaps : ∀ m ∈ ci.chartRing, τL m ∈ ciM.chartRing)
    (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank) (η : Fin D1.rank → ci.chartRing) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η) ∈ ciM.chartFields := by
  rw [transferFieldDropFirst_blowupFieldOfCoords]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j = firstWeightedIndex ci h0
  · rw [hj, transferredBasisField_firstWeightedIndex, smul_zero]; exact zero_mem _
  · rw [transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ hj, _root_.map_mul, _root_.map_pow, hτs, mul_smul]
    have hd : Δ'.HasDegree ciM.reesIdeal (ρ (blowupBasisField ci j)) ((blowupBasisExponent ci j : ℚ) / ciM.denominator) := by
      rw [hw]
      exact hasDegree_fieldRestriction ci ciM h0 ρ π hs hJ hact _ (blowupBasisField_mem_G_firstCoordinate ci h0 hH j hj) _ (hasDegree_blowupBasisField hH j)
    have hm := kummerRootPowSmulField_mem_chartFields_of_hasDegree hHM (blowupBasisExponent ci j) _ hd
    have e : ciM.radical ^ blowupBasisExponent ci j • ciM.fieldToLocal (ρ (blowupBasisField ci j)) = kummerRootPowSmulField ciM (blowupBasisExponent ci j) (ρ (blowupBasisField ci j)) := by
      funext i; simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal]
    rw [e]
    have := Submodule.smul_mem ciM.chartFields (⟨τL _, hmaps _ (η (Fin.cast h.symm j)).2⟩ : ciM.chartRing) hm
    rwa [smul_chartRing_eq_coe_smul] at this

end main

end

end Foliation.AllRanks.Resolution

end
