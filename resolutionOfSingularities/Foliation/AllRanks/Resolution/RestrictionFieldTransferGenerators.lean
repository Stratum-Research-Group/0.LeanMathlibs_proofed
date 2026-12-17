import Foliation.AllRanks.Resolution.RestrictionFieldTransferActionBracket

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

set_option synthInstance.maxHeartbeats 150000 in
lemma blowupFieldOfCoords_sum_smul {N : Type*} [CommRing N] {E : DerivationDatum N} (c : BlowupChartData N E.rank) (D : DerivationDatum c.chartRing)
    (h : D.rank = c.numContacts + c.complementRank) {ι : Type*} (s : Finset ι) (u : ι → c.chartRing) (η : ι → Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h (∑ i ∈ s, (u i • η i : Fin D.rank → c.chartRing)) = ∑ i ∈ s, (u i : c.AdjoinRadicalAway) • blowupFieldOfCoords c D h (η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blowupFieldOfCoords_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, blowupFieldOfCoords_add, blowupFieldOfCoords_smul, ih]

lemma act_piSingle_one_eq_D' {N : Type*} [CommRing N] (E : DerivationDatum N) (i : Fin E.rank) (f : N) :
    E.action (Pi.single i 1) f = E.derivation i f := by
  simp [DerivationDatum.action, Pi.single_apply]

section lift
variable {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {Δ' : DerivationDatum M'}
  (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank)
  (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
  (h0 : 0 < ci.numContacts) (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway)
  {v v' : List ℚ} (π : M →+* M')

include hdec in
lemma adaptedBasisCoords_castAdd_eq_act_x (hH : ci.ChartHypotheses Δ rfl v) (g : Fin Δ.rank → M) (l : Fin ci.numContacts) :
    adaptedBasisCoords ci hdec g (Fin.castAdd ci.complementRank l) = Δ.action g (ci.contact l) := by
  conv_rhs => rw [eq_sum_adaptedBasisCoords_smul ci hdec g]
  rw [act_sum_left]
  simp only [act_smul_left]
  rw [Finset.sum_eq_single (Fin.castAdd ci.complementRank l)]
  · simp [blowupBasisField, hyp_act_Y_x_eq_ite hH]
  · intro b _ hb
    revert hb
    refine Fin.addCases (fun m => ?_) (fun t => ?_) b <;> intro hb
    · simp only [blowupBasisField, Fin.addCases_left, hyp_act_Y_x_eq_ite hH]
      rw [if_neg (fun hml => hb (by rw [hml])), mul_zero]
    · simp [blowupBasisField, hyp_act_β_x_eq_zero hH]
  · simp

lemma exists_transferFieldDropFirst_blowupFieldOfCoords_eq_chartBasis (hH : ci.ChartHypotheses Δ rfl v) (hHM : ciM.ChartHypotheses Δ' rfl v') (hw : ciM.denominator = ci.denominator)
    (hs : Function.Surjective π) (hJ : ∀ e, ciM.reesIdeal e = (ci.reesIdeal e).map π)
    (hact : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f, Δ'.action (ρ η) (π f) = π (Δ.action η f))
    (honto : ∀ η' : Fin Δ'.rank → M', ∃ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = η')
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f)) (hτs : τL ci.radical = ciM.radical)
    (hτsp : ∀ n, τL (ci.radicalZpow n) = ciM.radicalZpow n)
    (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank) (j' : Fin (ciM.numContacts + ciM.complementRank)) :
    ∃ η0 : Fin D1.rank → ci.chartRing, transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η0) = ciM.chartBasis j' := by
  obtain ⟨gg, hgg, hρg⟩ := honto (blowupBasisField ciM j')
  have hw1 : 1 ≤ ci.denominator := hyp_one_le_weight hH
  have hY : ∀ l : Fin ci.numContacts, ∃ jl : M,
      jl ∈ ci.reesIdeal ((((ci.scaledWeight l : ℤ) - (blowupBasisExponent ciM j' : ℤ) : ℤ) : ℚ) / ci.denominator) ∧
      π jl = π (adaptedBasisCoords ci hdec gg (Fin.castAdd ci.complementRank l)) := by
    intro l
    have e1 := adaptedBasisCoords_castAdd_eq_act_x ci hdec hH gg l
    have hxl : π (ci.contact l) ∈ ciM.reesIdeal ((ci.scaledWeight l : ℚ) / ciM.denominator) := by
      rw [hJ, hw]; exact Ideal.mem_map_of_mem π (hyp_x_mem_Jr_wa_div_weight hH l)
    have h2 := hasDegree_blowupBasisField hHM j' _ _ hxl
    rw [hJ, Ideal.mem_map_iff_of_surjective π hs] at h2
    obtain ⟨jl, hjl, hjlπ⟩ := h2
    refine ⟨jl, ?_, ?_⟩
    · convert hjl using 2
      rw [hw]; push_cast; ring
    · rw [hjlπ, e1, ← hρg, hact gg hgg]
  choose jl hjl hjlπ using hY
  have memY : ∀ l, ci.toAdjoinRadicalAway (jl l) * ci.radicalZpow ((blowupBasisExponent ciM j' : ℤ) - ci.scaledWeight l) ∈ ci.chartRing := by
    intro l
    have := BlowupChartRing.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw1 (hjl l)
    rwa [neg_sub] at this
  have memβ : ∀ t, ci.radical ^ blowupBasisExponent ciM j' * ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec gg (Fin.natAdd ci.numContacts t)) ∈ ci.chartRing :=
    fun t => mul_mem (pow_mem ci.radical_mem_chartRing _) (BlowupChartRing.ι_mem ci _)
  let η0' : Fin (ci.numContacts + ci.complementRank) → ci.chartRing := Fin.addCases (fun l => ⟨_, memY l⟩) (fun t => ⟨_, memβ t⟩)
  refine ⟨fun i => η0' (Fin.cast h i), ?_⟩
  have key : ∀ j, j ≠ firstWeightedIndex ci h0 → τL (((η0' j : ci.chartRing) : ci.AdjoinRadicalAway) * ci.radical ^ blowupBasisExponent ci j) =
      ciM.radical ^ blowupBasisExponent ciM j' * τL (ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec gg j)) := by
    intro j
    refine Fin.addCases (fun l => ?_) (fun t => ?_) j <;> intro _
    · have hbe : blowupBasisExponent ci (Fin.castAdd ci.complementRank l) = ci.scaledWeight l := by simp [blowupBasisExponent]
      simp only [η0', Fin.addCases_left]
      rw [hbe, ← BlowupChartRing.radicalZpow_natCast ci (ci.scaledWeight l), mul_assoc, ← BlowupChartRing.radicalZpow_add,
        show ((blowupBasisExponent ciM j' : ℤ) - ci.scaledWeight l) + (ci.scaledWeight l : ℤ) = (blowupBasisExponent ciM j' : ℤ) by ring,
        _root_.map_mul, hτι, hτι, hτsp, hjlπ l, BlowupChartRing.radicalZpow_natCast]
      ring
    · have hbe : blowupBasisExponent ci (Fin.natAdd ci.numContacts t) = 0 := by simp [blowupBasisExponent]
      simp only [η0', Fin.addCases_right]
      rw [hbe, pow_zero, mul_one, _root_.map_mul, _root_.map_pow, hτs]
  have e2 : ciM.chartBasis j' = ciM.radical ^ blowupBasisExponent ciM j' • transferFieldDropFirst ci ciM hdec h0 ρ τL (ci.fieldToLocal gg) := by
    rw [transferFieldDropFirst_fieldToLocal_of_mem_G ci ciM hdec h0 ρ τL π hsemi hH hτι gg hgg, hρg, chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField]
  have e3 : transferFieldDropFirst ci ciM hdec h0 ρ τL (ci.fieldToLocal gg) =
      ∑ j, τL (ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec gg j)) • transferredBasisField ci ciM h0 ρ j := by
    conv_lhs => rw [eq_sum_adaptedBasisCoords_smul ci hdec gg]
    rw [fieldToLocal_finsetSum_smul, transferFieldDropFirst_sum_smul_blowupBasisField]
  rw [transferFieldDropFirst_blowupFieldOfCoords, e2, e3, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  by_cases hj : j = firstWeightedIndex ci h0
  · rw [hj, transferredBasisField_firstWeightedIndex, smul_zero, smul_zero]
  · rw [show Fin.cast h (Fin.cast h.symm j) = j from rfl, key j hj]

include hdec in

lemma eq_zero_of_sum_smul_transferredBasisField_eq_zero (hH : ci.ChartHypotheses Δ rfl v) (hs : Function.Surjective π)
    (hker : RingHom.ker π = Ideal.span {ci.contact ⟨0, h0⟩})
    (honto : ∀ η' : Fin Δ'.rank → M', ∃ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = η')
    (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
      ρ (f • η + ζ) = π f • ρ η + ρ ζ)
    (hkerρ : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ρ η = 0 ↔ ∃ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], η = ci.contact ⟨0, h0⟩ • ζ)
    (c : Fin (ci.numContacts + ci.complementRank) → ciM.AdjoinRadicalAway) (hc : ∑ j, c j • transferredBasisField ci ciM h0 ρ j = 0)
    (j : Fin (ci.numContacts + ci.complementRank)) (hj : j ≠ firstWeightedIndex ci h0) : c j = 0 := by
  have hπx : π (ci.contact ⟨0, h0⟩) = 0 := by
    rw [← RingHom.mem_ker, hker]; exact Ideal.mem_span_singleton_self _
  let vv : {j : Fin (ci.numContacts + ci.complementRank) // j ≠ firstWeightedIndex ci h0} → Fin Δ'.rank → M' := fun j => ρ (blowupBasisField ci j.1)
  have hli : LinearIndependent M' vv := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hlift : ∀ i, ∃ a, π a = g i := fun i => hs (g i)
    choose gt hgt using hlift
    have hsum : ρ (∑ i, gt i • blowupBasisField ci i.1) = 0 := by
      rw [fieldRestriction_sum_smul_of_semilinear ci h0 ρ π hsemi _ _ _ (fun i _ => blowupBasisField_mem_G_firstCoordinate ci h0 hH i.1 i.2)]
      simp only [hgt]
      exact hg
    obtain ⟨ζ, hζ, hζe⟩ := (hkerρ _ (sum_smul_mem_G_singleton Δ _ _ _ _ (fun i _ => blowupBasisField_mem_G_firstCoordinate ci h0 hH i.1 i.2))).1 hsum
    let C : Fin (ci.numContacts + ci.complementRank) → M := fun j => if hj : j = firstWeightedIndex ci h0 then 0 else gt ⟨j, hj⟩
    have hC : ∑ i, gt i • blowupBasisField ci i.1 = ∑ j, C j • blowupBasisField ci j := by
      rw [← Finset.sum_erase Finset.univ (a := firstWeightedIndex ci h0) (f := fun j => C j • blowupBasisField ci j)
        (by simp [C])]
      rw [Finset.sum_subtype (Finset.univ.erase (firstWeightedIndex ci h0)) (p := fun j => j ≠ firstWeightedIndex ci h0) (by simp)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [C, i.2]
    have hcd1 : adaptedBasisCoords ci hdec (ci.contact ⟨0, h0⟩ • ζ) = fun j => ci.contact ⟨0, h0⟩ * adaptedBasisCoords ci hdec ζ j := by
      apply adaptedBasisCoords_eq_of_eq_sum
      conv_lhs => rw [eq_sum_adaptedBasisCoords_smul ci hdec ζ]
      rw [Finset.smul_sum]
      simp only [smul_smul]
    have hcd2 : adaptedBasisCoords ci hdec (ci.contact ⟨0, h0⟩ • ζ) = C := by
      rw [← hζe, hC]; exact adaptedBasisCoords_eq_of_eq_sum ci hdec _ C rfl
    have := congrFun (hcd2.symm.trans hcd1) i.1
    simp only [C, dif_neg i.2] at this
    rw [← hgt, this, _root_.map_mul, hπx, zero_mul]
  have hsp : ⊤ ≤ Submodule.span M' (Set.range vv) := by
    intro η' _
    obtain ⟨gg, hgg, rfl⟩ := honto η'
    have hz : adaptedBasisCoords ci hdec gg (firstWeightedIndex ci h0) = 0 := by
      rw [adaptedBasisCoords_firstWeightedIndex ci hdec h0 hH]; exact (mem_G_singleton_iff_act_eq_zero Δ _ _).1 hgg
    have e2 : gg = ∑ j ∈ Finset.univ.erase (firstWeightedIndex ci h0), adaptedBasisCoords ci hdec gg j • blowupBasisField ci j := by
      rw [Finset.sum_erase _ (by rw [hz, zero_smul])]; exact eq_sum_adaptedBasisCoords_smul ci hdec gg
    rw [e2, fieldRestriction_sum_smul_of_semilinear ci h0 ρ π hsemi _ _ _ (fun j hj => blowupBasisField_mem_G_firstCoordinate ci h0 hH j (Finset.ne_of_mem_erase hj))]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨⟨j, Finset.ne_of_mem_erase hj⟩, rfl⟩)
  have hsum' : ∑ i, c i.1 • (fun m => ciM.toAdjoinRadicalAway (vv i m)) = 0 := by
    rw [← hc, ← Finset.sum_erase Finset.univ (a := firstWeightedIndex ci h0) (f := fun j => c j • transferredBasisField ci ciM h0 ρ j)
      (by simp [transferredBasisField_firstWeightedIndex]),
      Finset.sum_subtype (Finset.univ.erase (firstWeightedIndex ci h0)) (p := fun j => j ≠ firstWeightedIndex ci h0) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ i.2]
    rfl
  exact coeff_eq_zero_of_sum_smul_map_basis_eq_zero ciM.toAdjoinRadicalAway vv hli hsp (fun i => c i.1) hsum' ⟨j, hj⟩

end lift

end

end Foliation.AllRanks.Resolution

end
