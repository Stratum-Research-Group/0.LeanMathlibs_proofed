import Foliation.AllRanks.Resolution.BlowupBasisCoordinateMaps

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

lemma actionLocal_finsetSum_smul_chartField {N : Type*} [CommRing N] {r : ℕ} (c : BlowupChartData N r) (Dc : Fin r → IntDerivation c.AdjoinRadicalAway)
    {ι : Type*} (s : Finset ι) (a : ι → c.AdjoinRadicalAway) (V : ι → Fin r → c.AdjoinRadicalAway) (z : c.AdjoinRadicalAway) :
    c.actionLocal Dc (∑ i ∈ s, a i • V i) z = ∑ i ∈ s, a i * c.actionLocal Dc (V i) z := by
  unfold BlowupChartData.actionLocal
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma bracketLocal_fieldToLocal_eq_fieldToLocal_brk {N : Type*} [CommRing N] {E : DerivationDatum N} (c : BlowupChartData N E.rank) (Dc : Fin E.rank → IntDerivation c.AdjoinRadicalAway)
    (hE : c.IsActionExtension E rfl Dc) (g g' : Fin E.rank → N) :
    c.bracketLocal E rfl Dc (c.fieldToLocal g) (c.fieldToLocal g') = c.fieldToLocal (E.bracket g g') := by
  funext k
  simp only [BlowupChartData.bracketLocal, BlowupChartData.fieldToLocal, DerivationDatum.bracket, actionLocal_fieldToLocal_ι_eq_ι_act E c Dc hE, Fin.cast_eq_self,
    _root_.map_add, _root_.map_sub, _root_.map_sum, _root_.map_mul]

lemma mem_G_singleton_iff_act_eq_zero {N : Type*} [CommRing N] (E : DerivationDatum N) (x : N) (η : Fin E.rank → N) :
    η ∈ E.fieldsVanishingOn [x] ↔ E.action η x = 0 := by
  simp [DerivationDatum.fieldsVanishingOn]

lemma zero_mem_G_singleton {N : Type*} [CommRing N] (E : DerivationDatum N) (x : N) : (0 : Fin E.rank → N) ∈ E.fieldsVanishingOn [x] := by
  rw [mem_G_singleton_iff_act_eq_zero, act_zero_left]

lemma add_mem_G_singleton {N : Type*} [CommRing N] (E : DerivationDatum N) (x : N) {η ζ : Fin E.rank → N}
    (hη : η ∈ E.fieldsVanishingOn [x]) (hζ : ζ ∈ E.fieldsVanishingOn [x]) : η + ζ ∈ E.fieldsVanishingOn [x] := by
  rw [mem_G_singleton_iff_act_eq_zero] at *
  rw [act_add_left, hη, hζ, add_zero]

lemma smul_mem_G_singleton {N : Type*} [CommRing N] (E : DerivationDatum N) (x : N) (f : N) {η : Fin E.rank → N}
    (hη : η ∈ E.fieldsVanishingOn [x]) : f • η ∈ E.fieldsVanishingOn [x] := by
  rw [mem_G_singleton_iff_act_eq_zero] at *
  rw [act_smul_left, hη, mul_zero]

lemma sum_smul_mem_G_singleton {N : Type*} [CommRing N] (E : DerivationDatum N) (x : N) {ι : Type*} (s : Finset ι) (f : ι → N)
    (η : ι → Fin E.rank → N) (hη : ∀ i ∈ s, η i ∈ E.fieldsVanishingOn [x]) : ∑ i ∈ s, f i • η i ∈ E.fieldsVanishingOn [x] := by
  rw [mem_G_singleton_iff_act_eq_zero, act_sum_left]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [act_smul_left, (mem_G_singleton_iff_act_eq_zero E x _).1 (hη i hi), mul_zero]

lemma brk_mem_G_singleton {N : Type*} [CommRing N] (E : DerivationDatum N) (hD : E.IsLieDatum) (x : N) {η ζ : Fin E.rank → N}
    (hη : η ∈ E.fieldsVanishingOn [x]) (hζ : ζ ∈ E.fieldsVanishingOn [x]) : E.bracket η ζ ∈ E.fieldsVanishingOn [x] := by
  rw [mem_G_singleton_iff_act_eq_zero] at *
  rw [hD.2.2, hη, hζ, act_zero_right, act_zero_right, sub_zero]

section psi
variable {M M' : Type u} [CommRing M] [CommRing M'] {Δ : DerivationDatum M} {Δ' : DerivationDatum M'}
  (ci : BlowupChartData M Δ.rank) (ciM : BlowupChartData M' Δ'.rank)
  (hdec : ∀ η : Fin Δ.rank → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)
  (h0 : 0 < ci.numContacts) (ρ : (Fin Δ.rank → M) → (Fin Δ'.rank → M')) (τL : ci.AdjoinRadicalAway →+* ciM.AdjoinRadicalAway)

def firstWeightedIndex : Fin (ci.numContacts + ci.complementRank) := Fin.castAdd ci.complementRank ⟨0, h0⟩

def transferredBasisField (j : Fin (ci.numContacts + ci.complementRank)) : Fin Δ'.rank → ciM.AdjoinRadicalAway :=
  if j = firstWeightedIndex ci h0 then 0 else ciM.fieldToLocal (ρ (blowupBasisField ci j))

lemma transferredBasisField_firstWeightedIndex : transferredBasisField ci ciM h0 ρ (firstWeightedIndex ci h0) = 0 := by simp [transferredBasisField]

lemma transferredBasisField_of_ne_firstWeightedIndex {j : Fin (ci.numContacts + ci.complementRank)} (hj : j ≠ firstWeightedIndex ci h0) :
    transferredBasisField ci ciM h0 ρ j = ciM.fieldToLocal (ρ (blowupBasisField ci j)) := by simp [transferredBasisField, hj]

def transferFieldDropFirst (A : Fin Δ.rank → ci.AdjoinRadicalAway) : Fin Δ'.rank → ciM.AdjoinRadicalAway :=
  ∑ j, τL (adaptedBasisCoordsLaurent ci hdec A j) • transferredBasisField ci ciM h0 ρ j

lemma transferFieldDropFirst_add (A B : Fin Δ.rank → ci.AdjoinRadicalAway) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (A + B) = transferFieldDropFirst ci ciM hdec h0 ρ τL A + transferFieldDropFirst ci ciM hdec h0 ρ τL B := by
  simp only [transferFieldDropFirst, adaptedBasisCoordsLaurent_add, _root_.map_add, add_smul, Finset.sum_add_distrib]

lemma transferFieldDropFirst_sub (A B : Fin Δ.rank → ci.AdjoinRadicalAway) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (A - B) = transferFieldDropFirst ci ciM hdec h0 ρ τL A - transferFieldDropFirst ci ciM hdec h0 ρ τL B := by
  simp only [transferFieldDropFirst, adaptedBasisCoordsLaurent_sub, _root_.map_sub, sub_smul, Finset.sum_sub_distrib]

lemma transferFieldDropFirst_smul (c : ci.AdjoinRadicalAway) (A : Fin Δ.rank → ci.AdjoinRadicalAway) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (c • A) = τL c • transferFieldDropFirst ci ciM hdec h0 ρ τL A := by
  simp only [transferFieldDropFirst, adaptedBasisCoordsLaurent_smul, _root_.map_mul, mul_smul, Finset.smul_sum]

lemma transferFieldDropFirst_zero : transferFieldDropFirst ci ciM hdec h0 ρ τL 0 = 0 := by
  simp [transferFieldDropFirst, adaptedBasisCoordsLaurent_zero]

lemma transferFieldDropFirst_sum {α : Type*} (s : Finset α) (A : α → Fin Δ.rank → ci.AdjoinRadicalAway) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (∑ a ∈ s, A a) = ∑ a ∈ s, transferFieldDropFirst ci ciM hdec h0 ρ τL (A a) := by
  simp only [transferFieldDropFirst, adaptedBasisCoordsLaurent_sum, _root_.map_sum, Finset.sum_smul]
  rw [Finset.sum_comm]

lemma transferFieldDropFirst_fieldToLocal_blowupBasisField (j : Fin (ci.numContacts + ci.complementRank)) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (ci.fieldToLocal (blowupBasisField ci j)) = transferredBasisField ci ciM h0 ρ j := by
  simp only [transferFieldDropFirst, adaptedBasisCoordsLaurent_fieldToLocal_blowupBasisField]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma transferFieldDropFirst_sum_smul_blowupBasisField (a : Fin (ci.numContacts + ci.complementRank) → ci.AdjoinRadicalAway) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (∑ j, a j • ci.fieldToLocal (blowupBasisField ci j)) = ∑ j, τL (a j) • transferredBasisField ci ciM h0 ρ j := by
  rw [transferFieldDropFirst_sum]
  simp only [transferFieldDropFirst_smul, transferFieldDropFirst_fieldToLocal_blowupBasisField]

lemma transferFieldDropFirst_blowupFieldOfCoords (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank) (η : Fin D1.rank → ci.chartRing) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (blowupFieldOfCoords ci D1 h η) =
      ∑ j, τL ((η (Fin.cast h.symm j) : ci.AdjoinRadicalAway) * ci.radical ^ blowupBasisExponent ci j) • transferredBasisField ci ciM h0 ρ j := by
  rw [blowupFieldOfCoords_eq_sum_radical_pow_smul, transferFieldDropFirst_sum_smul_blowupBasisField]

section hyp
variable {v : List ℚ} (π : M →+* M')

lemma act_blowupBasisField_firstCoordinate (hH : ci.ChartHypotheses Δ rfl v) (j : Fin (ci.numContacts + ci.complementRank)) :
    Δ.action (blowupBasisField ci j) (ci.contact ⟨0, h0⟩) = if j = firstWeightedIndex ci h0 then 1 else 0 := by
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · simp only [blowupBasisField, Fin.addCases_left, hyp_act_Y_x_eq_ite hH, firstWeightedIndex]
    by_cases hl : l = ⟨0, h0⟩
    · subst hl; simp
    · rw [if_neg hl, if_neg]
      intro he
      apply hl
      ext
      have := congrArg Fin.val he
      simpa using this
  · simp only [blowupBasisField, Fin.addCases_right, hyp_act_β_x_eq_zero hH, firstWeightedIndex]
    rw [if_neg]
    intro he
    have := congrArg Fin.val he
    simp at this
    omega

lemma blowupBasisField_mem_G_firstCoordinate (hH : ci.ChartHypotheses Δ rfl v) (j : Fin (ci.numContacts + ci.complementRank)) (hj : j ≠ firstWeightedIndex ci h0) :
    blowupBasisField ci j ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩] := by
  rw [mem_G_singleton_iff_act_eq_zero, act_blowupBasisField_firstCoordinate ci h0 hH, if_neg hj]

lemma adaptedBasisCoords_firstWeightedIndex (hH : ci.ChartHypotheses Δ rfl v) (g : Fin Δ.rank → M) :
    adaptedBasisCoords ci hdec g (firstWeightedIndex ci h0) = Δ.action g (ci.contact ⟨0, h0⟩) := by
  conv_rhs => rw [eq_sum_adaptedBasisCoords_smul ci hdec g]
  rw [act_sum_left]
  simp only [act_smul_left, act_blowupBasisField_firstCoordinate ci h0 hH, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

variable (hsemi : ∀ η ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ ζ ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩], ∀ f : M,
    ρ (f • η + ζ) = π f • ρ η + ρ ζ)
include hsemi

lemma fieldRestriction_zero_of_semilinear : ρ 0 = 0 := by
  have h := hsemi 0 (zero_mem_G_singleton Δ _) 0 (zero_mem_G_singleton Δ _) 1
  simp only [smul_zero, add_zero, _root_.map_one, one_smul] at h
  calc ρ 0 = ρ 0 + ρ 0 - ρ 0 := by abel
    _ = ρ 0 - ρ 0 := by rw [← h]
    _ = 0 := sub_self _

lemma fieldRestriction_sum_smul_of_semilinear {ι : Type*} (s : Finset ι) (f : ι → M) (g : ι → Fin Δ.rank → M)
    (hg : ∀ i ∈ s, g i ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩]) :
    ρ (∑ i ∈ s, f i • g i) = ∑ i ∈ s, π (f i) • ρ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fieldRestriction_zero_of_semilinear ci h0 ρ π hsemi]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hsemi _ (hg a (Finset.mem_insert_self a s)) _
        (sum_smul_mem_G_singleton Δ _ s f g (fun i hi => hg i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

omit hsemi in
lemma fieldToLocal_finsetSum_smul {N : Type*} [CommRing N] {r : ℕ} (c : BlowupChartData N r) {ι : Type*} (s : Finset ι)
    (f : ι → N) (g : ι → Fin r → N) :
    c.fieldToLocal (∑ i ∈ s, f i • g i) = ∑ i ∈ s, c.toAdjoinRadicalAway (f i) • c.fieldToLocal (g i) := by
  funext m
  simp [BlowupChartData.fieldToLocal, Finset.sum_apply, _root_.map_sum, _root_.map_mul]

lemma transferFieldDropFirst_fieldToLocal_of_mem_G (hH : ci.ChartHypotheses Δ rfl v) (hτι : ∀ f, τL (ci.toAdjoinRadicalAway f) = ciM.toAdjoinRadicalAway (π f)) (g : Fin Δ.rank → M)
    (hg : g ∈ Δ.fieldsVanishingOn [ci.contact ⟨0, h0⟩]) :
    transferFieldDropFirst ci ciM hdec h0 ρ τL (ci.fieldToLocal g) = ciM.fieldToLocal (ρ g) := by
  have hz : adaptedBasisCoords ci hdec g (firstWeightedIndex ci h0) = 0 := by rw [adaptedBasisCoords_firstWeightedIndex ci hdec h0 hH]; exact (mem_G_singleton_iff_act_eq_zero Δ _ _).1 hg
  have e1 : ci.fieldToLocal g = ∑ j, ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec g j) • ci.fieldToLocal (blowupBasisField ci j) := by
    conv_lhs => rw [eq_sum_adaptedBasisCoords_smul ci hdec g]
    rw [fieldToLocal_finsetSum_smul]
  have e2 : g = ∑ j ∈ Finset.univ.erase (firstWeightedIndex ci h0), adaptedBasisCoords ci hdec g j • blowupBasisField ci j := by
    rw [Finset.sum_erase _ (by rw [hz, zero_smul])]
    exact eq_sum_adaptedBasisCoords_smul ci hdec g
  rw [e1, transferFieldDropFirst_sum_smul_blowupBasisField]
  simp only [hτι]
  conv_rhs => rw [e2, fieldRestriction_sum_smul_of_semilinear ci h0 ρ π hsemi _ _ _ (fun j hj => blowupBasisField_mem_G_firstCoordinate ci h0 hH j (Finset.ne_of_mem_erase hj))]
  rw [← Finset.sum_erase _ (f := fun j => ciM.toAdjoinRadicalAway (π (adaptedBasisCoords ci hdec g j)) • transferredBasisField ci ciM h0 ρ j)
    (a := firstWeightedIndex ci h0) (by simp [transferredBasisField])]
  rw [fieldToLocal_finsetSum_smul]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [transferredBasisField_of_ne_firstWeightedIndex ci ciM h0 ρ (Finset.ne_of_mem_erase hj)]

end hyp

end psi

end

end Foliation.AllRanks.Resolution

end
