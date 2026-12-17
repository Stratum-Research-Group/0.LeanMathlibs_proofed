import Foliation.AllRanks.Resolution.ChartBasisCoordinates

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

open Resolution

section gen
variable {N : Type*} [CommRing N] {E : DerivationDatum N} (c : BlowupChartData N E.rank) (D : DerivationDatum c.chartRing)
  (Dc : Fin E.rank → IntDerivation c.AdjoinRadicalAway)
  (hdc : ∀ η : Fin E.rank → N, ∃! cd : (Fin c.numContacts → N) × (Fin c.complementRank → N),
      η = ∑ l, cd.1 l • c.transversalField l + ∑ t, cd.2 t • c.β t)

def blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) : Fin E.rank → c.AdjoinRadicalAway :=
  ∑ i, (η i : c.AdjoinRadicalAway) • c.chartBasis (Fin.cast h i)

lemma blowupFieldOfCoords_eq_sum_chartBasis (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h η = ∑ j, (η (Fin.cast h.symm j) : c.AdjoinRadicalAway) • c.chartBasis j := by
  unfold blowupFieldOfCoords
  rw [← Equiv.sum_comp (finCongr h) (fun j => (η (Fin.cast h.symm j) : c.AdjoinRadicalAway) • c.chartBasis j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [finCongr_apply]

lemma blowupFieldOfCoords_eq_sum_radical_pow_smul (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h η = ∑ j, ((η (Fin.cast h.symm j) : c.AdjoinRadicalAway) * c.radical ^ blowupBasisExponent c j) • c.fieldToLocal (blowupBasisField c j) := by
  rw [blowupFieldOfCoords_eq_sum_chartBasis]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField, smul_smul]

lemma adaptedBasisCoordsLaurent_blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) (j : Fin (c.numContacts + c.complementRank)) :
    adaptedBasisCoordsLaurent c hdc (blowupFieldOfCoords c D h η) j = (η (Fin.cast h.symm j) : c.AdjoinRadicalAway) * c.radical ^ blowupBasisExponent c j := by
  rw [blowupFieldOfCoords_eq_sum_radical_pow_smul, adaptedBasisCoordsLaurent_sum]
  simp only [adaptedBasisCoordsLaurent_smul, adaptedBasisCoordsLaurent_fieldToLocal_blowupBasisField, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma blowupFieldOfCoords_add (h : D.rank = c.numContacts + c.complementRank) (η ζ : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h (η + ζ) = blowupFieldOfCoords c D h η + blowupFieldOfCoords c D h ζ := by
  simp only [blowupFieldOfCoords, Pi.add_apply, Subalgebra.coe_add, add_smul, Finset.sum_add_distrib]

lemma blowupFieldOfCoords_sub (h : D.rank = c.numContacts + c.complementRank) (η ζ : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h (η - ζ) = blowupFieldOfCoords c D h η - blowupFieldOfCoords c D h ζ := by
  simp only [blowupFieldOfCoords, Pi.sub_apply, Subalgebra.coe_sub, sub_smul, Finset.sum_sub_distrib]

set_option synthInstance.maxHeartbeats 100000 in
lemma blowupFieldOfCoords_smul (h : D.rank = c.numContacts + c.complementRank) (f : c.chartRing) (η : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h (f • η) = (f : c.AdjoinRadicalAway) • blowupFieldOfCoords c D h η := by
  simp only [blowupFieldOfCoords, Pi.smul_apply, smul_eq_mul, Subalgebra.coe_mul, mul_smul, Finset.smul_sum]

lemma blowupFieldOfCoords_zero (h : D.rank = c.numContacts + c.complementRank) : blowupFieldOfCoords c D h 0 = 0 := by
  simp [blowupFieldOfCoords]

lemma blowupFieldOfCoords_mem_chartFields (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) : blowupFieldOfCoords c D h η ∈ c.chartFields := by
  refine Submodule.sum_mem _ fun i _ => ?_
  exact smul_chartBasis_mem_chartFields c (η i).2 _

open Classical in

def blowupCoordsOfField (h : D.rank = c.numContacts + c.complementRank) (A : Fin E.rank → c.AdjoinRadicalAway) : Fin D.rank → c.chartRing := fun m =>
  if hm : blowupBasisCoords c hdc A (Fin.cast h m) ∈ c.chartRing then ⟨_, hm⟩ else 0

lemma blowupBasisCoords_blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank) (ξ : Fin D.rank → c.chartRing) (m : Fin D.rank) :
    blowupBasisCoords c hdc (blowupFieldOfCoords c D h ξ) (Fin.cast h m) = ξ m := by
  rw [blowupFieldOfCoords_eq_sum_chartBasis, blowupBasisCoords_sum_smul_chartBasis]
  simp

lemma blowupCoordsOfField_blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank) (ξ : Fin D.rank → c.chartRing) :
    blowupCoordsOfField c D hdc h (blowupFieldOfCoords c D h ξ) = ξ := by
  funext m
  unfold blowupCoordsOfField
  rw [dif_pos (by rw [blowupBasisCoords_blowupFieldOfCoords]; exact (ξ m).2)]
  apply Subtype.ext
  exact blowupBasisCoords_blowupFieldOfCoords c D hdc h ξ m

lemma blowupFieldOfCoords_blowupCoordsOfField (h : D.rank = c.numContacts + c.complementRank) (A : Fin E.rank → c.AdjoinRadicalAway) (hA : A ∈ c.chartFields) :
    blowupFieldOfCoords c D h (blowupCoordsOfField c D hdc h A) = A := by
  conv_rhs => rw [eq_sum_blowupBasisCoords_smul_chartBasis c hdc A]
  rw [blowupFieldOfCoords_eq_sum_chartBasis]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold blowupCoordsOfField
  rw [dif_pos (by simpa using blowupBasisCoords_mem_chartRing_of_mem_chartFields c hdc A hA j)]
  simp

include hdc in
lemma blowupFieldOfCoords_inj (h : D.rank = c.numContacts + c.complementRank) (ξ ξ' : Fin D.rank → c.chartRing) (he : blowupFieldOfCoords c D h ξ = blowupFieldOfCoords c D h ξ') :
    ξ = ξ' := by
  rw [← blowupCoordsOfField_blowupFieldOfCoords c D hdc h ξ, he, blowupCoordsOfField_blowupFieldOfCoords]

lemma actionLocal_blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank) (η : Fin D.rank → c.chartRing) (z : c.AdjoinRadicalAway) :
    c.actionLocal Dc (blowupFieldOfCoords c D h η) z = ∑ i, (η i : c.AdjoinRadicalAway) * c.actionLocal Dc (c.chartBasis (Fin.cast h i)) z := by
  unfold blowupFieldOfCoords BlowupChartData.actionLocal
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma datum_act_eq_actionLocal_blowupFieldOfCoords (h : D.rank = c.numContacts + c.complementRank)
    (hD : ∀ i f, ((D.derivation i f : c.chartRing) : c.AdjoinRadicalAway) = c.actionLocal Dc (c.chartBasis (Fin.cast h i)) (f : c.AdjoinRadicalAway))
    (η : Fin D.rank → c.chartRing) (f : c.chartRing) :
    ((D.action η f : c.chartRing) : c.AdjoinRadicalAway) = c.actionLocal Dc (blowupFieldOfCoords c D h η) (f : c.AdjoinRadicalAway) := by
  rw [actionLocal_blowupFieldOfCoords]
  simp only [DerivationDatum.action]
  push_cast
  simp only [hD]

lemma blowupFieldOfCoords_datum_brk (h : D.rank = c.numContacts + c.complementRank)
    (hD : ∀ i f, ((D.derivation i f : c.chartRing) : c.AdjoinRadicalAway) = c.actionLocal Dc (c.chartBasis (Fin.cast h i)) (f : c.AdjoinRadicalAway))
    (hbr : ∀ i j, c.bracketLocal E rfl Dc (c.chartBasis (Fin.cast h i)) (c.chartBasis (Fin.cast h j)) =
      ∑ l, ((D.structConst i j l : c.chartRing) : c.AdjoinRadicalAway) • c.chartBasis (Fin.cast h l))
    (η ζ : Fin D.rank → c.chartRing) :
    blowupFieldOfCoords c D h (D.bracket η ζ) = c.bracketLocal E rfl Dc (blowupFieldOfCoords c D h η) (blowupFieldOfCoords c D h ζ) := by
  set B : Fin D.rank → Fin E.rank → c.AdjoinRadicalAway := fun i => c.chartBasis (Fin.cast h i) with hB
  have eb : c.bracketLocal E rfl Dc (blowupFieldOfCoords c D h η) (blowupFieldOfCoords c D h ζ) =
      (E.baseChange c.toAdjoinRadicalAway Dc).bracket (∑ i, (η i : c.AdjoinRadicalAway) • B i) (∑ j, (ζ j : c.AdjoinRadicalAway) • B j) := rfl
  have hb' : ∀ i j, (E.baseChange c.toAdjoinRadicalAway Dc).bracket (B i) (B j) = ∑ l, ((D.structConst i j l : c.chartRing) : c.AdjoinRadicalAway) • B l :=
    fun i j => hbr i j
  have ha' : ∀ (V : Fin E.rank → c.AdjoinRadicalAway) z, (E.baseChange c.toAdjoinRadicalAway Dc).action V z = c.actionLocal Dc V z :=
    fun _ _ => rfl
  rw [eb, datum_brk_sum_smul_sum_smul]
  simp only [hb', ha']
  have hc : ∀ k, ((D.bracket η ζ k : c.chartRing) : c.AdjoinRadicalAway) =
      (∑ i, ∑ j, (η i : c.AdjoinRadicalAway) * (ζ j : c.AdjoinRadicalAway) * (D.structConst i j k : c.AdjoinRadicalAway)) +
        ∑ i, (η i : c.AdjoinRadicalAway) * c.actionLocal Dc (B i) (ζ k) - ∑ j, (ζ j : c.AdjoinRadicalAway) * c.actionLocal Dc (B j) (η k) := by
    intro k
    rw [← actionLocal_blowupFieldOfCoords c D Dc h, ← actionLocal_blowupFieldOfCoords c D Dc h, ← datum_act_eq_actionLocal_blowupFieldOfCoords c D Dc h hD, ← datum_act_eq_actionLocal_blowupFieldOfCoords c D Dc h hD]
    simp only [DerivationDatum.bracket]
    push_cast
    rfl
  unfold blowupFieldOfCoords
  simp only [hc, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_smul]
  congr 1
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
  · rw [Finset.sum_comm]

end gen

end

end Foliation.AllRanks.Resolution

end
