import Foliation.AllRanks.Resolution.LaurentChartTransferAction
import Foliation.AllRanks.Resolution.TransformedCoordinateContact

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

section

section brk
variable {A : Type*} [CommRing A] (E : DerivationDatum A)

lemma datum_brk_add_left (η η' ζ : Fin E.rank → A) : E.bracket (η + η') ζ = E.bracket η ζ + E.bracket η' ζ := by
  funext k
  simp only [DerivationDatum.bracket, Pi.add_apply, act_add_left, act_add_right, add_mul, Finset.sum_add_distrib]
  ring

lemma datum_brk_add_right (η ζ ζ' : Fin E.rank → A) : E.bracket η (ζ + ζ') = E.bracket η ζ + E.bracket η ζ' := by
  funext k
  simp only [DerivationDatum.bracket, Pi.add_apply, act_add_left, act_add_right, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

lemma datum_brk_zero_left (ζ : Fin E.rank → A) : E.bracket 0 ζ = 0 := by
  funext k
  simp [DerivationDatum.bracket, act_zero_left, act_zero_right]

lemma datum_brk_zero_right (η : Fin E.rank → A) : E.bracket η 0 = 0 := by
  funext k
  simp [DerivationDatum.bracket, act_zero_left, act_zero_right]

lemma datum_brk_smul_left (a : A) (η ζ : Fin E.rank → A) :
    E.bracket (a • η) ζ = a • E.bracket η ζ - E.action ζ a • η := by
  funext k
  simp only [DerivationDatum.bracket, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, act_smul_left, act_mul_right]
  have h : ∑ i, ∑ j, a * η i * ζ j * E.structConst i j k = a * ∑ i, ∑ j, η i * ζ j * E.structConst i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  ring

lemma datum_brk_smul_right (b : A) (η ζ : Fin E.rank → A) :
    E.bracket η (b • ζ) = b • E.bracket η ζ + E.action η b • ζ := by
  funext k
  simp only [DerivationDatum.bracket, Pi.smul_apply, smul_eq_mul, Pi.add_apply, act_smul_left, act_mul_right]
  have h : ∑ i, ∑ j, η i * (b * ζ j) * E.structConst i j k = b * ∑ i, ∑ j, η i * ζ j * E.structConst i j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h]
  ring

lemma datum_brk_sum_left {ι : Type*} (s : Finset ι) (η : ι → Fin E.rank → A) (ζ : Fin E.rank → A) :
    E.bracket (∑ i ∈ s, η i) ζ = ∑ i ∈ s, E.bracket (η i) ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, datum_brk_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, datum_brk_add_left, ih]

lemma datum_brk_sum_right {ι : Type*} (s : Finset ι) (η : Fin E.rank → A) (ζ : ι → Fin E.rank → A) :
    E.bracket η (∑ i ∈ s, ζ i) = ∑ i ∈ s, E.bracket η (ζ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, datum_brk_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, datum_brk_add_right, ih]

lemma datum_brk_sum_smul_sum_smul {ι : Type*} [Fintype ι] (a b : ι → A) (V : ι → Fin E.rank → A) :
    E.bracket (∑ i, a i • V i) (∑ j, b j • V j) =
      ∑ i, ∑ j, ((a i * b j) • E.bracket (V i) (V j) + (a i * E.action (V i) (b j)) • V j
        - (b j * E.action (V j) (a i)) • V i) := by
  rw [datum_brk_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [datum_brk_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [datum_brk_smul_left, datum_brk_smul_right, act_smul_left]
  funext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

end brk

section coord
variable {M : Type u} [CommRing M] {r : ℕ} (ci : BlowupChartData M r)
  (hdec : ∀ η : Fin r → M, ∃! cd : (Fin ci.numContacts → M) × (Fin ci.complementRank → M),
      η = ∑ l, cd.1 l • ci.transversalField l + ∑ t, cd.2 t • ci.β t)

def adaptedBasisCoords (η : Fin r → M) : Fin (ci.numContacts + ci.complementRank) → M :=
  Fin.addCases (hdec η).exists.choose.1 (hdec η).exists.choose.2

lemma eq_sum_adaptedBasisCoords_smul (η : Fin r → M) : η = ∑ j, adaptedBasisCoords ci hdec η j • blowupBasisField ci j := by
  rw [Fin.sum_univ_add]
  simp only [adaptedBasisCoords, blowupBasisField, Fin.addCases_left, Fin.addCases_right]
  exact (hdec η).exists.choose_spec

lemma adaptedBasisCoords_eq_of_eq_sum (η : Fin r → M) (c : Fin (ci.numContacts + ci.complementRank) → M) (h : η = ∑ j, c j • blowupBasisField ci j) :
    adaptedBasisCoords ci hdec η = c := by
  have h' : η = ∑ l, (fun l => c (Fin.castAdd ci.complementRank l), fun t => c (Fin.natAdd ci.numContacts t)).1 l • ci.transversalField l +
      ∑ t, (fun l => c (Fin.castAdd ci.complementRank l), fun t => c (Fin.natAdd ci.numContacts t)).2 t • ci.β t := by
    rw [h, Fin.sum_univ_add]
    simp only [blowupBasisField, Fin.addCases_left, Fin.addCases_right]
  have hu := (hdec η).unique (hdec η).exists.choose_spec h'
  funext j
  refine Fin.addCases (fun l => ?_) (fun t => ?_) j
  · simp only [adaptedBasisCoords, Fin.addCases_left, hu]
  · simp only [adaptedBasisCoords, Fin.addCases_right, hu]

lemma adaptedBasisCoords_blowupBasisField (j' : Fin (ci.numContacts + ci.complementRank)) : adaptedBasisCoords ci hdec (blowupBasisField ci j') = Pi.single j' 1 := by
  apply adaptedBasisCoords_eq_of_eq_sum
  rw [Finset.sum_eq_single j']
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma adaptedBasisCoords_eq_sum_single (η : Fin r → M) :
    adaptedBasisCoords ci hdec η = fun j => ∑ i, η i * adaptedBasisCoords ci hdec (Pi.single i 1) j := by
  apply adaptedBasisCoords_eq_of_eq_sum
  have e1 : ∀ i, (Pi.single i (1 : M) : Fin r → M) =
      ∑ j, adaptedBasisCoords ci hdec (Pi.single i 1) j • blowupBasisField ci j := fun i => eq_sum_adaptedBasisCoords_smul ci hdec _
  calc η = ∑ i, η i • (Pi.single i (1 : M) : Fin r → M) := by
        funext m; simp [Finset.sum_apply, Pi.single_apply]
    _ = ∑ i, η i • ∑ j, adaptedBasisCoords ci hdec (Pi.single i 1) j • blowupBasisField ci j := by
        refine Finset.sum_congr rfl (fun i _ => ?_); rw [← e1 i]
    _ = ∑ j, (∑ i, η i * adaptedBasisCoords ci hdec (Pi.single i 1) j) • blowupBasisField ci j := by
        simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]

def adaptedBasisCoordsLaurent (A : Fin r → ci.AdjoinRadicalAway) (j : Fin (ci.numContacts + ci.complementRank)) : ci.AdjoinRadicalAway :=
  ∑ i, A i * ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec (Pi.single i 1) j)

lemma adaptedBasisCoordsLaurent_add (A B : Fin r → ci.AdjoinRadicalAway) (j) :
    adaptedBasisCoordsLaurent ci hdec (A + B) j = adaptedBasisCoordsLaurent ci hdec A j + adaptedBasisCoordsLaurent ci hdec B j := by
  simp [adaptedBasisCoordsLaurent, add_mul, Finset.sum_add_distrib]

lemma adaptedBasisCoordsLaurent_sub (A B : Fin r → ci.AdjoinRadicalAway) (j) :
    adaptedBasisCoordsLaurent ci hdec (A - B) j = adaptedBasisCoordsLaurent ci hdec A j - adaptedBasisCoordsLaurent ci hdec B j := by
  simp [adaptedBasisCoordsLaurent, sub_mul, Finset.sum_sub_distrib]

lemma adaptedBasisCoordsLaurent_smul (c : ci.AdjoinRadicalAway) (A : Fin r → ci.AdjoinRadicalAway) (j) :
    adaptedBasisCoordsLaurent ci hdec (c • A) j = c * adaptedBasisCoordsLaurent ci hdec A j := by
  simp [adaptedBasisCoordsLaurent, Finset.mul_sum, mul_assoc]

lemma adaptedBasisCoordsLaurent_zero (j) : adaptedBasisCoordsLaurent ci hdec 0 j = 0 := by
  simp [adaptedBasisCoordsLaurent]

lemma adaptedBasisCoordsLaurent_sum {α : Type*} (s : Finset α) (A : α → Fin r → ci.AdjoinRadicalAway) (j) :
    adaptedBasisCoordsLaurent ci hdec (∑ a ∈ s, A a) j = ∑ a ∈ s, adaptedBasisCoordsLaurent ci hdec (A a) j := by
  simp only [adaptedBasisCoordsLaurent, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma adaptedBasisCoordsLaurent_fieldToLocal (h : Fin r → M) (j) : adaptedBasisCoordsLaurent ci hdec (ci.fieldToLocal h) j = ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec h j) := by
  rw [adaptedBasisCoords_eq_sum_single ci hdec h]
  simp [adaptedBasisCoordsLaurent, BlowupChartData.fieldToLocal, _root_.map_sum, _root_.map_mul]

lemma adaptedBasisCoordsLaurent_fieldToLocal_blowupBasisField (j j' : Fin (ci.numContacts + ci.complementRank)) :
    adaptedBasisCoordsLaurent ci hdec (ci.fieldToLocal (blowupBasisField ci j')) j = if j = j' then 1 else 0 := by
  rw [adaptedBasisCoordsLaurent_fieldToLocal, adaptedBasisCoords_blowupBasisField, Pi.single_apply]
  split_ifs <;> simp

lemma eq_sum_adaptedBasisCoordsLaurent_smul (A : Fin r → ci.AdjoinRadicalAway) : A = ∑ j, adaptedBasisCoordsLaurent ci hdec A j • ci.fieldToLocal (blowupBasisField ci j) := by
  funext m
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, adaptedBasisCoordsLaurent, BlowupChartData.fieldToLocal, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hK : ∀ i, ∑ j, ci.toAdjoinRadicalAway (adaptedBasisCoords ci hdec (Pi.single i 1) j) * ci.toAdjoinRadicalAway (blowupBasisField ci j m) =
      if m = i then 1 else 0 := by
    intro i
    have := congrArg ci.toAdjoinRadicalAway (congrFun (eq_sum_adaptedBasisCoords_smul ci hdec (Pi.single i (1 : M))) m)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, _root_.map_sum, _root_.map_mul] at this
    rw [← this, Pi.single_apply]
    split_ifs <;> simp
  calc A m = ∑ i, A i * (if m = i then 1 else 0) := by simp
    _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hK i, Finset.mul_sum]
        simp only [mul_assoc]

lemma chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField (j : Fin (ci.numContacts + ci.complementRank)) : ci.chartBasis j = ci.radical ^ blowupBasisExponent ci j • ci.fieldToLocal (blowupBasisField ci j) := by
  rw [chartBasis_eq_kummerRootPowSmulField]
  funext i
  simp [kummerRootPowSmulField, BlowupChartData.fieldToLocal]

def blowupBasisCoords (A : Fin r → ci.AdjoinRadicalAway) (j : Fin (ci.numContacts + ci.complementRank)) : ci.AdjoinRadicalAway :=
  adaptedBasisCoordsLaurent ci hdec A j * ci.radicalInv ^ blowupBasisExponent ci j

lemma blowupBasisCoords_sum_smul_chartBasis (c : Fin (ci.numContacts + ci.complementRank) → ci.AdjoinRadicalAway) (j) :
    blowupBasisCoords ci hdec (∑ j', c j' • ci.chartBasis j') j = c j := by
  simp only [blowupBasisCoords, chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField, smul_smul, adaptedBasisCoordsLaurent_sum, adaptedBasisCoordsLaurent_smul, adaptedBasisCoordsLaurent_fieldToLocal_blowupBasisField, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_assoc, ← mul_pow, BlowupChartRing.radical_mul_radicalInv, one_pow, mul_one]

lemma eq_sum_blowupBasisCoords_smul_chartBasis (A : Fin r → ci.AdjoinRadicalAway) : A = ∑ j, blowupBasisCoords ci hdec A j • ci.chartBasis j := by
  conv_lhs => rw [eq_sum_adaptedBasisCoordsLaurent_smul ci hdec A]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField, smul_smul, blowupBasisCoords, mul_assoc, ← mul_pow, BlowupChartRing.radicalInv_mul_radical, one_pow, mul_one]

lemma blowupBasisCoords_mem_chartRing_of_mem_chartFields (A : Fin r → ci.AdjoinRadicalAway) (hA : A ∈ ci.chartFields) (j) : blowupBasisCoords ci hdec A j ∈ ci.chartRing := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j', rfl⟩ := hx
    rw [chartBasis_eq_radical_pow_smul_fieldToLocal_blowupBasisField, blowupBasisCoords, adaptedBasisCoordsLaurent_smul, adaptedBasisCoordsLaurent_fieldToLocal_blowupBasisField]
    split_ifs with h
    · subst h
      rw [mul_one, ← mul_pow, BlowupChartRing.radical_mul_radicalInv, one_pow]; exact one_mem _
    · rw [mul_zero, zero_mul]; exact zero_mem _
  | zero => rw [blowupBasisCoords, adaptedBasisCoordsLaurent_zero, zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [blowupBasisCoords, adaptedBasisCoordsLaurent_add, add_mul]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [smul_chartRing_eq_coe_smul, blowupBasisCoords, adaptedBasisCoordsLaurent_smul, mul_assoc]
    exact mul_mem a.2 hx

end coord

section indep

lemma coeff_eq_zero_of_sum_smul_map_basis_eq_zero {R L : Type*} [CommRing R] [CommRing L] (φ : R →+* L) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n : ℕ} (v : ι → Fin n → R) (hli : LinearIndependent R v)
    (hsp : ⊤ ≤ Submodule.span R (Set.range v)) (a : ι → L)
    (h : ∑ j, a j • (fun i => φ (v j i)) = 0) (j : ι) : a j = 0 := by
  let b := Module.Basis.mk hli hsp
  have hrow : ∀ j', ∑ i, v j' i * b.repr (Pi.single i 1) j = if j = j' then 1 else 0 := by
    intro j'
    have e1 : v j' = ∑ i, v j' i • (Pi.single i (1 : R) : Fin n → R) := by
      funext m; simp [Finset.sum_apply, Pi.single_apply]
    have e2 : b.repr (v j') j = ∑ i, v j' i * b.repr (Pi.single i 1) j := by
      conv_lhs => rw [e1]
      simp [_root_.map_sum, Finsupp.finsetSum_apply]
    have e3 : b.repr (v j') = Finsupp.single j' 1 := by
      rw [← Module.Basis.mk_apply hli hsp j']
      exact b.repr_self j'
    rw [← e2, e3, Finsupp.single_apply]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (Ne.symm hj), if_neg hj]
  have hc : ∀ i, ∑ j', a j' * φ (v j' i) = 0 := by
    intro i
    have := congrFun h i
    simpa [Finset.sum_apply] using this
  calc a j = ∑ j', a j' * (if j = j' then 1 else 0) := by simp
    _ = ∑ j', a j' * ∑ i, φ (v j' i) * φ (b.repr (Pi.single i 1) j) := by
        refine Finset.sum_congr rfl fun j' _ => ?_
        have e := congrArg φ (hrow j')
        simp only [_root_.map_sum, _root_.map_mul] at e
        rw [e]
        split_ifs <;> simp
    _ = ∑ i, (∑ j', a j' * φ (v j' i)) * φ (b.repr (Pi.single i 1) j) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = 0 := by simp [hc]

end indep

end

end Foliation.AllRanks.Resolution

end
