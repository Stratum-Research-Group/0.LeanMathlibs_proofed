import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetTransitionCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisChangeGroupoid
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}

lemma isJetRepresentation_congr {ν : ℕ × ℕ} {x : K} {D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h : JetRepresents κ J w ν x D)
    (hD : ∀ i, J.degree i = ν → D i = D' i) : JetRepresents κ J w ν x D' := by
  unfold JetRepresents at h ⊢
  have e : jetCombination J w ν (fun i => jetCoeffLift κ (D' i)) = jetCombination J w ν (fun i => jetCoeffLift κ (D i)) := by
    unfold jetCombination
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with hi
    · simp only [hD i hi]
    · rfl
  rw [e]
  exact h

lemma isJetRepresentation_of_sub_mem {ν : ℕ × ℕ} {x y : K} {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h : JetRepresents κ J w ν x D)
    (hxy : x - y ∈ Q.baseIdeal ^ m • Q.piece ν) : JetRepresents κ J w ν y D := by
  unfold JetRepresents at h ⊢
  have h2 := Submodule.sub_mem _ h hxy
  rwa [sub_sub_sub_cancel_left] at h2

private lemma jbbc1_mk_jetCoeffLift (c : powerSubalgebra k Q.baseIdeal q) :
    Ideal.Quotient.mk (Q.baseIdeal ^ m) (jetCoeffLift κ c) = κ c := by
  unfold jetCoeffLift quotientLift
  exact Function.surjInv_eq _ _

private lemma jbbc1_comb_add {ν : ℕ × ℕ} (E E' : Fin J.rank → A) :
    jetCombination J w ν (E + E') = jetCombination J w ν E + jetCombination J w ν E' := by
  unfold jetCombination
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp [add_smul]

private lemma jbbc1_comb_smul {ν : ℕ × ℕ} (β : A) (E : Fin J.rank → A) :
    jetCombination J w ν (fun i => β * E i) = β • jetCombination J w ν E := by
  unfold jetCombination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp [mul_smul]

private lemma jbbc1_comb_sub_mem (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (E E' : Fin J.rank → A)
    (hE : ∀ i, J.degree i = ν → E i - E' i ∈ Q.baseIdeal ^ m) :
    jetCombination J w ν E - jetCombination J w ν E' ∈ Q.baseIdeal ^ m • Q.piece ν := by
  unfold jetCombination
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  split_ifs with hi
  · rw [← sub_smul]
    exact Submodule.smul_mem_smul (hE i hi) (hi ▸ hJ.1 i)
  · rw [sub_zero]
    exact Submodule.zero_mem _

private lemma jbbc1_rep_of_congr (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} {x : K}
    {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} {E : Fin J.rank → A}
    (hE : ∀ i, J.degree i = ν → Ideal.Quotient.mk (Q.baseIdeal ^ m) (E i) = κ (D i))
    (h : x - jetCombination J w ν E ∈ Q.baseIdeal ^ m • Q.piece ν) : JetRepresents κ J w ν x D := by
  unfold JetRepresents
  have h2 := jbbc1_comb_sub_mem hJ E (fun i => jetCoeffLift κ (D i))
    (fun i hi => by rw [← Ideal.Quotient.eq, jbbc1_mk_jetCoeffLift, hE i hi])
  have h3 := Submodule.add_mem _ h h2
  rwa [sub_add_sub_cancel] at h3

lemma isJetRepresentation_smul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} {x : K} {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q}
    (h : JetRepresents κ J w ν x D) (β : A) (s : powerSubalgebra k Q.baseIdeal q) (hβ : Ideal.Quotient.mk (Q.baseIdeal ^ m) β = κ s) :
    JetRepresents κ J w ν (β • x) (fun i => s * D i) := by
  unfold JetRepresents at h
  apply jbbc1_rep_of_congr hJ (E := fun i => β * jetCoeffLift κ (D i))
  · intro i _
    simp only [map_mul, hβ, jbbc1_mk_jetCoeffLift]
  · rw [jbbc1_comb_smul, ← smul_sub]
    exact Submodule.smul_mem _ β h

open Classical in
noncomputable def jetCoordinates (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K)
    (ν : ℕ × ℕ) (x : K) : Fin J.rank → powerSubalgebra k Q.baseIdeal q :=
  if h : ∃ D, JetRepresents κ J w ν x D then fun i => if J.degree i = ν then h.choose i else 0 else 0

private lemma jbbc1_exists_rep (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) : ∃ D, JetRepresents κ J w ν x D := by
  obtain ⟨c, hc, -⟩ := hJ.2.1 ν hν x hx
  refine ⟨fun i => if h : J.degree i = ν then c ⟨i, h⟩ else 0, ?_⟩
  unfold JetRepresents
  have e : jetCombination J w ν (fun i => jetCoeffLift κ (if h : J.degree i = ν then c ⟨i, h⟩ else 0)) =
      ∑ i : {i // J.degree i = ν}, quotientLift (Q.baseIdeal ^ m) (κ (c i)) • w i.1 := by
    unfold jetCombination
    rw [sum_subtype_eq_sum_dite]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only
    split_ifs <;> rfl
  rw [e]
  exact hc

lemma isJetRepresentation_jetCoordinates (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν) :
    JetRepresents κ J w ν x (jetCoordinates κ J w ν x) := by
  have hex := jbbc1_exists_rep hJ hν hx
  unfold jetCoordinates
  rw [dif_pos hex]
  exact isJetRepresentation_congr hex.choose_spec (fun i hi => by simp [hi])

lemma jetCoordinates_of_deg_ne {ν : ℕ × ℕ} {x : K} {i : Fin J.rank} (hi : J.degree i ≠ ν) : jetCoordinates κ J w ν x i = 0 := by
  unfold jetCoordinates
  by_cases h : ∃ D, JetRepresents κ J w ν x D
  · rw [dif_pos h]
    simp [hi]
  · rw [dif_neg h]
    rfl

private lemma jbbc1_rep_unique (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) {D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h1 : JetRepresents κ J w ν x D)
    (h2 : JetRepresents κ J w ν x D') (i : Fin J.rank) (hi : J.degree i = ν) : D i = D' i := by
  obtain ⟨c, -, huniq⟩ := hJ.2.1 ν hν x hx
  have conv : ∀ E : Fin J.rank → powerSubalgebra k Q.baseIdeal q, JetRepresents κ J w ν x E →
      (fun j : {j // J.degree j = ν} => E j.1) = c := by
    intro E hE
    apply huniq
    unfold JetRepresents at hE
    have e : jetCombination J w ν (fun j => jetCoeffLift κ (E j)) =
        ∑ j : {j // J.degree j = ν}, quotientLift (Q.baseIdeal ^ m) (κ (E j.1)) • w j.1 := by
      unfold jetCombination
      rw [sum_subtype_eq_sum_dite]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs <;> rfl
    rw [e] at hE
    exact hE
  have e1 := congrFun (conv D h1) ⟨i, hi⟩
  have e2 := congrFun (conv D' h2) ⟨i, hi⟩
  exact e1.trans e2.symm

lemma jetCoordinates_eq_of_isJetRepresentation (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν)
    {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) (i : Fin J.rank) :
    jetCoordinates κ J w ν x i = if J.degree i = ν then D i else 0 := by
  by_cases hi : J.degree i = ν
  · rw [if_pos hi]
    exact jbbc1_rep_unique hJ hν hx (isJetRepresentation_jetCoordinates hJ hν hx) hD i hi
  · rw [if_neg hi]
    exact jetCoordinates_of_deg_ne hi

private lemma jbbc1_rep_add (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} {x y : K}
    {D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h : JetRepresents κ J w ν x D)
    (h' : JetRepresents κ J w ν y D') : JetRepresents κ J w ν (x + y) (D + D') := by
  unfold JetRepresents at h h'
  apply jbbc1_rep_of_congr hJ (E := (fun i => jetCoeffLift κ (D i)) + (fun i => jetCoeffLift κ (D' i)))
  · intro i _
    simp only [Pi.add_apply, map_add, jbbc1_mk_jetCoeffLift]
  · rw [jbbc1_comb_add, add_sub_add_comm]
    exact Submodule.add_mem _ h h'

lemma jetCoordinates_add (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x y : K} (hx : x ∈ Q.piece ν)
    (hy : y ∈ Q.piece ν) : jetCoordinates κ J w ν (x + y) = jetCoordinates κ J w ν x + jetCoordinates κ J w ν y := by
  funext i
  rw [jetCoordinates_eq_of_isJetRepresentation hJ hν (Submodule.add_mem _ hx hy)
    (jbbc1_rep_add hJ (isJetRepresentation_jetCoordinates hJ hν hx) (isJetRepresentation_jetCoordinates hJ hν hy)) i]
  split_ifs with hi
  · rfl
  · rw [Pi.add_apply, jetCoordinates_of_deg_ne hi, jetCoordinates_of_deg_ne hi, add_zero]

lemma jetCoordinates_smul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν)
    (β : A) (s : powerSubalgebra k Q.baseIdeal q) (hβ : Ideal.Quotient.mk (Q.baseIdeal ^ m) β = κ s) :
    jetCoordinates κ J w ν (β • x) = fun i => s * jetCoordinates κ J w ν x i := by
  funext i
  rw [jetCoordinates_eq_of_isJetRepresentation hJ hν (Submodule.smul_mem _ β hx)
    (isJetRepresentation_smul hJ (isJetRepresentation_jetCoordinates hJ hν hx) β s hβ) i]
  split_ifs with hi
  · rfl
  · rw [jetCoordinates_of_deg_ne hi, mul_zero]

lemma jetCoordinates_congr (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x y : K} (hx : x ∈ Q.piece ν)
    (hy : y ∈ Q.piece ν) (hxy : x - y ∈ Q.baseIdeal ^ m • Q.piece ν) : jetCoordinates κ J w ν x = jetCoordinates κ J w ν y := by
  funext i
  rw [jetCoordinates_eq_of_isJetRepresentation hJ hν hy
    (isJetRepresentation_of_sub_mem (isJetRepresentation_jetCoordinates hJ hν hx) hxy) i]
  split_ifs with hi
  · rfl
  · exact jetCoordinates_of_deg_ne hi

lemma jetCoordinates_jet (hJ : Q.IsJetBasis q m κ J w) (l : Fin J.rank) :
    jetCoordinates κ J w (J.degree l) (w l) = fun i => if i = l then 1 else 0 := by
  have hrep : JetRepresents κ J w (J.degree l) (w l) (fun i => if i = l then 1 else 0) := by
    apply jbbc1_rep_of_congr hJ (E := fun i => if i = l then 1 else 0)
    · intro i _
      split_ifs <;> simp
    · have e : jetCombination J w (J.degree l) (fun i => if i = l then (1 : A) else 0) = w l := by
        unfold jetCombination
        rw [Finset.sum_eq_single l]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ l) h
      rw [e, sub_self]
      exact Submodule.zero_mem _
  funext i
  rw [jetCoordinates_eq_of_isJetRepresentation hJ (J.degree_le l) (hJ.1 l) hrep i]
  by_cases hil : i = l
  · subst hil
    simp
  · simp [hil]

end

section

variable {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B} {m : ℕ}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m} {r : ℕ} {deg : Fin r → ℕ × ℕ} {v : Fin r → KB}

lemma quotient_mk_lift_baseChange (z : B ⧸ IB ^ m) : Ideal.Quotient.mk (IB ^ m) (quotientLift (IB ^ m) z) = z := by
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective z

lemma algebraMap_mul_sub_mem_of_quotient_eq {ν : ℕ × ℕ} {β β' : B} (h : Ideal.Quotient.mk (IB ^ m) β = Ideal.Quotient.mk (IB ^ m) β')
    {z : KB} (hz : z ∈ QB.piece ν) : algebraMap B KB β * z - algebraMap B KB β' * z ∈ IB ^ m • QB.piece ν := by
  have hm : β - β' ∈ IB ^ m := Ideal.Quotient.eq.mp h
  rw [← sub_mul, ← map_sub, ← Algebra.smul_def]
  exact Submodule.smul_mem_smul hm hz

lemma algebraMap_mul_mem_of_quotient_eq_zero {ν : ℕ × ℕ} {β : B} (h : Ideal.Quotient.mk (IB ^ m) β = 0)
    {z : KB} (hz : z ∈ QB.piece ν) : algebraMap B KB β * z ∈ IB ^ m • QB.piece ν := by
  have hm : β ∈ IB ^ m := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [← Algebra.smul_def]
  exact Submodule.smul_mem_smul hm hz

variable (can deg v) in
noncomputable def basisCombination (ν : ℕ × ℕ) (t : Fin r → T) : KB :=
  ∑ l, if deg l = ν then algebraMap B KB (quotientLift (IB ^ m) (can (t l))) * v l else 0

variable (QB can deg v) in
def IsBasisRepresentation (ν : ℕ × ℕ) (y : KB) (t : Fin r → T) : Prop :=
  y - basisCombination can deg v ν t ∈ IB ^ m • QB.piece ν

variable (hv : ∀ l, v l ∈ QB.piece (deg l))
include hv

lemma ite_algebraMap_mul_mem_gradedPiece (ν : ℕ × ℕ) (e : B) (l : Fin r) :
    (if deg l = ν then algebraMap B KB e * v l else 0) ∈ QB.piece ν := by
  split_ifs with h
  · rw [← h, ← Algebra.smul_def]
    exact Submodule.smul_mem _ e (hv l)
  · exact Submodule.zero_mem _

lemma basisCombination_mem (ν : ℕ × ℕ) (t : Fin r → T) : basisCombination can deg v ν t ∈ QB.piece ν := by
  unfold basisCombination
  exact Submodule.sum_mem _ (fun l _ => ite_algebraMap_mul_mem_gradedPiece hv ν _ l)

lemma isBasisRepresentation_of_lift {ν : ℕ × ℕ} {y : KB} {t : Fin r → T} (e : Fin r → B)
    (he : ∀ l, deg l = ν → Ideal.Quotient.mk (IB ^ m) (e l) = can (t l))
    (h : y - ∑ l, (if deg l = ν then algebraMap B KB (e l) * v l else 0) ∈ IB ^ m • QB.piece ν) :
    IsBasisRepresentation QB can deg v ν y t := by
  unfold IsBasisRepresentation basisCombination
  have key : (∑ l, (if deg l = ν then algebraMap B KB (e l) * v l else 0)) -
      (∑ l, if deg l = ν then algebraMap B KB (quotientLift (IB ^ m) (can (t l))) * v l else 0) ∈ IB ^ m • QB.piece ν := by
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ (fun l _ => ?_)
    split_ifs with hl
    · apply algebraMap_mul_sub_mem_of_quotient_eq
      · rw [he l hl, quotient_mk_lift_baseChange]
      · rw [← hl]; exact hv l
    · simp
  have := Submodule.add_mem _ h key
  convert this using 1
  abel

lemma isBasisRepresentation_add {ν : ℕ × ℕ} {y y' : KB} {t t' : Fin r → T} (h : IsBasisRepresentation QB can deg v ν y t)
    (h' : IsBasisRepresentation QB can deg v ν y' t') : IsBasisRepresentation QB can deg v ν (y + y') (t + t') := by
  refine isBasisRepresentation_of_lift hv (fun l => quotientLift (IB ^ m) (can (t l)) + quotientLift (IB ^ m) (can (t' l)))
    (fun l _ => by simp only [Pi.add_apply, map_add, quotient_mk_lift_baseChange]) ?_
  have hs : (∑ l, (if deg l = ν then algebraMap B KB (quotientLift (IB ^ m) (can (t l)) + quotientLift (IB ^ m) (can (t' l))) * v l else 0)) =
      basisCombination can deg v ν t + basisCombination can deg v ν t' := by
    unfold basisCombination
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs <;> simp [map_add, add_mul]
  rw [hs]
  have := Submodule.add_mem _ h h'
  unfold IsBasisRepresentation at this
  convert this using 1
  abel

lemma isBasisRepresentation_smul {ν : ℕ × ℕ} {y : KB} {t : Fin r → T} (h : IsBasisRepresentation QB can deg v ν y t) (β : B) (u : T)
    (hβ : Ideal.Quotient.mk (IB ^ m) β = can u) :
    IsBasisRepresentation QB can deg v ν (algebraMap B KB β * y) (fun l => u * t l) := by
  refine isBasisRepresentation_of_lift hv (fun l => β * quotientLift (IB ^ m) (can (t l)))
    (fun l _ => by simp only [map_mul, quotient_mk_lift_baseChange, hβ]) ?_
  unfold IsBasisRepresentation basisCombination at h
  have this : algebraMap B KB β * (y - ∑ l, if deg l = ν then algebraMap B KB (quotientLift (IB ^ m) (can (t l))) * v l else 0) ∈
      IB ^ m • QB.piece ν := by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ β h
  rw [mul_sub, Finset.mul_sum] at this
  have hs : (∑ l, (if deg l = ν then algebraMap B KB (β * quotientLift (IB ^ m) (can (t l))) * v l else 0)) =
      ∑ l, algebraMap B KB β * (if deg l = ν then algebraMap B KB (quotientLift (IB ^ m) (can (t l))) * v l else 0) := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs <;> simp [map_mul, mul_assoc]
  rw [hs]
  exact this

lemma isBasisRepresentation_of_sub_mem {ν : ℕ × ℕ} {y y' : KB} {t : Fin r → T} (h : IsBasisRepresentation QB can deg v ν y t)
    (hyy : y - y' ∈ IB ^ m • QB.piece ν) : IsBasisRepresentation QB can deg v ν y' t := by
  unfold IsBasisRepresentation at h ⊢
  have := Submodule.sub_mem _ h hyy
  convert this using 1
  abel

lemma isBasisRepresentation_congr {ν : ℕ × ℕ} {y : KB} {t t' : Fin r → T} (h : IsBasisRepresentation QB can deg v ν y t)
    (ht : ∀ l, deg l = ν → t l = t' l) : IsBasisRepresentation QB can deg v ν y t' := by
  have hs : basisCombination can deg v ν t' = basisCombination can deg v ν t := by
    unfold basisCombination
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs with hl
    · rw [ht l hl]
    · rfl
  unfold IsBasisRepresentation at h ⊢
  rw [hs]
  exact h

lemma isBasisRepresentation_zero (ν : ℕ × ℕ) : IsBasisRepresentation QB can deg v ν 0 0 := by
  unfold IsBasisRepresentation basisCombination
  rw [zero_sub]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun l _ => ?_))
  split_ifs with hl
  · exact algebraMap_mul_mem_of_quotient_eq_zero (by simp [quotient_mk_lift_baseChange]) (by rw [← hl]; exact hv l)
  · exact Submodule.zero_mem _

lemma isBasisRepresentation_basisVector (l : Fin r) : IsBasisRepresentation QB can deg v (deg l) (v l) (fun i => if i = l then 1 else 0) := by
  refine isBasisRepresentation_of_lift hv (fun i => if i = l then 1 else 0) (fun i _ => by split_ifs <;> simp) ?_
  rw [Finset.sum_eq_single l (fun i _ hi => by simp [hi]) (by simp)]
  simp

variable (QB can deg v) in
def IsGradedBasis (ν : ℕ × ℕ) : Prop :=
  (∀ y ∈ QB.piece ν, ∃ t, IsBasisRepresentation QB can deg v ν y t) ∧
  (∀ t, basisCombination can deg v ν t ∈ IB ^ m • QB.piece ν → ∀ l, deg l = ν → t l = 0)

lemma isBasisRepresentation_unique {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y : KB} {t t' : Fin r → T}
    (h : IsBasisRepresentation QB can deg v ν y t) (h' : IsBasisRepresentation QB can deg v ν y t') (l : Fin r) (hl : deg l = ν) : t l = t' l := by
  have h2 := isBasisRepresentation_add hv h (isBasisRepresentation_smul hv h' (-1) (-1) (by simp))
  have h3 : basisCombination can deg v ν (t + fun l => -1 * t' l) ∈ IB ^ m • QB.piece ν := by
    unfold IsBasisRepresentation at h2
    have := Submodule.neg_mem _ h2
    convert this using 1
    simp
  have := hB.2 _ h3 l hl
  simp only [Pi.add_apply, neg_one_mul] at this
  linear_combination this

open Classical in
variable (QB can deg v) in
noncomputable def basisCoordinates (ν : ℕ × ℕ) (y : KB) : Fin r → T :=
  if h : ∃ t, IsBasisRepresentation QB can deg v ν y t then fun l => if deg l = ν then h.choose l else 0 else 0

lemma basisCoordinates_of_deg_ne {ν : ℕ × ℕ} {y : KB} {l : Fin r} (hl : deg l ≠ ν) : basisCoordinates QB can deg v ν y l = 0 := by
  unfold basisCoordinates
  split_ifs <;> simp [hl]

lemma isBasisRepresentation_basisCoordinates {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y : KB} (hy : y ∈ QB.piece ν) :
    IsBasisRepresentation QB can deg v ν y (basisCoordinates QB can deg v ν y) := by
  have hex := hB.1 y hy
  refine isBasisRepresentation_congr hv hex.choose_spec (fun l hl => ?_)
  unfold basisCoordinates
  rw [dif_pos hex]
  simp [hl]

lemma basisCoordinates_eq {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y : KB} (hy : y ∈ QB.piece ν) {t : Fin r → T}
    (h : IsBasisRepresentation QB can deg v ν y t) (l : Fin r) : basisCoordinates QB can deg v ν y l = if deg l = ν then t l else 0 := by
  split_ifs with hl
  · exact isBasisRepresentation_unique hv hB (isBasisRepresentation_basisCoordinates hv hB hy) h l hl
  · exact basisCoordinates_of_deg_ne hv hl

lemma basisCoordinates_add {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y y' : KB} (hy : y ∈ QB.piece ν) (hy' : y' ∈ QB.piece ν) :
    basisCoordinates QB can deg v ν (y + y') = basisCoordinates QB can deg v ν y + basisCoordinates QB can deg v ν y' := by
  funext l
  have hy1 := isBasisRepresentation_basisCoordinates hv hB hy
  have hy2 := isBasisRepresentation_basisCoordinates hv hB hy'
  rw [basisCoordinates_eq hv hB (Submodule.add_mem _ hy hy') (isBasisRepresentation_add hv hy1 hy2) l]
  by_cases hl : deg l = ν
  · simp [hl]
  · simp [hl, basisCoordinates_of_deg_ne hv hl]

lemma basisCoordinates_smul {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y : KB} (hy : y ∈ QB.piece ν) (β : B) (u : T)
    (hβ : Ideal.Quotient.mk (IB ^ m) β = can u) :
    basisCoordinates QB can deg v ν (algebraMap B KB β * y) = fun l => u * basisCoordinates QB can deg v ν y l := by
  funext l
  have hy1 := isBasisRepresentation_basisCoordinates hv hB hy
  have hmem : algebraMap B KB β * y ∈ QB.piece ν := by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ β hy
  rw [basisCoordinates_eq hv hB hmem (isBasisRepresentation_smul hv hy1 β u hβ) l]
  by_cases hl : deg l = ν
  · simp [hl]
  · simp [hl, basisCoordinates_of_deg_ne hv hl]

lemma basisCoordinates_congr {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) {y y' : KB} (hy : y ∈ QB.piece ν) (hy' : y' ∈ QB.piece ν)
    (hyy : y - y' ∈ IB ^ m • QB.piece ν) : basisCoordinates QB can deg v ν y = basisCoordinates QB can deg v ν y' := by
  funext l
  have hy1 := isBasisRepresentation_basisCoordinates hv hB hy
  rw [basisCoordinates_eq hv hB hy' (isBasisRepresentation_of_sub_mem hv hy1 hyy) l]
  by_cases hl : deg l = ν
  · simp [hl]
  · simp [hl, basisCoordinates_of_deg_ne hv hl]

lemma basisCoordinates_basisVector (l : Fin r) (hB : IsGradedBasis QB can deg v (deg l)) :
    basisCoordinates QB can deg v (deg l) (v l) = fun i => if i = l then 1 else 0 := by
  funext i
  rw [basisCoordinates_eq hv hB (hv l) (isBasisRepresentation_basisVector hv l) i]
  by_cases h : i = l
  · subst h; simp
  · simp [h]

end

section

open TensorProduct

lemma quotient_mk_quotientLift {R : Type u} [CommRing R] (I : Ideal R) (z : R ⧸ I) : Ideal.Quotient.mk I (Rees.quotientLift I z) = z := by
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective z

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]

lemma jetCoordinates_lift_add_smul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν)
    (α α' : A ⧸ Q.baseIdeal ^ m) :
    jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) (α + α') • x) =
      jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • x) + jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α' • x) := by
  have hmem : ∀ β : A ⧸ Q.baseIdeal ^ m, Rees.quotientLift (Q.baseIdeal ^ m) β • x ∈ Q.piece ν :=
    fun β => Submodule.smul_mem _ _ hx
  rw [← jetCoordinates_add hJ hν (hmem α) (hmem α')]
  apply jetCoordinates_congr hJ hν (hmem (α + α')) (Submodule.add_mem _ (hmem α) (hmem α'))
  rw [← add_smul, ← sub_smul]
  apply Submodule.smul_mem_smul _ hx
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, quotient_mk_quotientLift, quotient_mk_quotientLift,
    quotient_mk_quotientLift, sub_self]

variable (κ J w) in
noncomputable def bilinearCoordinateMap (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) (x : Q.piece ν) :
    (A ⧸ Q.baseIdeal ^ m) →+ T →+ (Fin J.rank → T) :=
  AddMonoidHom.mk' (fun α => AddMonoidHom.mk'
      (fun u => fun i => u * algebraMap (powerSubalgebra k Q.baseIdeal q) T (jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • (x : K)) i))
      (fun u u' => by funext i; simp [add_mul]))
    (fun α α' => by
      ext u i
      simp [jetCoordinates_lift_add_smul hJ hν x.2, RingHom.map_add, mul_add])

lemma bilinearCoordinateMap_balanced (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s) (x : Q.piece ν)
    (s : powerSubalgebra k Q.baseIdeal q) (α : A ⧸ Q.baseIdeal ^ m) (u : T) :
    bilinearCoordinateMap κ J w (T := T) hJ hν x (s • α) u = bilinearCoordinateMap κ J w hJ hν x α (s • u) := by
  have hmem : ∀ β : A ⧸ Q.baseIdeal ^ m, Rees.quotientLift (Q.baseIdeal ^ m) β • (x : K) ∈ Q.piece ν :=
    fun β => Submodule.smul_mem _ _ x.2
  have hs : s • α = κ s * α := by rw [Algebra.smul_def, hκ]
  have key : jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) (s • α) • (x : K)) =
      fun i => s * jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • (x : K)) i := by
    rw [← jetCoordinates_smul hJ hν (hmem α) (Rees.quotientLift (Q.baseIdeal ^ m) (κ s)) s (quotient_mk_quotientLift _ _)]
    apply jetCoordinates_congr hJ hν (hmem _) (Submodule.smul_mem _ _ (hmem α))
    rw [smul_smul, ← sub_smul]
    apply Submodule.smul_mem_smul _ x.2
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, quotient_mk_quotientLift, quotient_mk_quotientLift,
      quotient_mk_quotientLift, hs, sub_self]
  show (fun i => u * algebraMap (powerSubalgebra k Q.baseIdeal q) T
      (jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) (s • α) • (x : K)) i)) =
    fun i => (s • u) * algebraMap (powerSubalgebra k Q.baseIdeal q) T
      (jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • (x : K)) i)
  rw [key]
  funext i
  rw [map_mul, Algebra.smul_def s u]
  ring

variable (κ J w) in
noncomputable def tensorCoordinateMap (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s) (x : Q.piece ν) :
    (A ⧸ Q.baseIdeal ^ m) ⊗[powerSubalgebra k Q.baseIdeal q] T →+ (Fin J.rank → T) :=
  TensorProduct.liftAddHom (bilinearCoordinateMap κ J w hJ hν x) (bilinearCoordinateMap_balanced hJ hν hκ x)

lemma tensorCoordinateMap_tmul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s) (x : Q.piece ν) (α : A ⧸ Q.baseIdeal ^ m) (u : T) :
    tensorCoordinateMap κ J w hJ hν hκ x (α ⊗ₜ u) =
      fun i => u * algebraMap (powerSubalgebra k Q.baseIdeal q) T (jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • (x : K)) i) := by
  rfl

lemma tensorCoordinateMap_add (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s) (x y : Q.piece ν)
    (z : (A ⧸ Q.baseIdeal ^ m) ⊗[powerSubalgebra k Q.baseIdeal q] T) :
    tensorCoordinateMap κ J w hJ hν hκ (x + y) z = tensorCoordinateMap κ J w hJ hν hκ x z + tensorCoordinateMap κ J w hJ hν hκ y z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul α u =>
    rw [tensorCoordinateMap_tmul, tensorCoordinateMap_tmul, tensorCoordinateMap_tmul]
    have hmem : ∀ (z : Q.piece ν), Rees.quotientLift (Q.baseIdeal ^ m) α • (z : K) ∈ Q.piece ν :=
      fun z => Submodule.smul_mem _ _ z.2
    have h := jetCoordinates_add hJ hν (hmem x) (hmem y)
    rw [← smul_add] at h
    funext i
    simp only [Submodule.coe_add, h, Pi.add_apply, RingHom.map_add, mul_add]
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz']; abel

lemma tensorCoordinateMap_mul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s) (x : Q.piece ν) (a : A)
    (z : (A ⧸ Q.baseIdeal ^ m) ⊗[powerSubalgebra k Q.baseIdeal q] T) :
    tensorCoordinateMap κ J w hJ hν hκ x ((Ideal.Quotient.mk (Q.baseIdeal ^ m) a ⊗ₜ (1 : T)) * z) =
      tensorCoordinateMap κ J w hJ hν hκ ⟨a • (x : K), Submodule.smul_mem _ a x.2⟩ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul α u =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, tensorCoordinateMap_tmul, tensorCoordinateMap_tmul]
    have hmem : ∀ β : A ⧸ Q.baseIdeal ^ m, Rees.quotientLift (Q.baseIdeal ^ m) β • (x : K) ∈ Q.piece ν :=
      fun β => Submodule.smul_mem _ _ x.2
    have key : jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) (Ideal.Quotient.mk (Q.baseIdeal ^ m) a * α) • (x : K)) =
        jetCoordinates κ J w ν (Rees.quotientLift (Q.baseIdeal ^ m) α • (a • (x : K))) := by
      apply jetCoordinates_congr hJ hν (hmem _) (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ x.2))
      rw [smul_smul, ← sub_smul]
      apply Submodule.smul_mem_smul _ x.2
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, quotient_mk_quotientLift, quotient_mk_quotientLift,
        mul_comm, sub_self]
    rw [key]
  | add z z' hz hz' => rw [mul_add, map_add, map_add, hz, hz']

end

section

open TensorProduct

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {QB : BigradedData B KB} {IB : Ideal B}
  [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]

lemma map_mem_gradedPiece_baseChange {φ : K →+* KB} {Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra}
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x)) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) :
    φ x ∈ QB.piece ν := by
  have h1 := coeff_mem_gradedPiece QB (Φ (1 ⊗ₜ Q.generator hx)).2 ν
  rw [hΦ ν x hx 1, map_one, one_mul] at h1
  simpa [AddMonoidAlgebra.coeff_single] using h1

variable (aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m) (canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m)

noncomputable def tensorQuotientEquiv (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) :
    (B ⧸ IB ^ m) ≃ₐ[powerSubalgebra k Q.baseIdeal q] ((A ⧸ Q.baseIdeal ^ m) ⊗[powerSubalgebra k Q.baseIdeal q] T) :=
  (AlgEquiv.ofBijective (Algebra.TensorProduct.productMap aMS canS) hbij).symm

lemma tensorQuotientEquiv_algebraMap (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) (α : A ⧸ Q.baseIdeal ^ m) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.tensorQuotientEquiv aMS canS hbij (aMS α) = α ⊗ₜ (1 : T) := by
  unfold tensorQuotientEquiv
  rw [AlgEquiv.symm_apply_eq]
  simp [Algebra.TensorProduct.productMap_apply_tmul]

lemma tensorQuotientEquiv_canonical (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) (u : T) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.tensorQuotientEquiv aMS canS hbij (canS u) = (1 : A ⧸ Q.baseIdeal ^ m) ⊗ₜ u := by
  unfold tensorQuotientEquiv
  rw [AlgEquiv.symm_apply_eq]
  simp [Algebra.TensorProduct.productMap_apply_tmul]

variable (κ J w) in
noncomputable def balancedCoordinateMap (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) :
    B →+ Q.bigradedAlgebra →+ (Fin J.rank → T) :=
  AddMonoidHom.mk' (fun b => AddMonoidHom.mk'
      (fun s => tensorCoordinateMap κ J w hJ hν hκ ⟨(s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν, coeff_mem_gradedPiece Q s.2 ν⟩
        (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.tensorQuotientEquiv aMS canS hbij (Ideal.Quotient.mk (IB ^ m) b)))
      (fun s s' => by
        rw [← tensorCoordinateMap_add]
        congr 2))
    (fun b b' => by
      ext s
      simp [map_add])

lemma balancedCoordinateMap_apply (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) (b : B) (s : Q.bigradedAlgebra) :
    balancedCoordinateMap κ J w aMS canS hJ hν hκ hbij b s = tensorCoordinateMap κ J w hJ hν hκ
      ⟨(s : AddMonoidAlgebra K (ℕ × ℕ)).coeff ν, coeff_mem_gradedPiece Q s.2 ν⟩
        (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.tensorQuotientEquiv aMS canS hbij (Ideal.Quotient.mk (IB ^ m) b)) := rfl

lemma balancedCoordinateMap_smul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (r : A) (b : B) (s : Q.bigradedAlgebra) :
    balancedCoordinateMap κ J w aMS canS hJ hν hκ hbij (r • b) s = balancedCoordinateMap κ J w aMS canS hJ hν hκ hbij b (r • s) := by
  rw [balancedCoordinateMap_apply, balancedCoordinateMap_apply]
  have h1 : Ideal.Quotient.mk (IB ^ m) (r • b) = aMS (Ideal.Quotient.mk _ r) * Ideal.Quotient.mk (IB ^ m) b := by
    rw [haM, Algebra.smul_def, map_mul]
  rw [h1, map_mul, tensorQuotientEquiv_algebraMap, tensorCoordinateMap_mul]
  congr 2

end

section

open TensorProduct

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {QB : BigradedData B KB} {IB : Ideal B}
  [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]
  {aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m} {canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m}

variable (κ J w aMS canS) in
noncomputable def tensorCoordinateHom (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a)) :
    B ⊗[A] Q.bigradedAlgebra →+ (Fin J.rank → T) :=
  TensorProduct.liftAddHom (balancedCoordinateMap κ J w aMS canS hJ hν hκ hbij) (balancedCoordinateMap_smul aMS canS hJ hν hκ hbij haM)

lemma tensorCoordinateHom_tmul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a)) (b : B) (s : Q.bigradedAlgebra) :
    tensorCoordinateHom κ J w aMS canS hJ hν hκ hbij haM (b ⊗ₜ s) = balancedCoordinateMap κ J w aMS canS hJ hν hκ hbij b s := by
  rfl

lemma tensorCoordinateHom_smul_eq_zero (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    {i : B} (hi : i ∈ IB ^ m) (z : B ⊗[A] Q.bigradedAlgebra) : tensorCoordinateHom κ J w aMS canS hJ hν hκ hbij haM (i • z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b s =>
    rw [TensorProduct.smul_tmul', tensorCoordinateHom_tmul, balancedCoordinateMap_apply, smul_eq_mul]
    have h0 : Ideal.Quotient.mk (IB ^ m) (i * b) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_right _ _ hi
    rw [h0, map_zero, map_zero]
  | add z z' hz hz' => rw [smul_add, map_add, hz, hz', add_zero]

variable (QB) in
noncomputable def reesMonomialHom (ν : ℕ × ℕ) : QB.piece ν →+ QB.bigradedAlgebra where
  toFun y := QB.generator y.2
  map_zero' := bigradedGenerator_zero QB ν
  map_add' y y' := bigradedGenerator_add QB y.2 y'.2

variable (κ J w aMS canS) in
noncomputable def gradedPieceCoordinateMap (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra) : QB.piece ν →+ (Fin J.rank → T) :=
  (tensorCoordinateHom κ J w aMS canS hJ hν hκ hbij haM).comp (Φ.symm.toRingEquiv.toRingHom.toAddMonoidHom.comp (reesMonomialHom QB ν))

lemma gradedPieceCoordinateMap_eq_zero_of_mem_smul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra) {y : KB} (hy : y ∈ IB ^ m • QB.piece ν) (h : y ∈ QB.piece ν) :
    gradedPieceCoordinateMap κ J w aMS canS hJ hν hκ hbij haM Φ ⟨y, h⟩ = 0 := by
  have hgen : ∀ (i : B) (z : KB) (hz : z ∈ QB.piece ν) (hiz : i • z ∈ QB.piece ν),
      QB.generator hiz = i • QB.generator hz := by
    intro i z hz hiz
    apply Subtype.ext
    show bigradedMonomial ν (i • z) = i • bigradedMonomial ν z
    simp [bigradedMonomial]
  have key : ∀ (y : KB) (hy : y ∈ IB ^ m • QB.piece ν),
      gradedPieceCoordinateMap κ J w aMS canS hJ hν hκ hbij haM Φ ⟨y, Submodule.smul_le_right hy⟩ = 0 := by
    intro y hy
    induction hy using Submodule.smul_induction_on' with
    | smul i hi z hz =>
      have hiz : i • z ∈ QB.piece ν := Submodule.smul_le_right (Submodule.smul_mem_smul hi hz)
      show tensorCoordinateHom κ J w aMS canS hJ hν hκ hbij haM (Φ.symm (QB.generator hiz)) = 0
      rw [hgen i z hz, map_smul]
      exact tensorCoordinateHom_smul_eq_zero hJ hν hκ hbij haM hi _
    | add y₁ h₁ y₂ h₂ ih₁ ih₂ =>
      have e : (⟨y₁ + y₂, Submodule.smul_le_right (Submodule.add_mem _ h₁ h₂)⟩ : QB.piece ν) =
          ⟨y₁, Submodule.smul_le_right h₁⟩ + ⟨y₂, Submodule.smul_le_right h₂⟩ := rfl
      rw [e, map_add, ih₁, ih₂, add_zero]
  exact key y hy

lemma gradedPieceCoordinateMap_algebraMap_mul (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    {φ : K →+* KB} {Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra}
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (β : B) {x : K} (hx : x ∈ Q.piece ν) (h : algebraMap B KB β * φ x ∈ QB.piece ν) :
    gradedPieceCoordinateMap κ J w aMS canS hJ hν hκ hbij haM Φ ⟨_, h⟩ =
      tensorCoordinateMap κ J w hJ hν hκ ⟨x, hx⟩ (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange.tensorQuotientEquiv aMS canS hbij (Ideal.Quotient.mk (IB ^ m) β)) := by
  have e : QB.generator h = Φ (β ⊗ₜ Q.generator hx) := by
    apply Subtype.ext
    rw [hΦ ν x hx β]
    rfl
  show tensorCoordinateHom κ J w aMS canS hJ hν hκ hbij haM (Φ.symm (QB.generator h)) = _
  rw [e, AlgEquiv.symm_apply_apply, tensorCoordinateHom_tmul, balancedCoordinateMap_apply]
  congr 2
  apply Subtype.ext
  show (bigradedMonomial ν x).coeff ν = x
  simp [bigradedMonomial, AddMonoidAlgebra.coeff_single]

end

section

open TensorProduct

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {QB : BigradedData B KB} {IB : Ideal B}
  [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]
  {aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m} {canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m}

lemma coeff_eq_zero_of_basisCombination_mem (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    {φ : K →+* KB} {Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra}
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u) (t : Fin J.rank → T)
    (ht : basisCombination can J.degree (fun l => φ (w l)) ν t ∈ IB ^ m • QB.piece ν) (l0 : Fin J.rank) (hl0 : J.degree l0 = ν) :
    t l0 = 0 := by
  classical
  have hv : ∀ l, φ (w l) ∈ QB.piece (J.degree l) := fun l => map_mem_gradedPiece_baseChange hΦ (hJ.1 l)
  have hmem : ∀ l, algebraMap B KB (quotientLift (IB ^ m) (can (t l))) * φ (w l) ∈ QB.piece (J.degree l) := fun l => by
    rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (hv l)
  let y : Fin J.rank → QB.piece ν := fun l => if h : J.degree l = ν then ⟨_, h ▸ hmem l⟩ else 0
  have hsum : ((∑ l, y l : QB.piece ν) : KB) = basisCombination can J.degree (fun l => φ (w l)) ν t := by
    rw [Submodule.coe_sum]
    unfold basisCombination
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases h : J.degree l = ν
    · simp only [y, dif_pos h, if_pos h]
    · simp only [y, dif_neg h, if_neg h, ZeroMemClass.coe_zero]
  have hz := gradedPieceCoordinateMap_eq_zero_of_mem_smul (aMS := aMS) (canS := canS) hJ hν hκ hbij haM Φ
    (y := ((∑ l, y l : QB.piece ν) : KB)) (by rw [hsum]; exact ht) (∑ l, y l).2
  simp only [Subtype.coe_eta, map_sum] at hz
  have hyl : ∀ l, gradedPieceCoordinateMap κ J w aMS canS hJ hν hκ hbij haM Φ (y l) l0 =
      if J.degree l = ν then (if l0 = l then t l else 0) else 0 := by
    intro l
    by_cases h : J.degree l = ν
    · rw [if_pos h]
      have hx : w l ∈ Q.piece ν := h ▸ hJ.1 l
      have e1 : y l = ⟨_, h ▸ hmem l⟩ := dif_pos h
      rw [e1, gradedPieceCoordinateMap_algebraMap_mul hJ hν hκ hbij haM hΦ _ hx, quotient_mk_quotientLift, ← hcan,
        tensorQuotientEquiv_canonical, tensorCoordinateMap_tmul]
      dsimp only
      have hlift : quotientLift (Q.baseIdeal ^ m) (1 : A ⧸ Q.baseIdeal ^ m) • w l - w l ∈ Q.baseIdeal ^ m • Q.piece ν := by
        have h1 : quotientLift (Q.baseIdeal ^ m) (1 : A ⧸ Q.baseIdeal ^ m) - 1 ∈ Q.baseIdeal ^ m := by
          rw [← Ideal.Quotient.eq, quotient_mk_quotientLift, map_one]
        have h2 := Submodule.smul_mem_smul h1 hx
        rwa [sub_smul, one_smul] at h2
      have hx1 : quotientLift (Q.baseIdeal ^ m) (1 : A ⧸ Q.baseIdeal ^ m) • w l ∈ Q.piece ν := Submodule.smul_mem _ _ hx
      rw [jetCoordinates_congr hJ hν hx1 hx hlift]
      subst h
      rw [jetCoordinates_jet hJ l]
      by_cases hl : l0 = l <;> simp [hl]
    · rw [if_neg h]
      have e1 : y l = 0 := dif_neg h
      rw [e1, map_zero]
      rfl
  have h3 := congrFun hz l0
  rw [Finset.sum_apply] at h3
  simp only [hyl] at h3
  rw [Finset.sum_eq_single l0 (fun l _ hl => by simp [Ne.symm hl]) (by simp)] at h3
  simpa [hl0] using h3

end

section

open TensorProduct

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {QB : BigradedData B KB} {IB : Ideal B}
  [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]
  {aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m} {canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m}
  {φ : K →+* KB} {Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra}

omit [Algebra k A] in
lemma reesAlgebra_eq_sum_reesMonomial (s : Q.bigradedAlgebra) :
    s = ∑ μ ∈ (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff.support, Q.generator (coeff_mem_gradedPiece Q s.2 μ) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact (AddMonoidAlgebra.sum_coeff_single (s : AddMonoidAlgebra K (ℕ × ℕ))).symm

lemma mem_span_image_of_mem_gradedPiece
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    {ν : ℕ × ℕ} {y : KB} (hy : y ∈ QB.piece ν) : y ∈ Submodule.span B (φ '' (Q.piece ν : Set K)) := by
  classical
  have key : ∀ z : B ⊗[A] Q.bigradedAlgebra,
      ((Φ z : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν ∈ Submodule.span B (φ '' (Q.piece ν : Set K)) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]; simp
    | tmul b s =>
      rw [reesAlgebra_eq_sum_reesMonomial s, TensorProduct.tmul_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
        AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Submodule.sum_mem _ (fun μ _ => ?_)
      rw [hΦ, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, coeff_mem_gradedPiece Q s.2 μ, rfl⟩)
      · exact Submodule.zero_mem _
    | add z z' hz hz' =>
      rw [map_add, Subalgebra.coe_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      exact Submodule.add_mem _ hz hz'
  have h := key (Φ.symm (QB.generator hy))
  rw [AlgEquiv.apply_symm_apply] at h
  change (Finsupp.single ν y) ν ∈ _ at h
  rwa [Finsupp.single_eq_same] at h

end

section

open TensorProduct

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {T : Type u} [CommRing T] [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] {QB : BigradedData B KB} {IB : Ideal B}
  [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]
  {aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m} {canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m}
  {φ : K →+* KB} {Φ : B ⊗[A] Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra}

omit [Algebra k A] in
lemma map_smul_eq_algebraMap_mul (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B)) (α : A) (x : K) :
    φ (α • x) = algebraMap B KB (algebraMap A B α) * φ x := by
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h := RingHom.congr_fun hφ α
  simpa using h

omit [Algebra k A] in
lemma map_mem_smul_gradedPiece (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hIB : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.baseIdeal ^ m • Q.piece ν) :
    φ x ∈ IB ^ m • QB.piece ν := by
  refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) (fun x y hx hy => ?_)
  · rw [map_smul_eq_algebraMap_mul hφ, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (hIB (Ideal.mem_map_of_mem _ ha)) (map_mem_gradedPiece_baseChange hΦ hy)
  · rw [map_add]
    exact Submodule.add_mem _ hx hy

lemma exists_isBasisRepresentation_map (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hIB : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m)
    (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u) {x : K} (hx : x ∈ Q.piece ν) :
    ∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (φ x) t := by
  classical
  have hv : ∀ l, φ (w l) ∈ QB.piece (J.degree l) := fun l => map_mem_gradedPiece_baseChange hΦ (hJ.1 l)
  have hD := isJetRepresentation_jetCoordinates hJ hν hx
  refine ⟨fun l => algebraMap (powerSubalgebra k Q.baseIdeal q) T (jetCoordinates κ J w ν x l), ?_⟩
  refine isBasisRepresentation_of_lift hv (fun l => algebraMap A B (jetCoeffLift κ (jetCoordinates κ J w ν x l)))
    (fun l _ => ?_) ?_
  · beta_reduce
    rw [← hcan, AlgHom.commutes, ← haM, show jetCoeffLift κ (jetCoordinates κ J w ν x l) =
      quotientLift (Q.baseIdeal ^ m) (κ (jetCoordinates κ J w ν x l)) from rfl, quotient_mk_quotientLift, ← hκ,
      AlgHom.commutes]
  · beta_reduce
    have h2 := map_mem_smul_gradedPiece hΦ hφ hIB
      (show x - jetCombination J w ν (fun i => jetCoeffLift κ (jetCoordinates κ J w ν x i)) ∈ _ from hD)
    unfold jetCombination at h2
    rw [map_sub, map_sum] at h2
    have hsum : (∑ l, if J.degree l = ν then
          algebraMap B KB (algebraMap A B (jetCoeffLift κ (jetCoordinates κ J w ν x l))) * φ (w l) else 0) =
        ∑ l, φ (if J.degree l = ν then jetCoeffLift κ (jetCoordinates κ J w ν x l) • w l else 0) := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs
      · rw [map_smul_eq_algebraMap_mul hφ]
      · rw [map_zero]
    rw [hsum]
    exact h2

lemma exists_isBasisRepresentation_algebraMap_mul_jet (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hIB : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m)
    (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u) (l : Fin J.rank) (hl : J.degree l = ν) (β : B) :
    ∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (algebraMap B KB β * φ (w l)) t := by
  classical
  have hv : ∀ l, φ (w l) ∈ QB.piece (J.degree l) := fun l => map_mem_gradedPiece_baseChange hΦ (hJ.1 l)
  have hwl : φ (w l) ∈ QB.piece ν := hl ▸ hv l
  have hcls : ∀ β β' : B, Ideal.Quotient.mk (IB ^ m) β = Ideal.Quotient.mk (IB ^ m) β' →
      (∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (algebraMap B KB β * φ (w l)) t) →
      ∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (algebraMap B KB β' * φ (w l)) t := by
    rintro β β' h ⟨t, ht⟩
    exact ⟨t, isBasisRepresentation_of_sub_mem hv ht (algebraMap_mul_sub_mem_of_quotient_eq h hwl)⟩
  suffices H : ∀ z : (A ⧸ Q.baseIdeal ^ m) ⊗[powerSubalgebra k Q.baseIdeal q] T, ∀ β : B,
      Algebra.TensorProduct.productMap aMS canS z = Ideal.Quotient.mk (IB ^ m) β →
      ∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (algebraMap B KB β * φ (w l)) t by
    obtain ⟨z, hz⟩ := hbij.2 (Ideal.Quotient.mk (IB ^ m) β)
    exact H z β hz
  intro z
  induction z using TensorProduct.induction_on with
  | zero =>
    intro β hβ
    refine hcls 0 β ?_ ⟨0, ?_⟩
    · rw [map_zero] at hβ
      rw [map_zero, hβ]
    · rw [map_zero, zero_mul]
      exact isBasisRepresentation_zero hv ν
  | tmul α u =>
    intro β hβ
    have hx0 : quotientLift (Q.baseIdeal ^ m) α • w l ∈ Q.piece ν := Submodule.smul_mem _ _ (hl ▸ hJ.1 l)
    obtain ⟨t0, ht0⟩ := exists_isBasisRepresentation_map hJ hν hκ hbij haM hΦ hφ hIB can hcan hx0
    have h1 := isBasisRepresentation_smul hv ht0 (quotientLift (IB ^ m) (can u)) u (quotient_mk_quotientLift _ _)
    rw [map_smul_eq_algebraMap_mul hφ, ← mul_assoc, ← map_mul] at h1
    refine hcls _ β ?_ ⟨_, h1⟩
    rw [← hβ, Algebra.TensorProduct.productMap_apply_tmul, map_mul, quotient_mk_quotientLift, ← haM,
      quotient_mk_quotientLift, hcan, mul_comm]
  | add z z' hz hz' =>
    intro β hβ
    obtain ⟨t1, ht1⟩ := hz (quotientLift (IB ^ m) (Algebra.TensorProduct.productMap aMS canS z))
      (quotient_mk_quotientLift _ _).symm
    obtain ⟨t2, ht2⟩ := hz' (quotientLift (IB ^ m) (Algebra.TensorProduct.productMap aMS canS z'))
      (quotient_mk_quotientLift _ _).symm
    have h3 := isBasisRepresentation_add hv ht1 ht2
    rw [← add_mul, ← map_add] at h3
    refine hcls _ β ?_ ⟨_, h3⟩
    rw [map_add, quotient_mk_quotientLift, quotient_mk_quotientLift, ← map_add, hβ]

private lemma exists_isBasisRepresentation_finsetSum {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB]
    {QB : BigradedData B KB} {IB : Ideal B} {m : ℕ} {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m} {r : ℕ}
    {deg : Fin r → ℕ × ℕ} {v : Fin r → KB} (hv : ∀ l, v l ∈ QB.piece (deg l)) (ν : ℕ × ℕ) {ι : Type*}
    (s : Finset ι) (f : ι → KB) :
    (∀ i ∈ s, ∃ t, IsBasisRepresentation QB can deg v ν (f i) t) →
      ∃ t, IsBasisRepresentation QB can deg v ν (∑ i ∈ s, f i) t := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty]
    exact ⟨0, isBasisRepresentation_zero hv ν⟩
  · intro a s ha ih hf
    rw [Finset.sum_insert ha]
    obtain ⟨t1, h1⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨t2, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨_, isBasisRepresentation_add hv h1 h2⟩

lemma exists_isBasisRepresentation_of_mem_span (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hIB : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m)
    (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u) {y : KB} (hy : y ∈ Submodule.span B (φ '' (Q.piece ν : Set K))) :
    ∃ t, IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν y t := by
  classical
  have hv : ∀ l, φ (w l) ∈ QB.piece (J.degree l) := fun l => map_mem_gradedPiece_baseChange hΦ (hJ.1 l)
  have hmul : ∀ (β : B) (y : KB) (t : Fin J.rank → T),
      IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν y t →
      ∃ t', IsBasisRepresentation QB can J.degree (fun l => φ (w l)) ν (algebraMap B KB β * y) t' := by
    intro β y t ht
    obtain ⟨t', ht'⟩ := exists_isBasisRepresentation_finsetSum hv ν Finset.univ
      (fun l => if J.degree l = ν then algebraMap B KB (β * quotientLift (IB ^ m) (can (t l))) * φ (w l) else 0)
      (fun l _ => by
        by_cases h : J.degree l = ν
        · simp only [if_pos h]
          exact exists_isBasisRepresentation_algebraMap_mul_jet hJ hν hκ hbij haM hΦ hφ hIB can hcan l h _
        · simp only [if_neg h]
          exact ⟨0, isBasisRepresentation_zero hv ν⟩)
    refine ⟨t', isBasisRepresentation_of_sub_mem hv ht' ?_⟩
    have hsum : (∑ l, if J.degree l = ν then algebraMap B KB (β * quotientLift (IB ^ m) (can (t l))) * φ (w l) else 0) =
        algebraMap B KB β * basisCombination can J.degree (fun l => φ (w l)) ν t := by
      unfold basisCombination
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      split_ifs
      · rw [map_mul, mul_assoc]
      · rw [mul_zero]
    rw [hsum]
    have h2 := Submodule.neg_mem _ (Submodule.smul_mem _ β
      (show y - basisCombination can J.degree (fun l => φ (w l)) ν t ∈ IB ^ m • QB.piece ν from ht))
    convert h2 using 1
    rw [Algebra.smul_def]
    ring
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact exists_isBasisRepresentation_map hJ hν hκ hbij haM hΦ hφ hIB can hcan hx
  | zero => exact ⟨0, isBasisRepresentation_zero hv ν⟩
  | add y y' _ _ h1 h2 =>
    obtain ⟨t1, h1⟩ := h1
    obtain ⟨t2, h2⟩ := h2
    exact ⟨_, isBasisRepresentation_add hv h1 h2⟩
  | smul b y _ h =>
    obtain ⟨t, ht⟩ := h
    rw [Algebra.smul_def]
    exact hmul b y t ht

theorem isGradedBasis_baseChange (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap aMS canS))
    (haM : ∀ a : A, aMS (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a))
    (hΦ : ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
      ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) =
        AddMonoidAlgebra.single ν (algebraMap B KB b * φ x))
    (hφ : φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B))
    (hIB : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m)
    (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u) : IsGradedBasis QB can J.degree (fun l => φ (w l)) ν := by
  exact ⟨fun y hy => exists_isBasisRepresentation_of_mem_span hJ hν hκ hbij haM hΦ hφ hIB can hcan
      (mem_span_image_of_mem_gradedPiece hΦ hy),
    fun t ht l hl => coeff_eq_zero_of_basisCombination_mem hJ hν hκ hbij haM hΦ can hcan t ht l hl⟩

end

section

variable {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B} {m : ℕ}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m} {r : ℕ} {deg : Fin r → ℕ × ℕ}

lemma basisCoordinates_zero {v : Fin r → KB} (hv : ∀ l, v l ∈ QB.piece (deg l)) {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν) :
    basisCoordinates QB can deg v ν 0 = 0 := by
  funext l
  rw [basisCoordinates_eq hv hB (Submodule.zero_mem _) (isBasisRepresentation_zero hv ν) l]
  simp

lemma basisCoordinates_sum {v : Fin r → KB} (hv : ∀ l, v l ∈ QB.piece (deg l)) {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg v ν)
    {ι : Type*} (s : Finset ι) (f : ι → KB) (hf : ∀ i, f i ∈ QB.piece ν) :
    basisCoordinates QB can deg v ν (∑ i ∈ s, f i) = ∑ i ∈ s, basisCoordinates QB can deg v ν (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [basisCoordinates_zero hv hB]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      basisCoordinates_add hv hB (hf a) (Submodule.sum_mem _ fun i _ => hf i), ih]

private lemma basisCoordinates_sum_ite_lift {v : Fin r → KB} (hv : ∀ l, v l ∈ QB.piece (deg l)) {ν : ℕ × ℕ}
    (hB : IsGradedBasis QB can deg v ν) {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] (c : ι → T)
    (y : ι → KB) (hy : ∀ a, p a → y a ∈ QB.piece ν) :
    basisCoordinates QB can deg v ν (∑ a, if p a then algebraMap B KB (quotientLift (IB ^ m) (can (c a))) * y a else 0) =
      fun s => ∑ a, if p a then c a * basisCoordinates QB can deg v ν (y a) s else 0 := by
  have hmem : ∀ a, (if p a then algebraMap B KB (quotientLift (IB ^ m) (can (c a))) * y a else 0) ∈ QB.piece ν := by
    intro a
    split_ifs with h
    · rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ (hy a h)
    · exact Submodule.zero_mem _
  rw [basisCoordinates_sum hv hB Finset.univ _ hmem]
  funext s
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · rw [basisCoordinates_smul hv hB (hy a h) _ (c a) (quotient_mk_lift_baseChange _)]
  · rw [basisCoordinates_zero hv hB]; rfl

lemma basisCoordinates_basisCombination {vX vY : Fin r → KB} (hvX : ∀ l, vX l ∈ QB.piece (deg l)) (hvY : ∀ l, vY l ∈ QB.piece (deg l))
    {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg vX ν) (t : Fin r → T) :
    basisCoordinates QB can deg vX ν (basisCombination can deg vY ν t) =
      fun s => ∑ l, (if deg l = ν then t l * basisCoordinates QB can deg vX ν (vY l) s else 0) := by
  unfold basisCombination
  exact basisCoordinates_sum_ite_lift hvX hB (fun l => deg l = ν) t vY (fun l hl => hl ▸ hvY l)

lemma basisCoordinates_of_isBasisRepresentation {vX vY : Fin r → KB} (hvX : ∀ l, vX l ∈ QB.piece (deg l)) (hvY : ∀ l, vY l ∈ QB.piece (deg l))
    {ν : ℕ × ℕ} (hB : IsGradedBasis QB can deg vX ν) {y : KB} (hy : y ∈ QB.piece ν) {t : Fin r → T}
    (h : IsBasisRepresentation QB can deg vY ν y t) :
    basisCoordinates QB can deg vX ν y =
      fun s => ∑ l, (if deg l = ν then t l * basisCoordinates QB can deg vX ν (vY l) s else 0) := by
  rw [basisCoordinates_congr hvX hB hy (basisCombination_mem hvY ν t) h]
  exact basisCoordinates_basisCombination hvX hvY hB t

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m}

variable (κ J w QB can) in
def IsCompatibleSide (X : A →+* B) (φX : K →+* KB) (σX : powerSubalgebra k Q.baseIdeal q →+* T) : Prop :=
  φX.comp (algebraMap A K) = (algebraMap B KB).comp X ∧ (Q.baseIdeal ^ m).map X ≤ IB ^ m ∧
  (∀ c, Ideal.Quotient.mk (IB ^ m) (X (jetCoeffLift κ c)) = can (σX c)) ∧ (∀ ν x, x ∈ Q.piece ν → φX x ∈ QB.piece ν) ∧
  (∀ ν : ℕ × ℕ, ν.1 + ν.2 ≤ J.degreeBound → IsGradedBasis QB can J.degree (fun l => φX (w l)) ν)

lemma map_jet_mem_gradedPiece {X : A →+* B} {φX : K →+* KB} {σX : powerSubalgebra k Q.baseIdeal q →+* T} (hJ : Q.IsJetBasis q m κ J w)
    (hS : IsCompatibleSide κ J w QB can X φX σX) (l : Fin J.rank) : φX (w l) ∈ QB.piece (J.degree l) := by
  exact hS.2.2.2.1 _ _ (hJ.1 l)

private lemma compatibleSide_map_smul {X : A →+* B} {φX : K →+* KB} {σX : powerSubalgebra k Q.baseIdeal q →+* T}
    (hS : IsCompatibleSide κ J w QB can X φX σX) (a : A) (x : K) : φX (a • x) = algebraMap B KB (X a) * φX x := by
  rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply φX (algebraMap A K), hS.1, RingHom.comp_apply]

private lemma compatibleSide_map_mem_smul {X : A →+* B} {φX : K →+* KB} {σX : powerSubalgebra k Q.baseIdeal q →+* T}
    (hS : IsCompatibleSide κ J w QB can X φX σX) {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.baseIdeal ^ m • Q.piece ν) :
    φX x ∈ IB ^ m • QB.piece ν := by
  refine Submodule.smul_induction_on hx (fun a ha y hy => ?_) (fun y z hy hz => ?_)
  · rw [compatibleSide_map_smul hS, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (hS.2.1 (Ideal.mem_map_of_mem X ha)) (hS.2.2.2.1 _ _ hy)
  · rw [map_add]; exact Submodule.add_mem _ hy hz

lemma isBasisRepresentation_map_of_isJetRepresentation {X : A →+* B} {φX : K →+* KB} {σX : powerSubalgebra k Q.baseIdeal q →+* T} (hJ : Q.IsJetBasis q m κ J w)
    (hS : IsCompatibleSide κ J w QB can X φX σX) {ν : ℕ × ℕ} {x : K} {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q}
    (hD : JetRepresents κ J w ν x D) :
    IsBasisRepresentation QB can J.degree (fun l => φX (w l)) ν (φX x) (fun l => σX (D l)) := by
  have hv : ∀ l, φX (w l) ∈ QB.piece (J.degree l) := map_jet_mem_gradedPiece hJ hS
  refine isBasisRepresentation_of_lift hv (fun l => X (jetCoeffLift κ (D l))) (fun l _ => hS.2.2.1 (D l)) ?_
  have hD' : x - jetCombination J w ν (fun i => jetCoeffLift κ (D i)) ∈ Q.baseIdeal ^ m • Q.piece ν := hD
  have h := compatibleSide_map_mem_smul hS hD'
  simp only [jetCombination, map_sub, map_sum] at h
  have e : ∑ l, φX (if J.degree l = ν then jetCoeffLift κ (D l) • w l else 0) =
      ∑ l, (if J.degree l = ν then algebraMap B KB (X (jetCoeffLift κ (D l))) * φX (w l) else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · exact compatibleSide_map_smul hS _ _
    · exact map_zero _
  rw [e] at h
  exact h

variable (QB can J w) in
noncomputable def transitionMatrix (φY φX : K →+* KB) : Matrix (Fin J.rank) (Fin J.rank) T :=
  fun s i => basisCoordinates QB can J.degree (fun l => φX (w l)) (J.degree i) (φY (w i)) s

lemma isBasisRepresentation_transitionMatrix {XY XX : A →+* B} {φY φX : K →+* KB} {σY σX : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hY : IsCompatibleSide κ J w QB can XY φY σY) (hX : IsCompatibleSide κ J w QB can XX φX σX)
    (i : Fin J.rank) :
    IsBasisRepresentation QB can J.degree (fun l => φX (w l)) (J.degree i) (φY (w i)) (fun s => transitionMatrix J w QB can φY φX s i) := by
  exact isBasisRepresentation_basisCoordinates (map_jet_mem_gradedPiece hJ hX) (hX.2.2.2.2 _ (J.degree_le i))
    (map_jet_mem_gradedPiece hJ hY i)

lemma transitionMatrix_of_deg_ne {φY φX : K →+* KB} {s i : Fin J.rank} (h : J.degree s ≠ J.degree i) : transitionMatrix J w QB can φY φX s i = 0 := by
  unfold transitionMatrix basisCoordinates
  split_ifs <;> simp [h]

lemma deg_eq_of_transitionMatrix_ne_zero {φY φX : K →+* KB} {s i : Fin J.rank} (h : transitionMatrix J w QB can φY φX s i ≠ 0) : J.degree s = J.degree i := by
  by_contra h'
  exact h (transitionMatrix_of_deg_ne h')

lemma basisCoordinates_change {XY XX : A →+* B} {φY φX : K →+* KB} {σY σX : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hY : IsCompatibleSide κ J w QB can XY φY σY) (hX : IsCompatibleSide κ J w QB can XX φX σX)
    {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {y : KB} (hy : y ∈ QB.piece ν) {t : Fin J.rank → T}
    (h : IsBasisRepresentation QB can J.degree (fun l => φY (w l)) ν y t) (s : Fin J.rank) :
    basisCoordinates QB can J.degree (fun l => φX (w l)) ν y s =
      ∑ l, (if J.degree l = ν then t l * transitionMatrix J w QB can φY φX s l else 0) := by
  have hvX := map_jet_mem_gradedPiece hJ hX
  have hvY := map_jet_mem_gradedPiece hJ hY
  rw [basisCoordinates_of_isBasisRepresentation hvX hvY (hX.2.2.2.2 ν hν) hy h]
  dsimp only
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · simp only [transitionMatrix, hl]
  · rfl

lemma transitionMatrix_mul_transitionMatrix {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb) :
    transitionMatrix J w QB can φa φb * transitionMatrix J w QB can φb φa = 1 := by
  ext s i
  have hvb := map_jet_mem_gradedPiece hJ hB
  have key := basisCoordinates_change hJ hA hB (J.degree_le i) (hvb i) (isBasisRepresentation_transitionMatrix hJ hB hA i) s
  rw [basisCoordinates_basisVector hvb i (hB.2.2.2.2 _ (J.degree_le i))] at key
  simp only at key
  rw [Matrix.mul_apply, Matrix.one_apply, key]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs with hl
  · ring
  · rw [transitionMatrix_of_deg_ne (φY := φb) (φX := φa) hl, mul_zero]

lemma sum_transitionMatrix_mul_unit {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb)
    (s : Fin J.rank) :
    ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.unitCoeff l) = σb (J.unitCoeff s) := by
  have hvb := map_jet_mem_gradedPiece hJ hB
  have h0 : (0 : ℕ × ℕ).1 + (0 : ℕ × ℕ).2 ≤ J.degreeBound := by simp
  have repA := isBasisRepresentation_map_of_isJetRepresentation hJ hA (jetRepresents_one hJ)
  have repB := isBasisRepresentation_map_of_isJetRepresentation hJ hB (jetRepresents_one hJ)
  rw [map_one] at repA repB
  have key := basisCoordinates_change hJ hA hB h0 QB.one_mem_piece repA s
  rw [basisCoordinates_eq hvb (hB.2.2.2.2 0 h0) QB.one_mem_piece repB s] at key
  have hu : ∀ l, J.degree l ≠ 0 → J.unitCoeff l = 0 := fun l hl => by
    by_contra h
    exact hl (J.unitCoeff_degree l h)
  calc ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.unitCoeff l)
      = ∑ l, (if J.degree l = 0 then σa (J.unitCoeff l) * transitionMatrix J w QB can φa φb s l else 0) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs with hl
        · ring
        · rw [hu l hl, map_zero, mul_zero]
    _ = σb (J.unitCoeff s) := by
        rw [← key]
        split_ifs with hs
        · rfl
        · rw [hu s hs, map_zero]

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m}

lemma sum_transitionMatrix_mul_structureConstant {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb)
    (i j : Fin J.rank) (hij : J.DegreesInRange i j) (s : Fin J.rank) :
    ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.mulCoeff i j l) =
      ∑ a, ∑ b, transitionMatrix J w QB can φa φb a i * transitionMatrix J w QB can φa φb b j * σb (J.mulCoeff a b s) := by
  classical
  have hva := map_jet_mem_gradedPiece hJ hA
  have hvb := map_jet_mem_gradedPiece hJ hB
  have jrep : ∀ a b : Fin J.rank, J.DegreesInRange a b →
      JetRepresents κ J w (J.degree a + J.degree b) (w a * w b) (J.mulCoeff a b) := by
    intro a b hab
    have h := jetRepresents_mul hJ hab (hJ.1 b) (jetRepresents_generator hJ a) (jetRepresents_generator hJ b)
    refine isJetRepresentation_congr h fun l _ => ?_
    rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [hc]
    · simp
    · intro c _ hc
      refine Finset.sum_eq_zero fun d _ => ?_
      simp [hc]
    · simp
  have hνb : (J.degree i + J.degree j).1 + (J.degree i + J.degree j).2 ≤ J.degreeBound := hij
  have hBν := hB.2.2.2.2 _ hνb
  have repA := isBasisRepresentation_map_of_isJetRepresentation hJ hA (jrep i j hij)
  have hprod_mem : φa (w i * w j) ∈ QB.piece (J.degree i + J.degree j) := by
    rw [map_mul]; exact QB.mul_mem_piece _ _ _ _ (hva i) (hva j)
  have key1 := basisCoordinates_change hJ hA hB hνb hprod_mem repA s
  have hmc : ∀ a b l, J.degree l ≠ J.degree a + J.degree b → J.mulCoeff a b l = 0 := fun a b l hl => by
    by_contra h
    exact hl (J.mulCoeff_degree a b l h)
  have lhs : ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.mulCoeff i j l) =
      basisCoordinates QB can J.degree (fun l => φb (w l)) (J.degree i + J.degree j) (φa (w i * w j)) s := by
    rw [key1]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs with hl
    · ring
    · rw [hmc i j l hl, map_zero, mul_zero]
  rw [lhs]
  have hi := isBasisRepresentation_transitionMatrix hJ hA hB i
  have hj := isBasisRepresentation_transitionMatrix hJ hA hB j
  have hCi := basisCombination_mem (can := can) hvb (J.degree i) (fun a => transitionMatrix J w QB can φa φb a i)
  have hCj := basisCombination_mem (can := can) hvb (J.degree j) (fun b => transitionMatrix J w QB can φa φb b j)
  have hdiff : φa (w i * w j) -
      basisCombination can J.degree (fun l => φb (w l)) (J.degree i) (fun a => transitionMatrix J w QB can φa φb a i) *
      basisCombination can J.degree (fun l => φb (w l)) (J.degree j) (fun b => transitionMatrix J w QB can φa φb b j) ∈
      IB ^ m • QB.piece (J.degree i + J.degree j) := by
    have e : ∀ x y X Y : KB, x * y - X * Y = (x - X) * y + X * (y - Y) := fun x y X Y => by ring
    rw [map_mul, e]
    exact Submodule.add_mem _ (smul_gradedPiece_mul_mem QB _ hi (hva j)) (mul_smul_gradedPiece_mem QB _ hCi hj)
  rw [basisCoordinates_congr hvb hBν hprod_mem (QB.mul_mem_piece _ _ _ _ hCi hCj) hdiff]
  have cprod : ∀ a b, J.degree a = J.degree i → J.degree b = J.degree j →
      basisCoordinates QB can J.degree (fun l => φb (w l)) (J.degree i + J.degree j) (φb (w a) * φb (w b)) s =
        σb (J.mulCoeff a b s) := by
    intro a b ha hb
    have hab : J.DegreesInRange a b := inRange_of_deg_eq J ha hb hij
    have rep := isBasisRepresentation_map_of_isJetRepresentation hJ hB (jrep a b hab)
    rw [map_mul, ha, hb] at rep
    rw [basisCoordinates_eq hvb hBν (by rw [← ha, ← hb]; exact QB.mul_mem_piece _ _ _ _ (hvb a) (hvb b)) rep s]
    split_ifs with hs
    · rfl
    · rw [hmc a b s (by rw [ha, hb]; exact hs), map_zero]
  have hmemA : ∀ a, J.degree a = J.degree i →
      φb (w a) * basisCombination can J.degree (fun l => φb (w l)) (J.degree j)
        (fun b => transitionMatrix J w QB can φa φb b j) ∈ QB.piece (J.degree i + J.degree j) := by
    intro a ha
    rw [← ha]; exact QB.mul_mem_piece _ _ _ _ (hvb a) hCj
  have expand : ∀ (t : Fin J.rank → T) (Y : KB),
      basisCombination can J.degree (fun l => φb (w l)) (J.degree i) t * Y =
        ∑ a, if J.degree a = J.degree i then algebraMap B KB (quotientLift (IB ^ m) (can (t a))) * (φb (w a) * Y) else 0 := by
    intro t Y
    simp only [basisCombination, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have expand2 : ∀ (t : Fin J.rank → T) (X : KB),
      X * basisCombination can J.degree (fun l => φb (w l)) (J.degree j) t =
        ∑ b, if J.degree b = J.degree j then algebraMap B KB (quotientLift (IB ^ m) (can (t b))) * (X * φb (w b)) else 0 := by
    intro t X
    simp only [basisCombination, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [expand, basisCoordinates_sum_ite_lift hvb hBν (fun a => J.degree a = J.degree i) _ _ hmemA]
  dsimp only
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · rw [expand2, basisCoordinates_sum_ite_lift hvb hBν (fun b => J.degree b = J.degree j) _ _
      (fun b hb => by rw [← ha, ← hb]; exact QB.mul_mem_piece _ _ _ _ (hvb a) (hvb b))]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hb
    · rw [cprod a b ha hb]; ring
    · rw [transitionMatrix_of_deg_ne hb]; ring
  · rw [transitionMatrix_of_deg_ne ha]; simp

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m}

lemma sum_transitionMatrix_mul_degreeShift {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb)
    (i s : Fin J.rank) :
    ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.levelMap i l) =
      ∑ a, transitionMatrix J w QB can φa φb a i * σb (J.levelMap a s) := by
  classical
  have hva := map_jet_mem_gradedPiece hJ hA
  have hvb := map_jet_mem_gradedPiece hJ hB
  by_cases hi : ∃ n n', J.degree i = (n, n' + 1)
  · obtain ⟨n, n', hin⟩ := hi
    have jrep : ∀ a, J.degree a = (n, n' + 1) → JetRepresents κ J w (n + 1, n') (w a) (J.levelMap a) := by
      intro a ha
      refine jetRepresents_of_lift hJ.1 (fun l => jetCoeffLift κ (J.levelMap a l))
        (fun l _ => quotient_mk_quotientLift _ _) ?_
      rw [jetCombination_eq_sum_subtype]
      exact hJ.2.2.2.2 a n n' ha
    have hν' : (n + 1, n').1 + (n + 1, n').2 ≤ J.degreeBound := by
      have := J.degree_le i
      rw [hin] at this
      simp only at this ⊢
      omega
    have hBν := hB.2.2.2.2 _ hν'
    have hle : QB.piece (J.degree i) ≤ QB.piece (n + 1, n') := by
      rw [hin]; exact QB.piece_step n n'
    have hmemA : φa (w i) ∈ QB.piece (n + 1, n') := hle (hva i)
    have hlm : ∀ a l, J.degree a = (n, n' + 1) → J.degree l ≠ (n + 1, n') → J.levelMap a l = 0 := by
      intro a l ha hl
      by_contra h
      obtain ⟨n0, n0', h1, h2⟩ := J.levelMap_degree a l h
      rw [ha] at h1
      simp only [Prod.mk.injEq] at h1
      apply hl
      rw [h2]
      simp only [Prod.mk.injEq]
      omega
    have repA := isBasisRepresentation_map_of_isJetRepresentation hJ hA (jrep i hin)
    have key1 := basisCoordinates_change hJ hA hB hν' hmemA repA s
    have lhs : ∑ l, transitionMatrix J w QB can φa φb s l * σa (J.levelMap i l) =
        basisCoordinates QB can J.degree (fun l => φb (w l)) (n + 1, n') (φa (w i)) s := by
      rw [key1]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · ring
      · rw [hlm i l hin hl, map_zero, mul_zero]
    rw [lhs]
    have hrep := isBasisRepresentation_transitionMatrix hJ hA hB i
    have hCi : basisCombination can J.degree (fun l => φb (w l)) (J.degree i)
        (fun a => transitionMatrix J w QB can φa φb a i) ∈ QB.piece (n + 1, n') :=
      hle (basisCombination_mem hvb _ _)
    rw [basisCoordinates_congr hvb hBν hmemA hCi (Submodule.smul_mono le_rfl hle hrep)]
    unfold basisCombination
    rw [basisCoordinates_sum_ite_lift hvb hBν (fun a => J.degree a = J.degree i) _ _
      (fun a ha => hle (ha ▸ hvb a))]
    dsimp only
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · have ha' : J.degree a = (n, n' + 1) := ha.trans hin
      have repB := isBasisRepresentation_map_of_isJetRepresentation hJ hB (jrep a ha')
      rw [basisCoordinates_eq hvb hBν (hle (ha ▸ hvb a)) repB s]
      split_ifs with hs
      · rfl
      · rw [hlm a s ha' hs, map_zero]
    · rw [transitionMatrix_of_deg_ne ha, zero_mul]
  · have h1 : ∀ l, J.levelMap i l = 0 := fun l => by
      by_contra h
      obtain ⟨n, n', h1, -⟩ := J.levelMap_degree i l h
      exact hi ⟨n, n', h1⟩
    have h2 : ∀ a, transitionMatrix J w QB can φa φb a i * σb (J.levelMap a s) = 0 := by
      intro a
      by_cases ha : J.degree a = J.degree i
      · have : J.levelMap a s = 0 := by
          by_contra h
          obtain ⟨n, n', h3, -⟩ := J.levelMap_degree a s h
          exact hi ⟨n, n', ha.symm.trans h3⟩
        rw [this, map_zero, mul_zero]
      · rw [transitionMatrix_of_deg_ne ha, zero_mul]
    simp [h1, h2]

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ} {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}
  {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] {QB : BigradedData B KB} {IB : Ideal B}
  {T : Type u} [CommRing T] {can : T →+* B ⧸ IB ^ m}

lemma exists_groupoidPoint_transitionMatrix {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb) :
    ∃ ε : J.BasisChange T, ε.source = σa ∧ ε.target = σb ∧ ε.matrix = transitionMatrix J w QB can φa φb := by
  have hinv := transitionMatrix_mul_transitionMatrix hJ hA hB
  refine ⟨⟨σa, σb, transitionMatrix J w QB can φa φb, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact ⟨⟨_, _, hinv, mul_eq_one_comm.mp hinv⟩, rfl⟩
  · exact fun s l h => deg_eq_of_transitionMatrix_ne_zero h
  · exact sum_transitionMatrix_mul_unit hJ hA hB
  · exact fun i j hij s => sum_transitionMatrix_mul_structureConstant hJ hA hB i j hij s
  · exact fun i s => sum_transitionMatrix_mul_degreeShift hJ hA hB i s

lemma jet_sub_sum_transitionMatrix_mem {XA XB : A →+* B} {φa φb : K →+* KB} {σa σb : powerSubalgebra k Q.baseIdeal q →+* T}
    (hJ : Q.IsJetBasis q m κ J w) (hA : IsCompatibleSide κ J w QB can XA φa σa) (hB : IsCompatibleSide κ J w QB can XB φb σb)
    (i : Fin J.rank) :
    φa (w i) - ∑ s : {s // J.degree s = J.degree i},
      algebraMap B KB (quotientLift (IB ^ m) (can (transitionMatrix J w QB can φa φb s.1 i))) * φb (w s.1) ∈
      IB ^ m • QB.piece (J.degree i) := by
  have h := isBasisRepresentation_transitionMatrix hJ hA hB i
  have e : (∑ s : {s // J.degree s = J.degree i},
      algebraMap B KB (quotientLift (IB ^ m) (can (transitionMatrix J w QB can φa φb s.1 i))) * φb (w s.1)) =
      basisCombination can J.degree (fun l => φb (w l)) (J.degree i) (fun s => transitionMatrix J w QB can φa φb s i) := by
    rw [sum_subtype_eq_sum_dite]
    simp only [basisCombination, dite_eq_ite]
  rw [e]
  exact h

end

lemma exists_frameHom_of_isUnit {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] (J : JetPresentation R) {T : Type u}
    [CommRing T] [Algebra k T] (aT bT : R →ₐ[k] T) (g : Matrix (Fin J.rank) (Fin J.rank) T) (hg : IsUnit g) :
    ∃ xT : FrameGroupoidRing k R J.rank →+* T, pointSource xT = (aT : R →+* T) ∧ pointTarget xT = (bT : R →+* T) ∧ pointMatrix xT = g := by
  classical
  let f : MvPolynomial (Fin J.rank × Fin J.rank) (TensorProduct k R R) →+* T :=
    MvPolynomial.eval₂Hom (Algebra.TensorProduct.productMap aT bT).toRingHom (fun p => g p.1 p.2)
  have hmap : (genericMatrixPolynomial k R J.rank).map f = g := by
    ext i j
    simp [genericMatrixPolynomial, f]
  have hdet : IsUnit (f (genericMatrixPolynomial k R J.rank).det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap]
    exact (Matrix.isUnit_iff_isUnit_det g).mp hg
  refine ⟨IsLocalization.Away.lift (genericMatrixPolynomial k R J.rank).det hdet, ?_, ?_, ?_⟩
  · unfold pointSource sourceMap
    ext x
    simp [f, IsLocalization.Away.lift, IsLocalization.lift_eq]
  · unfold pointTarget targetMap
    ext x
    simp [f, IsLocalization.Away.lift, IsLocalization.lift_eq]
  · unfold pointMatrix genericMatrix
    rw [Matrix.map_map]
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply, Function.comp_apply, IsLocalization.Away.lift]
    rw [IsLocalization.lift_eq]
    simp [f, genericMatrixPolynomial]

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetBasisBaseChange

private lemma isCompatibleSide_of_smooth_aux {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K]
    {Q : BigradedData A K} {𝔠 : Ideal A} (hR : IsReesData Q 𝔠 Q.baseIdeal) {q m : ℕ}
    {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)}
    {w : Fin J.rank → K} (hJ : Q.IsJetBasis q m κ J w)
    {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B] [IsLocalization (nonZeroDivisors B) KB]
    {QB : BigradedData B KB} {IB : Ideal B} {T : Type u} [CommRing T]
    [Algebra (powerSubalgebra k Q.baseIdeal q) T] [Algebra (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m)]
    [Algebra (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m)]
    (X : A →ₐ[k] B) (hX : (X : A →+* B).Smooth) (φX : K →+* KB)
    (hφX : φX.comp (algebraMap A K) = (algebraMap B KB).comp (X : A →+* B))
    (hQB : IsReesData QB (Ideal.map X 𝔠) (Ideal.map X Q.baseIdeal)) (hIB : Ideal.map X Q.baseIdeal = IB)
    (hκ : ∀ s, algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) s = κ s)
    (XM : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m)
    (hXM : ∀ a : A, XM (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (X a))
    (canS : T →ₐ[powerSubalgebra k Q.baseIdeal q] B ⧸ IB ^ m) (can : T →+* B ⧸ IB ^ m) (hcan : ∀ u, canS u = can u)
    (hbij : Function.Bijective (Algebra.TensorProduct.productMap XM canS)) :
    IsCompatibleSide κ J w QB can (X : A →+* B) φX (algebraMap (powerSubalgebra k Q.baseIdeal q) T) := by
  letI : Algebra A B := (X : A →+* B).toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq (fun r => (X.commutes r).symm)
  haveI : Algebra.Smooth A B := hX
  have hmap : ∀ I : Ideal A, Ideal.map (algebraMap A B) I = Ideal.map X I := fun _ => rfl
  obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k A K B KB φX hφX 𝔠 Q.baseIdeal Q QB hR (by rw [hmap, hmap]; exact hQB)
  have hIBm : (Q.baseIdeal ^ m).map (algebraMap A B) ≤ IB ^ m := by
    rw [Ideal.map_pow, hmap, hIB]
  have haM : ∀ a : A, XM (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a) := hXM
  refine ⟨hφX, le_of_eq (by rw [Ideal.map_pow]; exact congrArg (· ^ m) hIB), ?_, ?_, ?_⟩
  · intro c
    rw [← hcan, AlgHom.commutes]
    have h1 : algebraMap (powerSubalgebra k Q.baseIdeal q) (B ⧸ IB ^ m) c =
        XM (algebraMap (powerSubalgebra k Q.baseIdeal q) (A ⧸ Q.baseIdeal ^ m) c) := (XM.commutes c).symm
    rw [h1, hκ, ← quotient_mk_quotientLift (Q.baseIdeal ^ m) (κ c), hXM]
    rfl
  · intro ν x hx
    exact map_mem_gradedPiece_baseChange hΦ hx
  · intro ν hν
    exact isGradedBasis_baseChange hJ hν hκ hbij haM hΦ hφX hIBm can hcan

theorem exists_jet_transition_for_smooth_pair : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ExistsJetTransitionForSmoothPair := by
  unfold ExistsJetTransitionForSmoothPair
  intro k _ _ p _ _ e m hm hme A K _ _ _ _ _ _ _ Q c hR hP κ hκ J w hJ hpres B KB _ _ _ _ _ _ _ a b ha hb hab hac φa φb hφa hφb QB hQB l β aT bT can aM bM haM hbM hcA hcB hbijA hbijB
  have hA : IsCompatibleSide κ J w QB (can : powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β →+* B ⧸ Ideal.map a Q.baseIdeal ^ m) (a : A →+* B) φa (aT : (powerSubalgebra k Q.baseIdeal (p ^ e) →+* powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β)) := by
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := (κ : _ →+* _).toAlgebra
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β) :=
      (aT : _ →+* _).toAlgebra
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ Ideal.map a Q.baseIdeal ^ m) := ((aM.comp κ : _ →ₐ[k] _) : _ →+* _).toAlgebra
    let aMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ Ideal.map a Q.baseIdeal ^ m :=
      { (aM : _ →+* _) with commutes' := fun _ => rfl }
    let canS : powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ Ideal.map a Q.baseIdeal ^ m :=
      { (can : _ →+* _) with commutes' := fun s => DFunLike.congr_fun hcA s }
    exact isCompatibleSide_of_smooth_aux hR hJ a ha φa hφa hQB rfl (fun _ => rfl) aMS haM canS _ (fun _ => rfl)
      (hbijA aMS canS (fun _ => rfl) (fun _ => rfl))
  have hB : IsCompatibleSide κ J w QB (can : powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β →+* B ⧸ Ideal.map a Q.baseIdeal ^ m) (b : A →+* B) φb (bT : (powerSubalgebra k Q.baseIdeal (p ^ e) →+* powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β)) := by
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := (κ : _ →+* _).toAlgebra
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β) :=
      (bT : _ →+* _).toAlgebra
    letI : Algebra (powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ Ideal.map a Q.baseIdeal ^ m) := ((bM.comp κ : _ →ₐ[k] _) : _ →+* _).toAlgebra
    let bMS : A ⧸ Q.baseIdeal ^ m →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ Ideal.map a Q.baseIdeal ^ m :=
      { (bM : _ →+* _) with commutes' := fun _ => rfl }
    let canS : powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β →ₐ[powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ Ideal.map a Q.baseIdeal ^ m :=
      { (can : _ →+* _) with commutes' := fun s => DFunLike.congr_fun hcB s }
    exact isCompatibleSide_of_smooth_aux hR hJ b hb φb hφb (by rw [← hac, ← hab]; exact hQB) hab.symm (fun _ => rfl) bMS hbM canS _
      (fun _ => rfl) (hbijB bMS canS (fun _ => rfl) (fun _ => rfl))
  obtain ⟨ε, hεs, hεt, hεm⟩ := exists_groupoidPoint_transitionMatrix hJ hA hB
  have hunit : IsUnit (transitionMatrix J w QB (can : powerAdjoinSubalgebra k (Ideal.map a Q.baseIdeal) (p ^ e) l β →+* B ⧸ Ideal.map a Q.baseIdeal ^ m) φa φb) := hεm ▸ ε.matrix_unitCoeff
  obtain ⟨xT, hxs, hxt, hxm⟩ := exists_frameHom_of_isUnit J aT bT _ hunit
  refine ⟨xT, ?_, hxs, hxt, ?_⟩
  · exact (points_of_jetBasisChangeIdeal_iff _ _ J _ xT).2 ⟨ε, hεs.trans hxs.symm, hεt.trans hxt.symm, hεm.trans hxm.symm⟩
  · intro i
    rw [hxm]
    exact jet_sub_sum_transitionMatrix_mem hJ hA hB i

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
