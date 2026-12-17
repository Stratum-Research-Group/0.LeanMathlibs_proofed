import Desingularization.MathlibCompat.RingHom
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

lemma bigradedGenerator_congr {ν ν' : ℕ × ℕ} (hν : ν = ν') {x y : K} (h : x = y) (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν') :
    Q.generator hx = Q.generator hy := by
  subst hν; subst h; rfl

lemma ringHom_subtype_mk_congr {Λ : Type*} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) {a b : AddMonoidAlgebra K (ℕ × ℕ)} (h : a = b)
    (ha : a ∈ Q.bigradedAlgebra) (hb : b ∈ Q.bigradedAlgebra) : F ⟨a, ha⟩ = F ⟨b, hb⟩ := by
  subst h; rfl

lemma bigradedGenerator_zero (ν : ℕ × ℕ) : Q.generator (Submodule.zero_mem (Q.piece ν)) = 0 := by
  apply Subtype.ext
  show AddMonoidAlgebra.single ν (0 : K) = 0
  exact AddMonoidAlgebra.single_zero ν

lemma bigradedGenerator_add {ν : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν) :
    Q.generator (Submodule.add_mem _ hx hy) = Q.generator hx + Q.generator hy := by
  apply Subtype.ext
  show AddMonoidAlgebra.single ν (x + y) = AddMonoidAlgebra.single ν x + AddMonoidAlgebra.single ν y
  exact AddMonoidAlgebra.single_add ν x y

lemma bigradedGenerator_one : Q.generator Q.one_mem_piece = 1 := by
  apply Subtype.ext
  show AddMonoidAlgebra.single (0 : ℕ × ℕ) (1 : K) = 1
  rfl

lemma bigradedGenerator_mul {ν ν' : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ Q.piece ν') :
    Q.generator hx * Q.generator hy = Q.generator (Q.mul_mem_piece ν ν' x y hx hy) := by
  apply Subtype.ext
  show AddMonoidAlgebra.single ν x * AddMonoidAlgebra.single ν' y = AddMonoidAlgebra.single (ν + ν') (x * y)
  exact AddMonoidAlgebra.single_mul_single ν ν' x y

lemma bigradedGenerator_smul {ν : ℕ × ℕ} (a : A) {x : K} (hx : x ∈ Q.piece ν) :
    Q.generator (Submodule.smul_mem _ a hx) = algebraMap A Q.bigradedAlgebra a * Q.generator hx := by
  apply Subtype.ext
  show AddMonoidAlgebra.single ν (a • x) =
    AddMonoidAlgebra.single 0 (algebraMap A K a) * AddMonoidAlgebra.single ν x
  rw [AddMonoidAlgebra.single_mul_single, zero_add, Algebra.smul_def]

lemma algebraMap_eq_bigradedGenerator (a : A) : algebraMap A Q.bigradedAlgebra a = Q.generator (Submodule.smul_mem _ a Q.one_mem_piece) := by
  rw [bigradedGenerator_smul Q a Q.one_mem_piece, bigradedGenerator_one, mul_one]

lemma bigradedGenerator_sum {ν : ℕ × ℕ} {ι : Type*} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ Q.piece ν) :
    Q.generator (Submodule.sum_mem _ (fun i _ => h i) : ∑ i ∈ s, g i ∈ Q.piece ν) = ∑ i ∈ s, Q.generator (h i) := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  show AddMonoidAlgebra.single ν (∑ i ∈ s, g i) = ∑ i ∈ s, AddMonoidAlgebra.single ν (g i)
  exact map_sum (AddMonoidAlgebra.singleAddHom ν) g s

lemma eval_bigradedGenerator_eq_zero_of_mem_smul {Λ : Type*} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) (I : Ideal A)
    (hI : ∀ a ∈ I, F (algebraMap A Q.bigradedAlgebra a) = 0) {ν : ℕ × ℕ} {y : K} (hy : y ∈ I • Q.piece ν)
    (hy' : y ∈ Q.piece ν) : F (Q.generator hy') = 0 := by
  revert hy'
  refine Submodule.smul_induction_on' (p := fun y _ => ∀ hy' : y ∈ Q.piece ν, F (Q.generator hy') = 0) hy ?_ ?_
  · intro r hr n hn hy'
    rw [show Q.generator hy' = Q.generator (Submodule.smul_mem _ r hn) from rfl, bigradedGenerator_smul Q r hn, map_mul, hI r hr,
      zero_mul]
  · intro x hx z hz ihx ihz hy'
    have hx' : x ∈ Q.piece ν := Submodule.smul_le_right hx
    have hz' : z ∈ Q.piece ν := Submodule.smul_le_right hz
    rw [show Q.generator hy' = Q.generator (Submodule.add_mem _ hx' hz') from rfl, bigradedGenerator_add Q hx' hz', map_add, ihx hx', ihz hz',
      add_zero]

lemma smul_gradedPiece_mul_mem (I : Ideal A) {ν ν' : ℕ × ℕ} {x y : K} (hx : x ∈ I • Q.piece ν) (hy : y ∈ Q.piece ν') :
    x * y ∈ I • Q.piece (ν + ν') := by
  refine Submodule.smul_induction_on (p := fun x => x * y ∈ I • Q.piece (ν + ν')) hx ?_ ?_
  · intro r hr n hn
    rw [smul_mul_assoc]
    exact Submodule.smul_mem_smul hr (Q.mul_mem_piece ν ν' n y hn hy)
  · intro a b ha hb
    rw [add_mul]
    exact add_mem ha hb

lemma mul_smul_gradedPiece_mem (I : Ideal A) {ν ν' : ℕ × ℕ} {x y : K} (hx : x ∈ Q.piece ν) (hy : y ∈ I • Q.piece ν') :
    x * y ∈ I • Q.piece (ν + ν') := by
  rw [mul_comm, add_comm ν]
  exact smul_gradedPiece_mul_mem Q I hy hx

def bidegreeAntidiagonal (d : ℕ × ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((Finset.range (d.1 + 1) ×ˢ Finset.range (d.2 + 1)) ×ˢ
    (Finset.range (d.1 + 1) ×ˢ Finset.range (d.2 + 1))).filter (fun p => p.1 + p.2 = d)

lemma mem_bidegreeAntidiagonal {d : ℕ × ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} : p ∈ bidegreeAntidiagonal d ↔ p.1 + p.2 = d := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    refine Finset.mem_filter.mpr ⟨?_, h⟩
    obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := p
    obtain ⟨d1, d2⟩ := d
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at h
    simp only [Finset.mem_product, Finset.mem_range]
    omega

open AddMonoidAlgebra in
lemma eval_bigradedGenerator_mem_of_low_degree {Λ : Type*} [CommRing Λ] (F : Q.bigradedAlgebra →+* Λ) (I : Ideal Λ) (n₁ : ℕ)
    (hgen : Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} = Q.bigradedAlgebra)
    (D : ℕ × ℕ → Prop) (hD0 : ¬ D 0) (hDadd : ∀ a b, D (a + b) → D a ∨ D b)
    (H : ∀ ν (x : K) (hx : x ∈ Q.piece ν), ν.1 + ν.2 ≤ n₁ → D ν → F (Q.generator hx) ∈ I)
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) (hD : D ν) : F (Q.generator hx) ∈ I := by
  classical
  have key : ∀ f ∈ Algebra.adjoin A
      {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x},
      ∀ d, ∃ h : single d (f.coeff d) ∈ Q.bigradedAlgebra, D d → F ⟨_, h⟩ ∈ I := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf =>
      obtain ⟨ν', x', hx', hlow, rfl⟩ := hf
      intro d
      by_cases hd : d = ν'
      · subst hd
        have e : single d ((bigradedMonomial d x').coeff d) = bigradedMonomial d x' := by simp [bigradedMonomial]
        refine ⟨by rw [e]; exact Q.bigradedMonomial_mem hx', fun hDd => ?_⟩
        rw [ringHom_subtype_mk_congr Q F e _ (Q.bigradedMonomial_mem hx')]
        exact H d x' hx' hlow hDd
      · have e : single d ((bigradedMonomial ν' x').coeff d) = 0 := by
          simp [bigradedMonomial, Ne.symm hd]
        refine ⟨by rw [e]; exact Q.bigradedAlgebra.zero_mem, fun _ => ?_⟩
        rw [ringHom_subtype_mk_congr Q F e _ Q.bigradedAlgebra.zero_mem]
        exact (congrArg (· ∈ I) (map_zero F)).mpr I.zero_mem
    | algebraMap r =>
      intro d
      by_cases hd : d = 0
      · subst hd
        exact ⟨by
          have e : single (0 : ℕ × ℕ) ((algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) r).coeff 0) =
              algebraMap A _ r := by
            simp [AddMonoidAlgebra.coe_algebraMap]
          rw [e]; exact Q.bigradedAlgebra.algebraMap_mem r, fun h => absurd h hD0⟩
      · have e : single d ((algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) r).coeff d) = 0 := by
          simp [AddMonoidAlgebra.coe_algebraMap, Ne.symm hd]
        refine ⟨by rw [e]; exact Q.bigradedAlgebra.zero_mem, fun _ => ?_⟩
        rw [ringHom_subtype_mk_congr Q F e _ Q.bigradedAlgebra.zero_mem]
        exact (congrArg (· ∈ I) (map_zero F)).mpr I.zero_mem
    | add f g hf hg ihf ihg =>
      intro d
      obtain ⟨h1, h1'⟩ := ihf d
      obtain ⟨h2, h2'⟩ := ihg d
      have e : single d ((f + g).coeff d) = single d (f.coeff d) + single d (g.coeff d) := by
        rw [coeff_add, Finsupp.add_apply, single_add]
      refine ⟨by rw [e]; exact add_mem h1 h2, fun hDd => ?_⟩
      rw [ringHom_subtype_mk_congr Q F e _ (add_mem h1 h2)]
      have : (⟨_, add_mem h1 h2⟩ : Q.bigradedAlgebra) = ⟨_, h1⟩ + ⟨_, h2⟩ := rfl
      rw [this, map_add]
      exact I.add_mem (h1' hDd) (h2' hDd)
    | mul f g hf hg ihf ihg =>
      intro d
      choose h1 h1' using ihf
      choose h2 h2' using ihg
      have e : single d ((f * g).coeff d) = ∑ p ∈ bidegreeAntidiagonal d,
          single p.1 (f.coeff p.1) * single p.2 (g.coeff p.2) := by
        rw [coeff_mul_antidiag f g d (bidegreeAntidiagonal d) mem_bidegreeAntidiagonal]
        have := map_sum (singleAddHom d : K →+ AddMonoidAlgebra K (ℕ × ℕ))
          (fun p : (ℕ × ℕ) × (ℕ × ℕ) => f.coeff p.1 * g.coeff p.2) (bidegreeAntidiagonal d)
        simp only [singleAddHom_apply] at this
        rw [this]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [single_mul_single, mem_bidegreeAntidiagonal.mp hp]
      have hmem : ∀ p ∈ bidegreeAntidiagonal d,
          single p.1 (f.coeff p.1) * single p.2 (g.coeff p.2) ∈ Q.bigradedAlgebra :=
        fun p _ => mul_mem (h1 p.1) (h2 p.2)
      refine ⟨by rw [e]; exact Subalgebra.sum_mem _ hmem, fun hDd => ?_⟩
      rw [ringHom_subtype_mk_congr Q F e _ (Subalgebra.sum_mem _ hmem)]
      have : (⟨_, Subalgebra.sum_mem _ hmem⟩ : Q.bigradedAlgebra) =
          ∑ p ∈ bidegreeAntidiagonal d, (⟨_, h1 p.1⟩ : Q.bigradedAlgebra) * ⟨_, h2 p.2⟩ := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        rfl
      rw [this, map_sum]
      refine I.sum_mem fun p hp => ?_
      rw [map_mul]
      have hp' := mem_bidegreeAntidiagonal.mp hp
      rcases hDadd p.1 p.2 (by rw [hp']; exact hDd) with h | h
      · exact I.mul_mem_right _ (h1' p.1 h)
      · exact I.mul_mem_left _ (h2' p.2 h)
  obtain ⟨h, h'⟩ := key (bigradedMonomial ν x) (by rw [hgen]; exact Q.bigradedMonomial_mem hx) ν
  have e : single ν ((bigradedMonomial ν x).coeff ν) = bigradedMonomial ν x := by simp [bigradedMonomial]
  have := h' hD
  rwa [ringHom_subtype_mk_congr Q F e h (Q.bigradedMonomial_mem hx)] at this

end

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
  {Q : BigradedData A K} {q m : ℕ}

noncomputable def jetCoeffLift (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (c : powerSubalgebra k Q.baseIdeal q) : A :=
  quotientLift (Q.baseIdeal ^ m) (κ c)

lemma quotient_mk_jetCoeffLift (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (c : powerSubalgebra k Q.baseIdeal q) :
    Ideal.Quotient.mk (Q.baseIdeal ^ m) (jetCoeffLift κ c) = κ c :=
  Function.surjInv_eq _ _

noncomputable def jetCombination (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K) (ν : ℕ × ℕ) (e : Fin J.rank → A) : K :=
  ∑ i, if J.degree i = ν then e i • w i else 0

def JetRepresents (κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K) (ν : ℕ × ℕ)
    (x : K) (D : Fin J.rank → powerSubalgebra k Q.baseIdeal q) : Prop :=
  x - jetCombination J w ν (fun i => jetCoeffLift κ (D i)) ∈ Q.baseIdeal ^ m • Q.piece ν

def jetValue (J : JetPresentation (powerSubalgebra k Q.baseIdeal q)) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (ν : ℕ × ℕ)
    (D : Fin J.rank → powerSubalgebra k Q.baseIdeal q) (lam : Fin J.rank → Λ) : Λ :=
  ∑ i, if J.degree i = ν then σ (D i) * lam i else 0

lemma sum_subtype_eq_sum_dite {ι β : Type*} [Fintype ι] [AddCommMonoid β] (p : ι → Prop) [DecidablePred p]
    (g : {i // p i} → β) : ∑ i : {i // p i}, g i = ∑ i, if h : p i then g ⟨i, h⟩ else 0 := by
  symm
  rw [← Fintype.sum_subtype_add_sum_subtype p (fun i => if h : p i then g ⟨i, h⟩ else 0)]
  have h0 : ∑ i : {i // ¬ p i}, (if h : p i.1 then g ⟨i.1, h⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => dif_neg i.2
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.2

lemma sum_ite_eq_sum_of_eq_zero {ι β : Type*} [Fintype ι] [AddCommMonoid β] (p : ι → Prop) [DecidablePred p]
    (g : ι → β) (h : ∀ i, ¬ p i → g i = 0) : ∑ i, (if p i then g i else 0) = ∑ i, g i :=
  Finset.sum_congr rfl fun i _ => by
    by_cases hi : p i
    · rw [if_pos hi]
    · rw [if_neg hi, h i hi]

lemma sum_ite_sum_sum_comm {ι β : Type*} [Fintype ι] [AddCommMonoid β] (P : ι → ι → Prop) [∀ i j, Decidable (P i j)]
    (R : ι → Prop) [DecidablePred R] (G : ι → ι → ι → β) :
    ∑ l, (if R l then ∑ i, ∑ j, (if P i j then G i j l else 0) else 0) =
      ∑ i, ∑ j, (if P i j then ∑ l, (if R l then G i j l else 0) else 0) := by
  have h1 : ∀ l, (if R l then ∑ i, ∑ j, (if P i j then G i j l else 0) else 0) =
      ∑ i, ∑ j, (if P i j ∧ R l then G i j l else 0) := by
    intro l; by_cases hl : R l <;> simp [hl]
  have h2 : ∀ i j, (if P i j then ∑ l, (if R l then G i j l else 0) else 0) =
      ∑ l, (if P i j ∧ R l then G i j l else 0) := by
    intro i j; by_cases h : P i j <;> simp [h]
  simp only [h1, h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

variable {κ : powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m} {J : JetPresentation (powerSubalgebra k Q.baseIdeal q)} {w : Fin J.rank → K}

lemma jetCombination_def (ν : ℕ × ℕ) (e : Fin J.rank → A) : jetCombination J w ν e = ∑ i, if J.degree i = ν then e i • w i else 0 := rfl

lemma jetCombination_term_mem (hw : ∀ i, w i ∈ Q.piece (J.degree i)) (ν : ℕ × ℕ) (e : Fin J.rank → A) (i : Fin J.rank) :
    (if J.degree i = ν then e i • w i else 0) ∈ Q.piece ν := by
  split_ifs with h
  · exact Submodule.smul_mem _ _ (h ▸ hw i)
  · exact zero_mem _

lemma jetCombination_mem (hw : ∀ i, w i ∈ Q.piece (J.degree i)) (ν : ℕ × ℕ) (e : Fin J.rank → A) : jetCombination J w ν e ∈ Q.piece ν :=
  Submodule.sum_mem _ fun i _ => jetCombination_term_mem hw ν e i

lemma jetCombination_eq_sum_subtype (ν : ℕ × ℕ) (e : Fin J.rank → A) :
    jetCombination J w ν e = ∑ i : {i // J.degree i = ν}, e i.1 • w i.1 := by
  rw [sum_subtype_eq_sum_dite (fun i => J.degree i = ν) (fun i => e i.1 • w i.1)]
  unfold jetCombination
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : J.degree i = ν
  · rw [if_pos h, dif_pos h]
  · rw [if_neg h, dif_neg h]

lemma jetCombination_add (ν : ℕ × ℕ) (e e' : Fin J.rank → A) :
    jetCombination J w ν (fun i => e i + e' i) = jetCombination J w ν e + jetCombination J w ν e' := by
  unfold jetCombination
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [add_smul]

lemma jetCombination_zero (ν : ℕ × ℕ) : jetCombination J w ν (fun _ => (0 : A)) = 0 := by
  unfold jetCombination; simp

lemma jetCombination_smul (ν : ℕ × ℕ) (t : A) (e : Fin J.rank → A) :
    jetCombination J w ν (fun i => t * e i) = t • jetCombination J w ν e := by
  unfold jetCombination
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp [mul_smul]

lemma jetRepresents_of_lift (hw : ∀ i, w i ∈ Q.piece (J.degree i)) {ν : ℕ × ℕ} {x : K} {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q}
    (e : Fin J.rank → A) (he : ∀ i, J.degree i = ν → Ideal.Quotient.mk (Q.baseIdeal ^ m) (e i) = κ (D i))
    (h : x - jetCombination J w ν e ∈ Q.baseIdeal ^ m • Q.piece ν) : JetRepresents κ J w ν x D := by
  have h2 : jetCombination J w ν e - jetCombination J w ν (fun i => jetCoeffLift κ (D i)) =
      ∑ i, (if J.degree i = ν then (e i - jetCoeffLift κ (D i)) • w i else 0) := by
    unfold jetCombination
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [sub_smul]
  unfold JetRepresents
  have h3 : x - jetCombination J w ν (fun i => jetCoeffLift κ (D i)) =
      (x - jetCombination J w ν e) + (jetCombination J w ν e - jetCombination J w ν (fun i => jetCoeffLift κ (D i))) := by abel
  rw [h3, h2]
  refine add_mem h (Submodule.sum_mem _ fun i _ => ?_)
  split_ifs with hi
  · exact Submodule.smul_mem_smul (Ideal.Quotient.eq.mp (by rw [he i hi, quotient_mk_jetCoeffLift])) (hi ▸ hw i)
  · exact zero_mem _

lemma jetGenerator_mem (hJ : Q.IsJetBasis q m κ J w) (i : Fin J.rank) : w i ∈ Q.piece (J.degree i) := hJ.1 i

lemma jetRepresents_exists (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) : ∃ D, JetRepresents κ J w ν x D := by
  obtain ⟨c, hc, -⟩ := hJ.2.1 ν hν x hx
  refine ⟨fun i => if h : J.degree i = ν then c ⟨i, h⟩ else 0, ?_⟩
  unfold JetRepresents
  rw [jetCombination_eq_sum_subtype]
  have e : (∑ i : {i // J.degree i = ν},
      jetCoeffLift κ ((fun i => if h : J.degree i = ν then c ⟨i, h⟩ else 0) i.1) • w i.1) =
      ∑ i, quotientLift _ (κ (c i)) • w i.1 :=
    Finset.sum_congr rfl fun i _ => by simp only [jetCoeffLift, dif_pos i.2]
  rw [e]
  exact hc

lemma jetRepresents_unique (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) {D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h1 : JetRepresents κ J w ν x D) (h2 : JetRepresents κ J w ν x D')
    (i : Fin J.rank) (hi : J.degree i = ν) : D i = D' i := by
  unfold JetRepresents at h1 h2
  rw [jetCombination_eq_sum_subtype] at h1 h2
  have u := (hJ.2.1 ν hν x hx).unique (y₁ := fun i => D i.1) (y₂ := fun i => D' i.1) h1 h2
  exact congrFun u ⟨i, hi⟩

lemma eval_bigradedGenerator_of_jetRepresents (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (F : Q.bigradedAlgebra →+* Λ) (hlev : ∀ a ∈ Q.baseIdeal ^ m, F (algebraMap A Q.bigradedAlgebra a) = 0)
    (hσ : ∀ c, F (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c)
    {ν : ℕ × ℕ} {x : K} (hx : x ∈ Q.piece ν) {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) :
    F (Q.generator hx) = jetValue J σ ν D (fun i => F (Q.generator ((jetGenerator_mem hJ) i))) := by
  have hS := jetCombination_mem (jetGenerator_mem hJ) ν (fun i => jetCoeffLift κ (D i))
  have hxS : x - jetCombination J w ν (fun i => jetCoeffLift κ (D i)) ∈ Q.piece ν := sub_mem hx hS
  rw [bigradedGenerator_congr Q rfl (sub_add_cancel x (jetCombination J w ν (fun i => jetCoeffLift κ (D i)))).symm hx
    (Submodule.add_mem _ hxS hS), bigradedGenerator_add Q hxS hS, map_add, eval_bigradedGenerator_eq_zero_of_mem_smul Q F _ hlev hD hxS, zero_add]
  rw [bigradedGenerator_congr Q rfl (jetCombination_def ν _) hS (Submodule.sum_mem _ fun i _ => jetCombination_term_mem (jetGenerator_mem hJ) ν (fun i => jetCoeffLift κ (D i)) i)]
  rw [bigradedGenerator_sum Q Finset.univ _ (jetCombination_term_mem (jetGenerator_mem hJ) ν (fun i => jetCoeffLift κ (D i))), map_sum]
  unfold jetValue
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : J.degree i = ν
  · have hwi : w i ∈ Q.piece ν := h ▸ (jetGenerator_mem hJ) i
    rw [bigradedGenerator_congr Q rfl (if_pos h) _ (Submodule.smul_mem _ (jetCoeffLift κ (D i)) hwi), bigradedGenerator_smul Q _ hwi, map_mul,
      if_pos h, jetCoeffLift, hσ, bigradedGenerator_congr Q h.symm rfl hwi ((jetGenerator_mem hJ) i)]
  · rw [bigradedGenerator_congr Q rfl (if_neg h) _ (zero_mem _), bigradedGenerator_zero, map_zero, if_neg h]

lemma jetRepresents_one (hJ : Q.IsJetBasis q m κ J w) : JetRepresents κ J w 0 1 J.unitCoeff := by
  unfold JetRepresents; rw [jetCombination_eq_sum_subtype]; exact hJ.2.2.2.1

lemma jetRepresents_generator_mul (hJ : Q.IsJetBasis q m κ J w) (i j : Fin J.rank) (hij : J.DegreesInRange i j) :
    JetRepresents κ J w (J.degree i + J.degree j) (w i * w j) (J.mulCoeff i j) := by
  unfold JetRepresents; rw [jetCombination_eq_sum_subtype]; exact hJ.2.2.1 i j hij

lemma jetRepresents_zero (hJ : Q.IsJetBasis q m κ J w) (ν : ℕ × ℕ) : JetRepresents κ J w ν 0 0 :=
  jetRepresents_of_lift (jetGenerator_mem hJ) (fun _ => 0) (fun i _ => by simp) (by rw [jetCombination_zero, sub_zero]; exact zero_mem _)

lemma jetRepresents_add (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} {x y : K} {D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q}
    (h1 : JetRepresents κ J w ν x D) (h2 : JetRepresents κ J w ν y D') : JetRepresents κ J w ν (x + y) (D + D') := by
  refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun i => jetCoeffLift κ (D i) + jetCoeffLift κ (D' i)) (fun i _ => by simp [quotient_mk_jetCoeffLift]) ?_
  have e : x + y - jetCombination J w ν (fun i => jetCoeffLift κ (D i) + jetCoeffLift κ (D' i)) =
      (x - jetCombination J w ν (fun i => jetCoeffLift κ (D i))) + (y - jetCombination J w ν (fun i => jetCoeffLift κ (D' i))) := by
    rw [jetCombination_add]; abel
  rw [e]
  exact add_mem h1 h2

lemma jetRepresents_generator (hJ : Q.IsJetBasis q m κ J w) (i : Fin J.rank) :
    JetRepresents κ J w (J.degree i) (w i) (fun l => if l = i then 1 else 0) := by
  refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun l => if l = i then 1 else 0) (fun l _ => by split_ifs <;> simp) ?_
  have e : jetCombination J w (J.degree i) (fun l => if l = i then (1 : A) else 0) = w i := by
    unfold jetCombination
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [e, sub_self]
  exact zero_mem _

lemma jetValue_add {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (ν : ℕ × ℕ) (D D' : Fin J.rank → powerSubalgebra k Q.baseIdeal q)
    (lam : Fin J.rank → Λ) : jetValue J σ ν (D + D') lam = jetValue J σ ν D lam + jetValue J σ ν D' lam := by
  unfold jetValue
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [Pi.add_apply, RingHom.map_add, add_mul, add_zero]

lemma jetValue_single {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (i : Fin J.rank) (lam : Fin J.rank → Λ) :
    jetValue J σ (J.degree i) (fun l => if l = i then 1 else 0) lam = lam i := by
  unfold jetValue
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma jetValue_unit {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : Fin J.rank → Λ) :
    jetValue J σ 0 J.unitCoeff lam = ∑ l, σ (J.unitCoeff l) * lam l :=
  sum_ite_eq_sum_of_eq_zero _ _ fun l hl => by
    rw [show J.unitCoeff l = 0 from by_contra fun h => hl (J.unitCoeff_degree l h), map_zero, zero_mul]

lemma jetValue_structureConstant {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (i j : Fin J.rank) (lam : Fin J.rank → Λ) :
    jetValue J σ (J.degree i + J.degree j) (J.mulCoeff i j) lam = ∑ l, σ (J.mulCoeff i j l) * lam l :=
  sum_ite_eq_sum_of_eq_zero _ _ fun l hl => by
    rw [show J.mulCoeff i j l = 0 from by_contra fun h => hl (J.mulCoeff_degree i j l h), map_zero, zero_mul]

lemma jetCombination_mul_sub_eq (ν ν' : ℕ × ℕ) (a b : Fin J.rank → A) (C : Fin J.rank → Fin J.rank → Fin J.rank → A) :
    jetCombination J w ν a * jetCombination J w ν' b - jetCombination J w (ν + ν')
      (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then a i * b j * C i j l else 0) =
    ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
      (a i * b j) • (w i * w j - jetCombination J w (ν + ν') (fun l => C i j l)) else 0 := by
  have hA : ∀ i j, (if J.degree i = ν then a i • w i else 0) * (if J.degree j = ν' then b j • w j else 0) =
      if J.degree i = ν ∧ J.degree j = ν' then (a i * b j) • (w i * w j) else 0 := by
    intro i j
    by_cases hi : J.degree i = ν <;> by_cases hj : J.degree j = ν' <;> simp [hi, hj, smul_smul, mul_comm]
  have hB : jetCombination J w (ν + ν')
      (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then a i * b j * C i j l else 0) =
      ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
        ∑ l, (if J.degree l = ν + ν' then (a i * b j * C i j l) • w l else 0) else 0 := by
    rw [jetCombination_def, ← sum_ite_sum_sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · rfl
  rw [hB, jetCombination_def, jetCombination_def, Finset.sum_mul_sum]
  simp only [hA]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [jetCombination_def, smul_sub, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> simp [mul_smul]
  · simp

lemma jetRepresents_mul (hJ : Q.IsJetBasis q m κ J w) {ν ν' : ℕ × ℕ} (hlow : (ν + ν').1 + (ν + ν').2 ≤ J.degreeBound)
    {x y : K} (hy : y ∈ Q.piece ν')
    {Dx Dy : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (h1 : JetRepresents κ J w ν x Dx) (h2 : JetRepresents κ J w ν' y Dy) :
    JetRepresents κ J w (ν + ν') (x * y)
      (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then Dx i * Dy j * J.mulCoeff i j l else 0) := by
  refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
    jetCoeffLift κ (Dx i) * jetCoeffLift κ (Dy j) * jetCoeffLift κ (J.mulCoeff i j l) else 0) ?_ ?_
  · intro l _
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [quotient_mk_jetCoeffLift]
  · unfold JetRepresents at h1 h2
    have hSx := jetCombination_mem (jetGenerator_mem hJ) ν (fun i => jetCoeffLift κ (Dx i))
    have hsplit : x * y - jetCombination J w (ν + ν') (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
        jetCoeffLift κ (Dx i) * jetCoeffLift κ (Dy j) * jetCoeffLift κ (J.mulCoeff i j l) else 0) =
        (x - jetCombination J w ν (fun i => jetCoeffLift κ (Dx i))) * y +
        jetCombination J w ν (fun i => jetCoeffLift κ (Dx i)) * (y - jetCombination J w ν' (fun j => jetCoeffLift κ (Dy j))) +
        (jetCombination J w ν (fun i => jetCoeffLift κ (Dx i)) * jetCombination J w ν' (fun j => jetCoeffLift κ (Dy j)) -
          jetCombination J w (ν + ν') (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then
            jetCoeffLift κ (Dx i) * jetCoeffLift κ (Dy j) * jetCoeffLift κ (J.mulCoeff i j l) else 0)) := by ring
    rw [hsplit]
    refine add_mem (add_mem (smul_gradedPiece_mul_mem Q _ h1 hy) (mul_smul_gradedPiece_mem Q _ hSx h2)) ?_
    rw [jetCombination_mul_sub_eq ν ν' (fun i => jetCoeffLift κ (Dx i)) (fun j => jetCoeffLift κ (Dy j)) (fun i j l => jetCoeffLift κ (J.mulCoeff i j l))]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    split_ifs with hij
    · obtain ⟨hi, hj⟩ := hij
      have hin : J.DegreesInRange i j := by
        unfold JetPresentation.DegreesInRange; rw [hi, hj]; exact hlow
      have h3 := jetRepresents_generator_mul hJ i j hin
      unfold JetRepresents at h3
      rw [hi, hj] at h3
      exact Submodule.smul_mem _ _ h3
    · exact zero_mem _

lemma jetValue_mul_of_low_degree {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) {ν ν' : ℕ × ℕ}
    (hlow : (ν + ν').1 + (ν + ν').2 ≤ J.degreeBound) (Dx Dy : Fin J.rank → powerSubalgebra k Q.baseIdeal q) :
    jetValue J σ (ν + ν')
      (fun l => ∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then Dx i * Dy j * J.mulCoeff i j l else 0) lam.coords =
      jetValue J σ ν Dx lam.coords * jetValue J σ ν' Dy lam.coords := by
  unfold jetValue
  have step : ∀ l, (if J.degree l = ν + ν' then
      σ (∑ i, ∑ j, if J.degree i = ν ∧ J.degree j = ν' then Dx i * Dy j * J.mulCoeff i j l else 0) * lam.coords l
      else 0) = if J.degree l = ν + ν' then ∑ i, ∑ j, (if J.degree i = ν ∧ J.degree j = ν' then
        σ (Dx i) * σ (Dy j) * (σ (J.mulCoeff i j l) * lam.coords l) else 0) else 0 := by
    intro l
    split_ifs
    · rw [RingHom.map_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RingHom.map_finsetSum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · simp only [map_mul]; ring
      · simp
    · rfl
  rw [Finset.sum_congr rfl fun l _ => step l, sum_ite_sum_sum_comm, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : J.degree i = ν
  · by_cases hj : J.degree j = ν'
    · rw [if_pos ⟨hi, hj⟩, if_pos hi, if_pos hj]
      have hin : J.DegreesInRange i j := by
        unfold JetPresentation.DegreesInRange; rw [hi, hj]; exact hlow
      have hm := lam.mul_relation i j hin
      have hz : ∀ l, ¬ J.degree l = ν + ν' → σ (J.mulCoeff i j l) * lam.coords l = 0 := by
        intro l hl
        rw [show J.mulCoeff i j l = 0 from by_contra fun h => hl (by rw [J.mulCoeff_degree i j l h, hi, hj]),
          map_zero, zero_mul]
      have e2 : ∑ l, (if J.degree l = ν + ν' then σ (Dx i) * σ (Dy j) * (σ (J.mulCoeff i j l) * lam.coords l) else 0) =
          σ (Dx i) * σ (Dy j) * ∑ l, (if J.degree l = ν + ν' then σ (J.mulCoeff i j l) * lam.coords l else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> simp
      rw [e2, sum_ite_eq_sum_of_eq_zero _ _ hz, ← hm]
      ring
    · simp [hi, hj]
  · simp [hi]

lemma exists_unit_generators_of_levelPoint (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (P : Q.FibrePoint Λ) (h1 : P.LiesOnLevel m)
    (h2 : ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c) :
    ∃ i j, (∃ n, J.degree i = (n + 1, 0)) ∧ (∃ n', J.degree j = (0, n' + 1)) ∧
      IsUnit (P.eval (Q.generator (jetGenerator_mem hJ i)) * P.eval (Q.generator (jetGenerator_mem hJ j))) := by
  obtain ⟨n, n', m₁, m₂, hm₁, hm₂, hu⟩ := P.eval_spec
  have claim : ∀ (D : ℕ × ℕ → Prop), ¬ D 0 → (∀ a b, D (a + b) → D a ∨ D b) →
      ∀ ν (x : K) (hx : x ∈ Q.piece ν), D ν → IsUnit (P.eval (Q.generator hx)) →
        ∃ i, D (J.degree i) ∧ IsUnit (P.eval (Q.generator (jetGenerator_mem hJ i))) := by
    intro D hD0 hDadd ν x hx hD hunit
    by_contra hc
    push Not at hc
    have hmem := eval_bigradedGenerator_mem_of_low_degree Q P.eval (IsLocalRing.maximalIdeal Λ) J.degreeBound hpres.1 D hD0 hDadd ?_ hx hD
    · exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem)) hunit
    · intro ν' x' hx' hν' hD'
      rw [eval_bigradedGenerator_of_jetRepresents hJ σ P.eval h1 h2 hx' (jetRepresents_exists hJ hν' hx').choose_spec]
      unfold jetValue
      refine Ideal.sum_mem _ fun i _ => ?_
      split_ifs with hi
      · exact Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr
          (mem_nonunits_iff.mpr (hc i (by rw [hi]; exact hD'))))
      · exact Ideal.zero_mem _
  obtain ⟨i, ⟨hi2, hi1⟩, hui⟩ := claim (fun d => d.2 = 0 ∧ 1 ≤ d.1) (by simp)
    (by intro a b h; simp only [Prod.fst_add, Prod.snd_add] at h ⊢; omega) _ m₁ hm₁ (by simp)
    (isUnit_of_mul_isUnit_left hu)
  obtain ⟨j, ⟨hj1, hj2⟩, huj⟩ := claim (fun d => d.1 = 0 ∧ 1 ≤ d.2) (by simp)
    (by intro a b h; simp only [Prod.fst_add, Prod.snd_add] at h ⊢; omega) _ m₂ hm₂ (by simp)
    (isUnit_of_mul_isUnit_right hu)
  refine ⟨i, j, ⟨(J.degree i).1 - 1, ?_⟩, ⟨(J.degree j).2 - 1, ?_⟩, hui.mul huj⟩
  · refine Prod.ext ?_ ?_ <;> simp <;> omega
  · refine Prod.ext ?_ ?_ <;> simp <;> omega

noncomputable def levelPointToJetHom (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    [IsLocalRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (P : {P : Q.FibrePoint Λ // P.LiesOnLevel m ∧ ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c}) :
    J.AlgebraPoint Λ σ where
  coords i := P.1.eval (Q.generator (jetGenerator_mem hJ i))
  unit_relation := by
    have h := eval_bigradedGenerator_of_jetRepresents hJ σ P.1.eval P.2.1 P.2.2 Q.one_mem_piece (jetRepresents_one hJ)
    rw [bigradedGenerator_one, map_one, jetValue_unit] at h
    exact h.symm
  mul_relation := by
    intro i j hij
    have h := eval_bigradedGenerator_of_jetRepresents hJ σ P.1.eval P.2.1 P.2.2 (Q.mul_mem_piece _ _ _ _ (jetGenerator_mem hJ i) (jetGenerator_mem hJ j)) (jetRepresents_generator_mul hJ i j hij)
    rw [← bigradedGenerator_mul, map_mul, jetValue_structureConstant] at h
    exact h
  coords_spec := exists_unit_generators_of_levelPoint hJ hpres σ P.1 P.2.1 P.2.2

noncomputable def jetCoefficients (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) : Fin J.rank → powerSubalgebra k Q.baseIdeal q :=
  (jetRepresents_exists hJ hν hx).choose

lemma jetRepresents_jetCoefficients (hJ : Q.IsJetBasis q m κ J w) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) : JetRepresents κ J w ν x (jetCoefficients hJ hν hx) :=
  (jetRepresents_exists hJ hν hx).choose_spec

noncomputable def jetGradedValue (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) (ν : ℕ × ℕ) (x : Q.piece ν) : Λ :=
  if hν : ν.1 + ν.2 ≤ J.degreeBound then jetValue J σ ν (jetCoefficients hJ hν x.2) lam else 0

lemma jetValue_jetCoefficients (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν)
    {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) : jetValue J σ ν (jetCoefficients hJ hν hx) lam = jetValue J σ ν D lam := by
  unfold jetValue
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rw [jetRepresents_unique hJ hν hx (jetRepresents_jetCoefficients hJ hν hx) hD i hi]
  · rfl

lemma jetGradedValue_eq (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K} (hx : x ∈ Q.piece ν)
    {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) : jetGradedValue hJ σ lam ν ⟨x, hx⟩ = jetValue J σ ν D lam := by
  unfold jetGradedValue
  rw [dif_pos hν]
  exact jetValue_jetCoefficients hJ σ lam hν hx hD

noncomputable def jetGradedHom (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : Fin J.rank → Λ) (ν : ℕ × ℕ) : Q.piece ν →+ Λ where
  toFun := jetGradedValue hJ σ lam ν
  map_zero' := by
    by_cases hν : ν.1 + ν.2 ≤ J.degreeBound
    · rw [show (0 : Q.piece ν) = ⟨0, zero_mem _⟩ from rfl, jetGradedValue_eq hJ σ lam hν _ (jetRepresents_zero hJ ν)]
      unfold jetValue; simp
    · unfold jetGradedValue; rw [dif_neg hν]
  map_add' x y := by
    by_cases hν : ν.1 + ν.2 ≤ J.degreeBound
    · unfold jetGradedValue
      rw [dif_pos hν, dif_pos hν, dif_pos hν,
        jetValue_jetCoefficients hJ σ lam hν (x + y).2 (jetRepresents_add hJ (jetRepresents_jetCoefficients hJ hν x.2) (jetRepresents_jetCoefficients hJ hν y.2)),
        jetValue_add]
    · unfold jetGradedValue; rw [dif_neg hν, dif_neg hν, dif_neg hν, add_zero]

lemma jetGradedHom_one (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : J.AlgebraPoint Λ σ) : jetGradedHom hJ σ lam.coords 0 ⟨1, Q.one_mem_piece⟩ = 1 := by
  show jetGradedValue hJ σ lam.coords 0 ⟨1, Q.one_mem_piece⟩ = 1
  rw [jetGradedValue_eq hJ σ lam.coords (by simp) Q.one_mem_piece (jetRepresents_one hJ), jetValue_unit, lam.unit_relation]

lemma jetGradedHom_mul (hJ : Q.IsJetBasis q m κ J w) {Λ : Type u} [CommRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ)
    (lam : J.AlgebraPoint Λ σ) (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν')
    (hlow : (ν + ν').1 + (ν + ν').2 ≤ J.degreeBound) :
    jetGradedHom hJ σ lam.coords (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ =
      jetGradedHom hJ σ lam.coords ν x * jetGradedHom hJ σ lam.coords ν' y := by
  have hν : ν.1 + ν.2 ≤ J.degreeBound := by simp only [Prod.fst_add, Prod.snd_add] at hlow; omega
  have hν' : ν'.1 + ν'.2 ≤ J.degreeBound := by simp only [Prod.fst_add, Prod.snd_add] at hlow; omega
  show jetGradedValue hJ σ lam.coords (ν + ν') ⟨x * y, _⟩ = jetGradedValue hJ σ lam.coords ν x * jetGradedValue hJ σ lam.coords ν' y
  rw [jetGradedValue_eq hJ σ lam.coords hlow _ (jetRepresents_mul hJ hlow y.2 (jetRepresents_jetCoefficients hJ hν x.2) (jetRepresents_jetCoefficients hJ hν' y.2)),
    jetValue_mul_of_low_degree σ lam hlow]
  unfold jetGradedValue
  rw [dif_pos hν, dif_pos hν']

noncomputable def jetHomToRingHom (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) : Q.bigradedAlgebra →+* Λ :=
  (hpres.2 Λ (jetGradedHom hJ σ lam.coords) (jetGradedHom_one hJ σ lam) (jetGradedHom_mul hJ σ lam)).exists.choose

lemma jetHomToRingHom_eq_jetGradedHom (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) :
    ∀ (ν : ℕ × ℕ) (x : Q.piece ν), ν.1 + ν.2 ≤ J.degreeBound →
      jetHomToRingHom hJ hpres σ lam (Q.generator x.2) = jetGradedHom hJ σ lam.coords ν x :=
  (hpres.2 Λ (jetGradedHom hJ σ lam.coords) (jetGradedHom_one hJ σ lam) (jetGradedHom_mul hJ σ lam)).exists.choose_spec

lemma jetHomToRingHom_bigradedGenerator (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) {ν : ℕ × ℕ} (hν : ν.1 + ν.2 ≤ J.degreeBound) {x : K}
    (hx : x ∈ Q.piece ν) {D : Fin J.rank → powerSubalgebra k Q.baseIdeal q} (hD : JetRepresents κ J w ν x D) :
    jetHomToRingHom hJ hpres σ lam (Q.generator hx) = jetValue J σ ν D lam.coords :=
  (jetHomToRingHom_eq_jetGradedHom hJ hpres σ lam ν ⟨x, hx⟩ hν).trans (jetGradedValue_eq hJ σ lam.coords hν hx hD)

lemma jetHomToRingHom_generator (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) (i : Fin J.rank) :
    jetHomToRingHom hJ hpres σ lam (Q.generator (jetGenerator_mem hJ i)) = lam.coords i := by
  rw [jetHomToRingHom_bigradedGenerator hJ hpres σ lam (J.degree_le i) (jetGenerator_mem hJ i) (jetRepresents_generator hJ i), jetValue_single]

noncomputable def jetHomToLevelPoint (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u} [CommRing Λ]
    (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) (lam : J.AlgebraPoint Λ σ) :
    {P : Q.FibrePoint Λ // P.LiesOnLevel m ∧ ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c} :=
  ⟨⟨jetHomToRingHom hJ hpres σ lam, by
    obtain ⟨i, j, ⟨n, hi⟩, ⟨n', hj⟩, hu⟩ := lam.coords_spec
    refine ⟨n, n', w i, w j, hi ▸ jetGenerator_mem hJ i, hj ▸ jetGenerator_mem hJ j, ?_⟩
    rw [bigradedGenerator_congr Q hi.symm rfl _ (jetGenerator_mem hJ i), bigradedGenerator_congr Q hj.symm rfl _ (jetGenerator_mem hJ j), jetHomToRingHom_generator, jetHomToRingHom_generator]
    exact hu⟩, by
    intro a ha
    rw [algebraMap_eq_bigradedGenerator Q a]
    refine (jetHomToRingHom_bigradedGenerator hJ hpres σ lam (by simp) _
      (jetRepresents_of_lift (jetGenerator_mem hJ) (D := 0) (fun _ => 0) (fun _ _ => by simp)
        (by rw [jetCombination_zero, sub_zero]; exact Submodule.smul_mem_smul ha Q.one_mem_piece))).trans ?_
    unfold jetValue; simp, by
    intro c
    rw [algebraMap_eq_bigradedGenerator Q]
    have hr : JetRepresents κ J w 0 (quotientLift _ (κ c) • 1) (fun l => c * J.unitCoeff l) := by
      refine jetRepresents_of_lift (jetGenerator_mem hJ) (fun l => jetCoeffLift κ c * jetCoeffLift κ (J.unitCoeff l)) (fun l _ => by simp [quotient_mk_jetCoeffLift]) ?_
      have e : quotientLift _ (κ c) • (1 : K) - jetCombination J w 0 (fun l => jetCoeffLift κ c * jetCoeffLift κ (J.unitCoeff l)) =
          jetCoeffLift κ c • (1 - jetCombination J w 0 (fun l => jetCoeffLift κ (J.unitCoeff l))) := by
        rw [smul_sub, jetCombination_smul]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (jetRepresents_one hJ)
    rw [jetHomToRingHom_bigradedGenerator hJ hpres σ lam (by simp) _ hr]
    have e2 : jetValue J σ 0 (fun l => c * J.unitCoeff l) lam.coords = σ c * jetValue J σ 0 J.unitCoeff lam.coords := by
      unfold jetValue
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp [map_mul, mul_assoc]
    rw [e2, jetValue_unit, lam.unit_relation, mul_one]⟩

lemma fibrePoint_ext_of_eval {Λ : Type u} [CommRing Λ] {P P' : Q.FibrePoint Λ} (h : P.eval = P'.eval) : P = P' := by
  obtain ⟨ev, g⟩ := P
  obtain ⟨ev', g'⟩ := P'
  simp only at h
  subst h
  rfl

lemma jetStructureHom_ext {Λ : Type u} [CommRing Λ] {σ : powerSubalgebra k Q.baseIdeal q →+* Λ} {l l' : J.AlgebraPoint Λ σ}
    (h : l.coords = l'.coords) : l = l' := by
  obtain ⟨a, _, _, _⟩ := l
  obtain ⟨a', _, _, _⟩ := l'
  simp only at h
  subst h
  rfl

noncomputable def levelPointsEquivJetHoms (hJ : Q.IsJetBasis q m κ J w) (hpres : Q.IsPresentedInDegree J.degreeBound) {Λ : Type u}
    [CommRing Λ] [IsLocalRing Λ] (σ : powerSubalgebra k Q.baseIdeal q →+* Λ) :
    {P : Q.FibrePoint Λ // P.LiesOnLevel m ∧ ∀ c, P.eval (algebraMap A Q.bigradedAlgebra (quotientLift _ (κ c))) = σ c} ≃
      J.AlgebraPoint Λ σ where
  toFun P := levelPointToJetHom hJ hpres σ P
  invFun lam := jetHomToLevelPoint hJ hpres σ lam
  left_inv P := by
    apply Subtype.ext
    apply fibrePoint_ext_of_eval
    refine (hpres.2 Λ (jetGradedHom hJ σ (levelPointToJetHom hJ hpres σ P).coords) (jetGradedHom_one hJ σ _) (jetGradedHom_mul hJ σ _)).unique
      (jetHomToRingHom_eq_jetGradedHom hJ hpres σ (levelPointToJetHom hJ hpres σ P)) ?_
    intro ν x hν
    show P.1.eval (Q.generator x.2) = jetGradedValue hJ σ _ ν x
    rw [eval_bigradedGenerator_of_jetRepresents hJ σ P.1.eval P.2.1 P.2.2 x.2 (jetRepresents_jetCoefficients hJ hν x.2)]
    unfold jetGradedValue
    rw [dif_pos hν]
    rfl
  right_inv lam := jetStructureHom_ext (funext fun i => jetHomToRingHom_generator hJ hpres σ lam i)

end

theorem recover_points_from_jets : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteLevelPointsEquivJetHoms := by
  intro k _ A K _ _ _ _ Q q m κ J w hJ hpres Λ _ _ σ
  exact ⟨levelPointsEquivJetHoms hJ hpres σ, fun P i => rfl⟩

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
