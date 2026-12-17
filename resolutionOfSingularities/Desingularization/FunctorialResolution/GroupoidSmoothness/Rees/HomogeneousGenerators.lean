import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

def bidegreeTotal (μ : ℕ × ℕ) : ℕ := μ.1 + μ.2

lemma bidegreeTotal_add (a b : ℕ × ℕ) : bidegreeTotal (a + b) = bidegreeTotal a + bidegreeTotal b := by
  unfold bidegreeTotal
  simp only [Prod.fst_add, Prod.snd_add]
  ring

lemma bidegreeTotal_nsmul (k : ℕ) (a : ℕ × ℕ) : bidegreeTotal (k • a) = k * bidegreeTotal a := by
  unfold bidegreeTotal
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)

def coeffwiseSubalgebra : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) where
  carrier := {f | ∀ ν, f.coeff ν ∈ Q.piece ν}
  mul_mem' := by
    classical
    intro f g hf hg ν
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
    split_ifs with h
    · rw [← h]; exact Q.mul_mem_piece _ _ _ _ (hf a) (hg b)
    · exact Submodule.zero_mem _
  one_mem' := by
    intro ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (1 : K)).coeff ν ∈ Q.piece ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]; exact Q.one_mem_piece
    · exact Submodule.zero_mem _
  add_mem' := by
    intro f g hf hg ν
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hf ν) (hg ν)
  zero_mem' := fun ν => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact Submodule.zero_mem _
  algebraMap_mem' := by
    intro r ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (algebraMap A K r)).coeff ν ∈ Q.piece ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r Q.one_mem_piece
    · exact Submodule.zero_mem _

lemma subalgebra_le_coeffwiseSubalgebra : Q.bigradedAlgebra ≤ coeffwiseSubalgebra Q := by
  classical
  refine Algebra.adjoin_le ?_
  rintro g ⟨μ, y, hy, rfl⟩ ν
  show (AddMonoidAlgebra.single μ y).coeff ν ∈ Q.piece ν
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · exact h ▸ hy
  · exact Submodule.zero_mem _

lemma coeff_mem_gradedPiece {f : AddMonoidAlgebra K (ℕ × ℕ)} (hf : f ∈ Q.bigradedAlgebra) (ν : ℕ × ℕ) : f.coeff ν ∈ Q.piece ν := by
  exact subalgebra_le_coeffwiseSubalgebra Q hf ν

lemma exists_finite_homogeneous_generators (hfg : Q.bigradedAlgebra.FG) : ∃ T : Finset ((ℕ × ℕ) × K), (∀ p ∈ T, p.2 ∈ Q.piece p.1) ∧
    Algebra.adjoin A (Set.range fun p : T => AddMonoidAlgebra.single p.1.1 p.1.2) = Q.bigradedAlgebra := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have hSB : ∀ g ∈ S, g ∈ Q.bigradedAlgebra := fun g hg => hS ▸ Algebra.subset_adjoin hg
  let T : Finset ((ℕ × ℕ) × K) := S.biUnion fun g => g.coeff.support.image fun μ => (μ, g.coeff μ)
  have hT : ∀ p ∈ T, p.2 ∈ Q.piece p.1 := by
    intro p hp
    simp only [T, Finset.mem_biUnion, Finset.mem_image] at hp
    obtain ⟨g, hg, μ, -, rfl⟩ := hp
    exact coeff_mem_gradedPiece Q (hSB g hg) μ
  refine ⟨T, hT, le_antisymm ?_ ?_⟩
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨p, rfl⟩
    exact Q.bigradedMonomial_mem (hT p.1 p.2)
  · rw [← hS, Algebra.adjoin_le_iff]
    intro g hg
    rw [← AddMonoidAlgebra.sum_coeff_single g, Finsupp.sum]
    refine Subalgebra.sum_mem _ fun μ hμ => Algebra.subset_adjoin ⟨⟨(μ, g.coeff μ), ?_⟩, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hμ⟩

variable {ι : Type u} [Fintype ι] (ν : ι → ℕ × ℕ) (x : ι → K)

noncomputable def evalHomogeneous : MvPolynomial ι A →ₐ[A] AddMonoidAlgebra K (ℕ × ℕ) :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (ν i) (x i)

def monomialBidegree (α : ι →₀ ℕ) : ℕ × ℕ := ∑ i ∈ α.support, α i • ν i

def monomialValue (α : ι →₀ ℕ) : K := ∏ i ∈ α.support, x i ^ α i

lemma evalHomogeneous_monomial (α : ι →₀ ℕ) (a : A) :
    evalHomogeneous (A := A) ν x (MvPolynomial.monomial α a) = AddMonoidAlgebra.single (monomialBidegree ν α) (a • monomialValue x α) := by
  unfold evalHomogeneous
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.coe_algebraMap,
    Function.comp_apply, AddMonoidAlgebra.single_mul_single, zero_add, Algebra.smul_def]
  rfl

lemma pow_mem_gradedPiece {y : K} {μ : ℕ × ℕ} (hy : y ∈ Q.piece μ) : ∀ k : ℕ, y ^ k ∈ Q.piece (k • μ) := by
  intro k
  induction k with
  | zero => rw [pow_zero, zero_nsmul]; exact Q.one_mem_piece
  | succ k ih => rw [pow_succ, succ_nsmul]; exact Q.mul_mem_piece _ _ _ _ ih hy

lemma prod_pow_mem_gradedPiece (hx : ∀ i, x i ∈ Q.piece (ν i)) (s : Finset ι) (e : ι → ℕ) :
    ∏ i ∈ s, x i ^ e i ∈ Q.piece (∑ i ∈ s, e i • ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact Q.one_mem_piece
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Q.mul_mem_piece _ _ _ _ (pow_mem_gradedPiece Q (hx i) (e i)) ih

lemma monomialValue_mem (hx : ∀ i, x i ∈ Q.piece (ν i)) (α : ι →₀ ℕ) : monomialValue x α ∈ Q.piece (monomialBidegree ν α) := by
  exact prod_pow_mem_gradedPiece Q ν x hx α.support α

lemma evalHomogeneous_coeff (p : MvPolynomial ι A) (μ : ℕ × ℕ) :
    (evalHomogeneous ν x p).coeff μ = ∑ α ∈ p.support with monomialBidegree ν α = μ, MvPolynomial.coeff α p • monomialValue x α := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [evalHomogeneous_monomial, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_filter]

section

variable {Λ : Type*} [CommRing Λ] (f : ∀ μ : ℕ × ℕ, Q.piece μ →+ Λ)

open Classical in
noncomputable def truncatedValue (μ : ℕ × ℕ) (y : K) : Λ := if h : y ∈ Q.piece μ then f μ ⟨y, h⟩ else 0

private lemma truncatedValue_of_mem {μ : ℕ × ℕ} {y : K} (h : y ∈ Q.piece μ) :
    truncatedValue Q f μ y = f μ ⟨y, h⟩ := by
  unfold truncatedValue
  rw [dif_pos h]

lemma truncatedValue_coe {μ : ℕ × ℕ} (y : Q.piece μ) : truncatedValue Q f μ y = f μ y := by
  exact truncatedValue_of_mem Q f y.2

lemma truncatedValue_zero (μ : ℕ × ℕ) : truncatedValue Q f μ 0 = 0 := by
  rw [truncatedValue_of_mem Q f (Submodule.zero_mem _)]
  exact map_zero (f μ)

lemma truncatedValue_add {μ : ℕ × ℕ} {y z : K} (hy : y ∈ Q.piece μ) (hz : z ∈ Q.piece μ) :
    truncatedValue Q f μ (y + z) = truncatedValue Q f μ y + truncatedValue Q f μ z := by
  rw [truncatedValue_of_mem Q f (Submodule.add_mem _ hy hz), truncatedValue_of_mem Q f hy,
    truncatedValue_of_mem Q f hz]
  exact map_add (f μ) ⟨y, hy⟩ ⟨z, hz⟩

lemma truncatedValue_sum (μ : ℕ × ℕ) {β : Type*} (s : Finset β) (g : β → K) (hg : ∀ b ∈ s, g b ∈ Q.piece μ) :
    truncatedValue Q f μ (∑ b ∈ s, g b) = ∑ b ∈ s, truncatedValue Q f μ (g b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact truncatedValue_zero Q f μ
  | @insert b s hb ih =>
    have hs : ∀ c ∈ s, g c ∈ Q.piece μ := fun c hc => hg c (Finset.mem_insert_of_mem hc)
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      truncatedValue_add Q f (hg b (Finset.mem_insert_self b s)) (Submodule.sum_mem _ hs), ih hs]

variable (n₁ : ℕ)

lemma truncatedValue_one (hone : f 0 ⟨1, Q.one_mem_piece⟩ = 1) : truncatedValue Q f 0 1 = 1 := by
  rw [truncatedValue_of_mem Q f Q.one_mem_piece]
  exact hone

lemma truncatedValue_mul (hmul : ∀ (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν'), (ν + ν').1 + (ν + ν').2 ≤ n₁ →
      f (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ = f ν x * f ν' y)
    {a b : ℕ × ℕ} {y z : K} (hy : y ∈ Q.piece a) (hz : z ∈ Q.piece b) (hab : bidegreeTotal (a + b) ≤ n₁) :
    truncatedValue Q f (a + b) (y * z) = truncatedValue Q f a y * truncatedValue Q f b z := by
  rw [truncatedValue_of_mem Q f (Q.mul_mem_piece a b y z hy hz), truncatedValue_of_mem Q f hy,
    truncatedValue_of_mem Q f hz]
  exact hmul a b ⟨y, hy⟩ ⟨z, hz⟩ hab

variable (hone : f 0 ⟨1, Q.one_mem_piece⟩ = 1)
  (hmul : ∀ (ν ν' : ℕ × ℕ) (x : Q.piece ν) (y : Q.piece ν'), (ν + ν').1 + (ν + ν').2 ≤ n₁ →
      f (ν + ν') ⟨x * y, Q.mul_mem_piece ν ν' x y x.2 y.2⟩ = f ν x * f ν' y)

include hone hmul in
lemma truncatedValue_pow {y : K} {μ : ℕ × ℕ} (hy : y ∈ Q.piece μ) :
    ∀ k : ℕ, bidegreeTotal (k • μ) ≤ n₁ → truncatedValue Q f (k • μ) (y ^ k) = truncatedValue Q f μ y ^ k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [zero_nsmul, pow_zero, pow_zero]
    exact truncatedValue_one Q f hone
  | succ k ih =>
    intro hk
    have hk' : bidegreeTotal (k • μ) ≤ n₁ := by
      rw [bidegreeTotal_nsmul] at hk ⊢
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ k)) hk
    rw [succ_nsmul] at hk ⊢
    rw [pow_succ, pow_succ, truncatedValue_mul Q f n₁ hmul (pow_mem_gradedPiece Q hy k) hy hk, ih hk']

include hone hmul in
lemma truncatedValue_prod (hx : ∀ i, x i ∈ Q.piece (ν i)) (s : Finset ι) (e : ι → ℕ) (hs : bidegreeTotal (∑ i ∈ s, e i • ν i) ≤ n₁) :
    truncatedValue Q f (∑ i ∈ s, e i • ν i) (∏ i ∈ s, x i ^ e i) = ∏ i ∈ s, truncatedValue Q f (ν i) (x i) ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.prod_empty, Finset.prod_empty]
    exact truncatedValue_one Q f hone
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    have hsplit := hs
    rw [bidegreeTotal_add] at hsplit
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      truncatedValue_mul Q f n₁ hmul (pow_mem_gradedPiece Q (hx i) (e i)) (prod_pow_mem_gradedPiece Q ν x hx s e) hs,
      truncatedValue_pow Q f n₁ hone hmul (hx i) (e i) (by omega), ih (by omega)]

noncomputable def truncatedLiftBase : A →+* Λ where
  toFun c := truncatedValue Q f 0 (c • 1)
  map_one' := by rw [one_smul]; exact truncatedValue_one Q f hone
  map_mul' c d := by
    have key := truncatedValue_mul Q f n₁ hmul (Submodule.smul_mem _ c Q.one_mem_piece) (Submodule.smul_mem _ d Q.one_mem_piece)
      (by simp [bidegreeTotal])
    rw [add_zero, smul_mul_smul_comm, mul_one] at key
    exact key
  map_zero' := by rw [zero_smul]; exact truncatedValue_zero Q f 0
  map_add' c d := by
    rw [add_smul]; exact truncatedValue_add Q f (Submodule.smul_mem _ c Q.one_mem_piece) (Submodule.smul_mem _ d Q.one_mem_piece)

include hone hmul in
lemma truncatedValue_smul (c : A) {μ : ℕ × ℕ} {y : K} (hy : y ∈ Q.piece μ) (hμ : bidegreeTotal μ ≤ n₁) :
    truncatedLiftBase Q f n₁ hone hmul c * truncatedValue Q f μ y = truncatedValue Q f μ (c • y) := by
  show truncatedValue Q f 0 (c • 1) * truncatedValue Q f μ y = _
  have key := truncatedValue_mul Q f n₁ hmul (Submodule.smul_mem _ c Q.one_mem_piece) hy
    (by rw [zero_add]; exact hμ)
  rw [zero_add, smul_one_mul] at key
  exact key.symm

noncomputable def truncatedLift : MvPolynomial ι A →+* Λ :=
  MvPolynomial.eval₂Hom (truncatedLiftBase Q f n₁ hone hmul) fun i => truncatedValue Q f (ν i) (x i)

lemma truncatedLift_monomial (hx : ∀ i, x i ∈ Q.piece (ν i)) (α : ι →₀ ℕ) (a : A) (hα : bidegreeTotal (monomialBidegree ν α) ≤ n₁) :
    truncatedLift Q ν x f n₁ hone hmul (MvPolynomial.monomial α a) = truncatedValue Q f (monomialBidegree ν α) (a • monomialValue x α) := by
  rw [truncatedLift, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod,
    ← truncatedValue_prod Q ν x f n₁ hone hmul hx α.support α hα]
  exact truncatedValue_smul Q f n₁ hone hmul a (monomialValue_mem Q ν x hx α) hα

lemma truncatedLift_sum (hx : ∀ i, x i ∈ Q.piece (ν i)) (S : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → A)
    (hS : ∀ α ∈ S, bidegreeTotal (monomialBidegree ν α) ≤ n₁) :
    truncatedLift Q ν x f n₁ hone hmul (∑ α ∈ S, MvPolynomial.monomial α (c α)) =
      ∑ α ∈ S, truncatedValue Q f (monomialBidegree ν α) (c α • monomialValue x α) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun α hα => truncatedLift_monomial Q ν x f n₁ hone hmul hx α (c α) (hS α hα)

lemma truncatedLift_fiber_sum (hx : ∀ i, x i ∈ Q.piece (ν i)) (p : MvPolynomial ι A) (μ : ℕ × ℕ) :
    ∑ α ∈ p.support with monomialBidegree ν α = μ, truncatedValue Q f (monomialBidegree ν α) (MvPolynomial.coeff α p • monomialValue x α) =
      truncatedValue Q f μ ((evalHomogeneous ν x p).coeff μ) := by
  have hg : ∀ α ∈ p.support.filter (fun α => monomialBidegree ν α = μ),
      MvPolynomial.coeff α p • monomialValue x α ∈ Q.piece μ := by
    intro α hα
    rw [← (Finset.mem_filter.mp hα).2]
    exact Submodule.smul_mem _ _ (monomialValue_mem Q ν x hx α)
  rw [evalHomogeneous_coeff, truncatedValue_sum Q f μ _ _ hg]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [(Finset.mem_filter.mp hα).2]

include hone hmul in
lemma truncatedLift_eq_sum_graded (hx : ∀ i, x i ∈ Q.piece (ν i)) (p : MvPolynomial ι A) (hp : ∀ α ∈ p.support, bidegreeTotal (monomialBidegree ν α) ≤ n₁) :
    truncatedLift Q ν x f n₁ hone hmul p = ∑ μ ∈ p.support.image (monomialBidegree ν), truncatedValue Q f μ ((evalHomogeneous ν x p).coeff μ) := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [truncatedLift_sum Q ν x f n₁ hone hmul hx _ (fun α => MvPolynomial.coeff α p) hp,
    ← Finset.sum_fiberwise_of_maps_to (g := monomialBidegree ν) (t := p.support.image (monomialBidegree ν))
      (fun α hα => Finset.mem_image_of_mem _ hα)]
  exact Finset.sum_congr rfl fun μ _ => truncatedLift_fiber_sum Q ν x f hx p μ

end

lemma evalHomogeneous_mem (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    (p : MvPolynomial ι A) : evalHomogeneous ν x p ∈ Q.bigradedAlgebra := by
  rw [← hgen, Algebra.adjoin_range_eq_range_aeval]
  exact AlgHom.mem_range_self _ p

noncomputable def evalToSubalgebra (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra) :
    MvPolynomial ι A →+* Q.bigradedAlgebra :=
  ((evalHomogeneous ν x).codRestrict Q.bigradedAlgebra (evalHomogeneous_mem Q ν x hgen)).toRingHom

lemma coe_evalToSubalgebra (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra)
    (p : MvPolynomial ι A) : ((evalToSubalgebra Q ν x hgen p : Q.bigradedAlgebra) : AddMonoidAlgebra K (ℕ × ℕ)) = evalHomogeneous ν x p := rfl

lemma evalToSubalgebra_surjective (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra) :
    Function.Surjective (evalToSubalgebra Q ν x hgen) := by
  intro y
  have hy : (y : AddMonoidAlgebra K (ℕ × ℕ)) ∈ (MvPolynomial.aeval (R := A) fun i => AddMonoidAlgebra.single (ν i) (x i)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval, hgen]
    exact y.2
  obtain ⟨p, hp⟩ := hy
  exact ⟨p, Subtype.ext hp⟩

private lemma single_finset_sum_eq {β : Type*} (s : Finset β) (g : β → K) (μ : ℕ × ℕ) :
    ∑ b ∈ s, AddMonoidAlgebra.single μ (g b) = AddMonoidAlgebra.single μ (∑ b ∈ s, g b) := by
  simpa only [AddMonoidAlgebra.singleAddHom_apply] using (map_sum (AddMonoidAlgebra.singleAddHom μ) g s).symm

theorem presented_of_homogeneous_generators [IsNoetherianRing A] (hx : ∀ i, x i ∈ Q.piece (ν i))
    (hgen : Algebra.adjoin A (Set.range fun i => AddMonoidAlgebra.single (ν i) (x i)) = Q.bigradedAlgebra) :
    ∃ n₀ : ℕ, ∀ n₁, n₀ ≤ n₁ → Q.IsPresentedInDegree n₁ := by
  classical
  obtain ⟨G, hG⟩ : (RingHom.ker (evalToSubalgebra Q ν x hgen)).FG := IsNoetherian.noetherian _
  refine ⟨(Finset.univ.sup fun i => bidegreeTotal (ν i)) ⊔
    G.sup fun r => r.support.sup fun α => bidegreeTotal (monomialBidegree ν α), fun n₁ hn₁ => ?_⟩
  have hνle : ∀ i, bidegreeTotal (ν i) ≤ n₁ := fun i =>
    le_trans (Finset.le_sup (f := fun i => bidegreeTotal (ν i)) (Finset.mem_univ i)) (le_trans le_sup_left hn₁)
  have hGle : ∀ r ∈ G, ∀ α ∈ r.support, bidegreeTotal (monomialBidegree ν α) ≤ n₁ := fun r hr α hα =>
    le_trans (Finset.le_sup (f := fun α => bidegreeTotal (monomialBidegree ν α)) hα)
      (le_trans (Finset.le_sup (f := fun r : MvPolynomial ι A => r.support.sup fun α => bidegreeTotal (monomialBidegree ν α)) hr)
        (le_trans le_sup_right hn₁))
  have hsurj := evalToSubalgebra_surjective Q ν x hgen
  refine ⟨?_, ?_⟩
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      rintro _ ⟨μ, y, hy, -, rfl⟩
      exact Q.bigradedMonomial_mem hy
    · rw [← hgen]
      apply Algebra.adjoin_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨ν i, x i, hx i, hνle i, rfl⟩
  · intro Λ _ f hone hmul
    have hlift : ∀ (μ : ℕ × ℕ) (y : K) (hy : y ∈ Q.piece μ), bidegreeTotal μ ≤ n₁ → ∃ q : MvPolynomial ι A,
        evalToSubalgebra Q ν x hgen q = Q.generator hy ∧ truncatedLift Q ν x f n₁ hone hmul q = f μ ⟨y, hy⟩ := by
      intro μ y hy hμ
      obtain ⟨p, hp⟩ := hsurj (Q.generator hy)
      have hpc : (evalHomogeneous ν x p).coeff μ = y := by
        have h := congrArg Subtype.val hp
        rw [coe_evalToSubalgebra] at h
        rw [h]
        show (AddMonoidAlgebra.single μ y).coeff μ = y
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine ⟨∑ α ∈ p.support with monomialBidegree ν α = μ, MvPolynomial.monomial α (MvPolynomial.coeff α p), ?_, ?_⟩
      · apply Subtype.ext
        rw [coe_evalToSubalgebra, map_sum]
        simp only [evalHomogeneous_monomial]
        calc ∑ α ∈ p.support with monomialBidegree ν α = μ,
              AddMonoidAlgebra.single (monomialBidegree ν α) (MvPolynomial.coeff α p • monomialValue x α)
            = ∑ α ∈ p.support with monomialBidegree ν α = μ,
              AddMonoidAlgebra.single μ (MvPolynomial.coeff α p • monomialValue x α) :=
              Finset.sum_congr rfl fun α hα => by rw [(Finset.mem_filter.mp hα).2]
          _ = AddMonoidAlgebra.single μ (∑ α ∈ p.support with monomialBidegree ν α = μ,
              MvPolynomial.coeff α p • monomialValue x α) := single_finset_sum_eq _ _ _
          _ = _ := by rw [← evalHomogeneous_coeff, hpc]; rfl
      · rw [truncatedLift_sum Q ν x f n₁ hone hmul hx _ (fun α => MvPolynomial.coeff α p)
          (fun α hα => by rw [(Finset.mem_filter.mp hα).2]; exact hμ),
          truncatedLift_fiber_sum Q ν x f hx p μ, hpc]
        exact truncatedValue_of_mem Q f hy
    have hker : RingHom.ker (evalToSubalgebra Q ν x hgen) ≤ RingHom.ker (truncatedLift Q ν x f n₁ hone hmul) := by
      rw [← hG, Submodule.span_le]
      intro r hr
      have hr0 : evalHomogeneous ν x r = 0 := by
        have hrk : r ∈ RingHom.ker (evalToSubalgebra Q ν x hgen) := by
          rw [← hG]; exact Submodule.subset_span hr
        rw [RingHom.mem_ker] at hrk
        have h := congrArg Subtype.val hrk
        rwa [coe_evalToSubalgebra] at h
      rw [SetLike.mem_coe, RingHom.mem_ker,
        truncatedLift_eq_sum_graded Q ν x f n₁ hone hmul hx r (hGle r hr), hr0]
      simp [truncatedValue_zero]
    let F := (evalToSubalgebra Q ν x hgen).liftOfSurjective hsurj ⟨truncatedLift Q ν x f n₁ hone hmul, hker⟩
    have hF : ∀ q, F (evalToSubalgebra Q ν x hgen q) = truncatedLift Q ν x f n₁ hone hmul q := fun q =>
      RingHom.liftOfSurjective_comp_apply _ hsurj _ q
    refine ⟨F, fun μ y hμ => ?_, fun F' hF' => ?_⟩
    · obtain ⟨q, hq1, hq2⟩ := hlift μ y y.2 hμ
      rw [← hq1, hF, hq2]
    · have hcomp : F'.comp (evalToSubalgebra Q ν x hgen) = truncatedLift Q ν x f n₁ hone hmul := by
        apply MvPolynomial.ringHom_ext
        · intro a
          have hm : a • (1 : K) ∈ Q.piece 0 := Submodule.smul_mem _ a Q.one_mem_piece
          have h1 : evalToSubalgebra Q ν x hgen (MvPolynomial.C a) = Q.generator hm := by
            apply Subtype.ext
            rw [coe_evalToSubalgebra]
            show MvPolynomial.aeval _ (MvPolynomial.C a) = AddMonoidAlgebra.single 0 (a • 1)
            rw [MvPolynomial.aeval_C, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
              Algebra.algebraMap_eq_smul_one]
          rw [RingHom.comp_apply, h1]
          refine (hF' 0 ⟨a • 1, hm⟩ (by simp)).trans ?_
          rw [truncatedLift, MvPolynomial.eval₂Hom_C]
          exact (truncatedValue_of_mem Q f hm).symm
        · intro i
          have h1 : evalToSubalgebra Q ν x hgen (MvPolynomial.X i) = Q.generator (hx i) := by
            apply Subtype.ext
            rw [coe_evalToSubalgebra]
            show MvPolynomial.aeval _ (MvPolynomial.X i) = _
            rw [MvPolynomial.aeval_X]
            rfl
          rw [RingHom.comp_apply, h1]
          refine (hF' (ν i) ⟨x i, hx i⟩ (hνle i)).trans ?_
          rw [truncatedLift, MvPolynomial.eval₂Hom_X']
          exact (truncatedValue_of_mem Q f (hx i)).symm
      refine RingHom.ext fun b => ?_
      obtain ⟨q, rfl⟩ := hsurj b
      exact (RingHom.congr_fun hcomp q).trans (hF q).symm

end

theorem exists_presentation_degree_bound : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesAlgebraEventuallyPresented := by
  intro A K _ _ _ _ Q hfg
  obtain ⟨T, hT, hgen⟩ := exists_finite_homogeneous_generators Q hfg
  exact presented_of_homogeneous_generators Q (fun p : T => p.1.1) (fun p : T => p.1.2) (fun p => hT p.1 p.2) hgen

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
