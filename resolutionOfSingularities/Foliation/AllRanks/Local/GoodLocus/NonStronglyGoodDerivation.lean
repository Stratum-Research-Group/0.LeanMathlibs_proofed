import Mathlib
import Foliation.AllRanks.Local.GoodLocus.DualFamilyInCotangentSpace
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodBasisIndependence

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem iterate_mem_maximalIdeal {D : Derivation k O O} (hD : ∀ f, D f ∈ maximalIdeal O) {g : O} (hg : g ∈ maximalIdeal O) :
    ∀ n : ℕ, (⇑D)^[n] g ∈ maximalIdeal O
  | 0 => hg
  | n + 1 => by rw [Function.iterate_succ_apply']; exact hD _

theorem iterate_sub_sum_vecMul_pow_mem_sq {D : Derivation k O O} (hD : ∀ f, D f ∈ maximalIdeal O) {c : ℕ} {f : Fin c → O}
    (hf : ∀ i, f i ∈ maximalIdeal O) (A : Matrix (Fin c) (Fin c) O)
    (hA : ∀ i, D (f i) - ∑ l, A i l * f l ∈ maximalIdeal O ^ 2) (b : Fin c → O) {h : O}
    (hh : h - ∑ l, b l * f l ∈ maximalIdeal O ^ 2) :
    ∀ n : ℕ, (⇑D)^[n] h - ∑ l, (Matrix.vecMul b (A ^ n)) l * f l ∈ maximalIdeal O ^ 2 := by
  intro n
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set β := Matrix.vecMul b (A ^ n) with hβ
    set r := (⇑D)^[n] h - ∑ l, β l * f l with hr
    have e : (⇑D)^[n] h = r + ∑ l, β l * f l := by rw [hr]; ring
    have h1 : D ((⇑D)^[n] h) - ∑ l, β l * D (f l) ∈ maximalIdeal O ^ 2 := by
      rw [e, map_add, map_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
      exact add_mem (derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal D hD ih)
        (Ideal.sum_mem _ fun l _ => derivation_mul_sub_mul_mem_sq D hD (β l) (hf l))
    have h3 : ∑ i, (Matrix.vecMul b (A ^ (n + 1))) i * f i = ∑ l, β l * ∑ i, A l i * f i := by
      rw [pow_succ, ← Matrix.vecMul_vecMul, ← hβ]
      have := (Matrix.dotProduct_mulVec β A f).symm
      simpa [dotProduct, Matrix.mulVec] using this
    have h2 : ∑ l, β l * D (f l) - ∑ i, (Matrix.vecMul b (A ^ (n + 1))) i * f i ∈ maximalIdeal O ^ 2 := by
      rw [h3, ← Finset.sum_sub_distrib]
      exact Ideal.sum_mem _ fun l _ => by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (hA l)
    have := add_mem h1 h2
    convert this using 1
    ring

theorem iterate_mem_sq_of_pow_mem_maximalIdeal {D : Derivation k O O} (hD : ∀ f, D f ∈ maximalIdeal O) {c : ℕ} {f : Fin c → O}
    (hf : ∀ i, f i ∈ maximalIdeal O) (A : Matrix (Fin c) (Fin c) O)
    (hA : ∀ i, D (f i) - ∑ l, A i l * f l ∈ maximalIdeal O ^ 2) {N : ℕ}
    (hN : ∀ i l, (A ^ N) i l ∈ maximalIdeal O) (b : Fin c → O) {h : O}
    (hh : h - ∑ l, b l * f l ∈ maximalIdeal O ^ 2) : (⇑D)^[N] h ∈ maximalIdeal O ^ 2 := by
  have h1 := iterate_sub_sum_vecMul_pow_mem_sq hD hf A hA b hh N
  have h2 : ∑ l, (Matrix.vecMul b (A ^ N)) l * f l ∈ maximalIdeal O ^ 2 := by
    refine Ideal.sum_mem _ fun l _ => ?_
    rw [sq]
    refine Ideal.mul_mem_mul ?_ (hf l)
    simp only [Matrix.vecMul, dotProduct]
    exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hN i l)
  have := add_mem h1 h2
  simpa using this

theorem iterate_smul_sub_pow_mul_iterate_mem_sq {D : Derivation k O O} (hD : ∀ f, D f ∈ maximalIdeal O) (v : O) {g : O}
    (hg : g ∈ maximalIdeal O) : ∀ n : ℕ, (⇑(v • D))^[n] g - v ^ n * (⇑D)^[n] g ∈ maximalIdeal O ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Derivation.smul_apply, smul_eq_mul]
    set x := (⇑(v • D))^[n] g
    set r := x - v ^ n * (⇑D)^[n] g with hr
    have e : x = r + v ^ n * (⇑D)^[n] g := by rw [hr]; ring
    have hDr : D r ∈ maximalIdeal O ^ 2 := derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal D hD ih
    have hprod : (⇑D)^[n] g * D (v ^ n) ∈ maximalIdeal O ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul (iterate_mem_maximalIdeal hD hg n) (hD _)
    have : v * D x - v ^ (n + 1) * D ((⇑D)^[n] g) = v * (D r + (⇑D)^[n] g * D (v ^ n)) := by
      rw [e, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [this]
    exact Ideal.mul_mem_left _ _ (add_mem hDr hprod)

theorem iterate_smul_mem_sq_of_iterate_mem_sq {D : Derivation k O O} (hD : ∀ f, D f ∈ maximalIdeal O) (v : O) {N : ℕ}
    (hN : ∀ g ∈ maximalIdeal O, (⇑D)^[N] g ∈ maximalIdeal O ^ 2) :
    ∀ g ∈ maximalIdeal O, (⇑(v • D))^[N] g ∈ maximalIdeal O ^ 2 := by
  intro g hg
  have := add_mem (iterate_smul_sub_pow_mul_iterate_mem_sq hD v hg N) (Ideal.mul_mem_left _ (v ^ N) (hN g hg))
  simpa using this

theorem isInvariantCotangentElt_iff_mem_conormalIdeal (TT : Submodule O (Derivation k O O)) (f : O) : IsInvariantCotangentElt TT f ↔ f ∈ conormalIdeal TT :=
  Iff.rfl

theorem exists_derivation_not_mem_smul_of_not_isStronglyGood [IsNoetherianRing O] [IsAlgClosed k]
    (hsurj : Function.Surjective ((residue O).comp (algebraMap k O)))
    (TT : Submodule O (Derivation k O O)) (hfg : TT.FG) (hinv : IsInvolutive TT) (hns : ¬ IsStronglyGood TT) :
    ∃ X ∈ TT, X ∉ maximalIdeal O • TT ∧ (∀ f, X f ∈ maximalIdeal O) ∧
      ∃ N : ℕ, ∀ g ∈ maximalIdeal O, (⇑X)^[N] g ∈ maximalIdeal O ^ 2 := by

  obtain ⟨s, c, X, f, a, hd⟩ := exists_isotropyConormalData TT hfg hinv
  have hNN : ¬ NoNilpotentIsotropyMatrix a := fun h => hns (isStronglyGood_of_noNilpotentIsotropyMatrix hd h)
  choose Ak hAk using fun (j : Fin s) (i l : Fin c) => hsurj (residue O (a j i l))
  let AK : Fin s → Matrix (Fin c) (Fin c) k := fun j => Matrix.of (Ak j)
  have ha : ∀ j i l, a j i l - algebraMap k O (AK j i l) ∈ maximalIdeal O := fun j i l => by
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact (hAk j i l).symm
  have hiff := actionMatricesNonNilpotent_iff_of_residueField_isAlgClosed (O := O) (K := k) hsurj a AK ha
  obtain ⟨cv, hcv0, hnil⟩ : ∃ cv : Fin s → k, cv ≠ 0 ∧ IsNilpotent (∑ j, cv j • AK j) := by
    by_contra hcon
    apply hNN
    exact hiff.2 fun cv hcv hn => hcon ⟨cv, hcv, hn⟩
  let e : Fin s → O := fun j => algebraMap k O (cv j)
  let Xs : Derivation k O O := ∑ j, e j • X j
  let A : Matrix (Fin c) (Fin c) O := Matrix.of fun i l => ∑ j, e j * a j i l
  have hXs : IsSingularDerivationIn TT Xs := by
    refine ⟨Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hd.1.1 j).1, fun g => ?_⟩
    rw [derivation_sum_smul_apply]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ ((hd.1.1 j).2 g)
  have hXsnot : Xs ∉ maximalIdeal O • TT := by
    intro hm
    have hall := hd.1.2.2 e hm
    obtain ⟨j, hj⟩ : ∃ j, cv j ≠ 0 := by
      by_contra hh
      simp only [not_exists, not_not] at hh
      exact hcv0 (funext hh)
    exact (mem_maximalIdeal _).1 (hall j) ((Ne.isUnit hj).map (algebraMap k O))
  have hXf : ∀ i, Xs (f i) - ∑ l, A i l * f l ∈ maximalIdeal O ^ 2 := by
    intro i
    have h3 : ∑ l, A i l * f l = ∑ j, e j * ∑ l, a j i l * f l := by
      simp only [A, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [derivation_sum_smul_apply, h3, ← Finset.sum_sub_distrib]
    exact Ideal.sum_mem _ fun j _ => by rw [← mul_sub]; exact Ideal.mul_mem_left _ _ (hd.2.2 j i)
  obtain ⟨N, hN⟩ := hnil
  let ψ : k →+* ResidueField O := (residue O).comp (algebraMap k O)
  have hmap : A.map (residue O) = (∑ j, cv j • AK j).map ψ := by
    ext i l
    simp only [Matrix.map_apply, A, Matrix.of_apply, map_sum, map_mul, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hAk j i l]
    rfl
  have hAN : ∀ i l, (A ^ N) i l ∈ maximalIdeal O := by
    intro i l
    have h1 : (A ^ N).map (residue O) = ((∑ j, cv j • AK j) ^ N).map ψ := by
      rw [Matrix.map_pow, Matrix.map_pow, hmap]
    have h2 := congrFun (congrFun h1 i) l
    rw [hN] at h2
    rw [← residue_eq_zero_iff]
    simpa using h2

  obtain ⟨na, Y, u, hfam, hcompl⟩ := exists_dualFamily_spansMaximalIdealModCc TT

  let X2 : Derivation k O O := Xs - ∑ i, Xs (u i) • Y i
  have happ : ∀ x, X2 x = Xs x - ∑ i, Xs (u i) * Y i x := fun x => by
    simp only [X2, Derivation.sub_apply, derivation_sum_smul_apply]
  have hX2TT : X2 ∈ TT :=
    sub_mem hXs.1 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hfam.1 i))
  have hdiff : Xs - X2 ∈ maximalIdeal O • TT := by
    have : Xs - X2 = ∑ i, Xs (u i) • Y i := by simp [X2]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hXs.2 _) (hfam.1 i)
  have hX2not : X2 ∉ maximalIdeal O • TT := fun h => hXsnot (by
    have := add_mem hdiff h
    simpa using this)
  have hX2m : ∀ g, X2 g ∈ maximalIdeal O := fun g => by
    rw [happ]
    exact sub_mem (hXs.2 g) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (hXs.2 _))
  have hX2cc : ∀ h, IsInvariantCotangentElt TT h → X2 h - Xs h ∈ maximalIdeal O ^ 2 := fun h hh => by
    rw [happ, sub_sub_cancel_left]
    refine neg_mem (Ideal.sum_mem _ fun i _ => ?_)
    rw [sq]; exact Ideal.mul_mem_mul (hXs.2 _) (hh.2 _ (hfam.1 i))
  have hX2u : ∀ j, X2 (u j) ∈ maximalIdeal O ^ 2 := fun j => by
    rw [happ]
    have : Xs (u j) - ∑ i, Xs (u i) * Y i (u j) = ∑ i, Xs (u i) * ((if i = j then 1 else 0) - Y i (u j)) := by
      simp [mul_sub, Finset.sum_sub_distrib]
    rw [this]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [sq]
    refine Ideal.mul_mem_mul (hXs.2 _) ?_
    rw [← residue_eq_zero_iff, map_sub, hfam.2.2 i j]
    split_ifs <;> simp

  have hX2img : ∀ g ∈ maximalIdeal O, IsInvariantCotangentElt TT (X2 g) := by
    intro g hg
    obtain ⟨d, hd'⟩ := hcompl g hg
    have eg : g = (g - ∑ i, d i * u i) + ∑ i, d i * u i := by ring
    rw [eg, map_add, map_sum, isInvariantCotangentElt_iff_mem_conormalIdeal]
    refine add_mem ?_ (Submodule.sum_mem _ fun i _ => ?_)
    · have h1 := isInvariantCotangentElt_apply_of_isSingularDerivationIn TT hinv hXs hd'
      have h2 : X2 (g - ∑ i, d i * u i) = Xs (g - ∑ i, d i * u i) +
          (X2 (g - ∑ i, d i * u i) - Xs (g - ∑ i, d i * u i)) := by ring
      rw [h2]
      exact add_mem ((isInvariantCotangentElt_iff_mem_conormalIdeal TT _).1 h1) ((isInvariantCotangentElt_iff_mem_conormalIdeal TT _).1 (isInvariantCotangentElt_of_mem_sq TT (hX2cc _ hd')))
    · refine (isInvariantCotangentElt_iff_mem_conormalIdeal TT _).1 (isInvariantCotangentElt_of_mem_sq TT ?_)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_left _ _ (hX2u i)) ?_
      rw [sq]; exact Ideal.mul_mem_mul (hfam.2.1 i) (hX2m _)
  have hX2f : ∀ i, X2 (f i) - ∑ l, A i l * f l ∈ maximalIdeal O ^ 2 := fun i => by
    have := add_mem (hX2cc (f i) (hd.2.1.1 i)) (hXf i)
    simpa using this
  refine ⟨X2, hX2TT, hX2not, hX2m, N + 1, fun g hg => ?_⟩
  rw [Function.iterate_succ_apply]
  obtain ⟨b, hb⟩ := hd.2.1.2.1 _ (hX2img g hg)
  exact iterate_mem_sq_of_pow_mem_maximalIdeal hX2m (fun i => (hd.2.1.1 i).1) A hX2f hAN b hb

end Foliation.AllRanks.Local.GoodLocus
