import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace Veronese
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem le_of_mem_spec {A R : Subalgebra Λ K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem div_mem_projectiveChart {N : ℕ} (s : Fin (N + 1) → K) (a i : Fin (N + 1)) : s i / s a ∈ projectiveChart (k := Λ) s a :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem aeval_div_of_isHomogeneous {N d : ℕ} (s : Fin (N + 1) → K) (b : Fin (N + 1))
    (G : MvPolynomial (Fin (N + 1)) Λ) (hG : G.IsHomogeneous d) :
    MvPolynomial.aeval (fun i => s i / s b) G = MvPolynomial.aeval s G / s b ^ d := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hG.degree_eq_sum_deg_support hm, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_pow]

abbrev MonomialOfDegree (N d : ℕ) := {m : Fin (N + 1) → Fin (d + 1) // ∑ j, (m j : ℕ) = d}

def evalMonomial {N d : ℕ} (s : Fin (N + 1) → K) (m : MonomialOfDegree N d) : K := ∏ j, s j ^ (m.1 j : ℕ)

def mk {N d : ℕ} (f : Fin (N + 1) → ℕ) (hf : ∑ j, f j = d) : MonomialOfDegree N d :=
  ⟨fun j => ⟨f j, Nat.lt_succ_of_le (hf ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩,
    by simpa using hf⟩

theorem evalMonomial_mk {N d : ℕ} (s : Fin (N + 1) → K) (f : Fin (N + 1) → ℕ) (hf : ∑ j, f j = d) :
    evalMonomial s (mk f hf) = ∏ j, s j ^ f j := rfl

theorem evalMonomial_ne_zero {N d : ℕ} {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (m : MonomialOfDegree N d) : evalMonomial s m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hs j)

theorem evalMonomial_div_pow {N d : ℕ} {s : Fin (N + 1) → K} (m : MonomialOfDegree N d) (b : Fin (N + 1)) :
    evalMonomial s m / s b ^ d = ∏ j, (s j / s b) ^ (m.1 j : ℕ) := by
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, evalMonomial, m.2]

theorem evalMonomial_div_pow_mem_projectiveChart {N d : ℕ} (s : Fin (N + 1) → K) (m : MonomialOfDegree N d) (b : Fin (N + 1)) :
    evalMonomial s m / s b ^ d ∈ projectiveChart (k := Λ) s b := by
  rw [evalMonomial_div_pow]
  exact Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (div_mem_projectiveChart s b j) _

def linearTimesPowMonomial {N d : ℕ} (hd : 0 < d) (i b : Fin (N + 1)) : MonomialOfDegree N d :=
  mk (fun j => (if j = i then 1 else 0) + (if j = b then d - 1 else 0))
    (by rw [Finset.sum_add_distrib]; simp; omega)

theorem evalMonomial_linearTimesPowMonomial {N d : ℕ} (hd : 0 < d) (s : Fin (N + 1) → K) (i b : Fin (N + 1)) :
    evalMonomial s (linearTimesPowMonomial hd i b) = s i * s b ^ (d - 1) := by
  simp only [linearTimesPowMonomial, evalMonomial_mk, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
    Finset.mem_univ, if_true]

theorem evalMonomial_linearTimesPowMonomial_div {N d : ℕ} (hd : 0 < d) {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0) (i b : Fin (N + 1)) :
    evalMonomial s (linearTimesPowMonomial hd i b) / evalMonomial s (linearTimesPowMonomial hd b b) = s i / s b := by
  rw [evalMonomial_linearTimesPowMonomial, evalMonomial_linearTimesPowMonomial]
  have := hs b
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp

end Veronese

namespace Veronese
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem aeval_mem {ι : Type*} (S : Subalgebra Λ K) (x : ι → K) (hx : ∀ i, x i ∈ S) (G : MvPolynomial ι Λ) :
    MvPolynomial.aeval x G ∈ S := by
  have h : MvPolynomial.aeval x G ∈ Algebra.adjoin Λ (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨G, rfl⟩
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hx i) h

noncomputable def veroneseCoords {N d : ℕ} (s : Fin (N + 1) → K) (G : MvPolynomial (Fin (N + 1)) Λ) :
    Fin (Fintype.card (MonomialOfDegree N d) + 1) → K :=
  Fin.lastCases (MvPolynomial.aeval s G) (fun i => evalMonomial s ((Fintype.equivFin (MonomialOfDegree N d)).symm i))

noncomputable def monomialIndex {N d : ℕ} (m : MonomialOfDegree N d) : Fin (Fintype.card (MonomialOfDegree N d) + 1) :=
  (Fintype.equivFin (MonomialOfDegree N d) m).castSucc

theorem veroneseCoords_last {N d : ℕ} (s : Fin (N + 1) → K) (G : MvPolynomial (Fin (N + 1)) Λ) :
    veroneseCoords (d := d) s G (Fin.last _) = MvPolynomial.aeval s G := by
  simp [veroneseCoords]

theorem veroneseCoords_castSucc {N d : ℕ} (s : Fin (N + 1) → K) (G : MvPolynomial (Fin (N + 1)) Λ) (i : Fin (Fintype.card (MonomialOfDegree N d))) :
    veroneseCoords (d := d) s G i.castSucc = evalMonomial s ((Fintype.equivFin (MonomialOfDegree N d)).symm i) := by
  simp [veroneseCoords]

theorem veroneseCoords_monomialIndex {N d : ℕ} (s : Fin (N + 1) → K) (G : MvPolynomial (Fin (N + 1)) Λ) (m : MonomialOfDegree N d) :
    veroneseCoords (d := d) s G (monomialIndex m) = evalMonomial s m := by
  simp [monomialIndex, veroneseCoords_castSucc]

theorem evalMonomial_linearTimesPowMonomial_self {N d : ℕ} (hd : 0 < d) (s : Fin (N + 1) → K) (b : Fin (N + 1)) : evalMonomial s (linearTimesPowMonomial hd b b) = s b ^ d := by
  rw [evalMonomial_linearTimesPowMonomial, ← pow_succ']; congr 1; omega

theorem projectiveChart_veroneseCoords_eq {N d : ℕ} (hd : 0 < d) {s : Fin (N + 1) → K} (hs : ∀ a, s a ≠ 0)
    (G : MvPolynomial (Fin (N + 1)) Λ) (hG : G.IsHomogeneous d) (b : Fin (N + 1)) :
    projectiveChart (k := Λ) (veroneseCoords s G) (monomialIndex (linearTimesPowMonomial hd b b)) = projectiveChart (k := Λ) s b := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    show veroneseCoords s G i / veroneseCoords s G (monomialIndex (linearTimesPowMonomial hd b b)) ∈ projectiveChart (k := Λ) s b
    rw [veroneseCoords_monomialIndex, evalMonomial_linearTimesPowMonomial_self]
    induction i using Fin.lastCases with
    | last =>
      rw [veroneseCoords_last, ← aeval_div_of_isHomogeneous s b G hG]
      exact aeval_mem _ _ (fun j => div_mem_projectiveChart s b j) G
    | cast i => rw [veroneseCoords_castSucc]; exact evalMonomial_div_pow_mem_projectiveChart s _ b
  · refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    show s i / s b ∈ projectiveChart (k := Λ) (veroneseCoords s G) (monomialIndex (linearTimesPowMonomial hd b b))
    rw [← evalMonomial_linearTimesPowMonomial_div hd hs i b, ← veroneseCoords_monomialIndex (Λ := Λ) s G, ← veroneseCoords_monomialIndex (Λ := Λ) s G]
    exact div_mem_projectiveChart _ _ _

end Veronese

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
