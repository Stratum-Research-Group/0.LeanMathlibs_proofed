import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

noncomputable section

namespace LargeCharacteristic

namespace FineHasseDivision

open MvPowerSeries

variable {σ k : Type*} [Fintype σ] [DecidableEq σ] [CommRing k]

def boxPart (d : σ → ℕ) (s : Finset σ) (h : MvPowerSeries σ (PowerSeries k)) :
    MvPowerSeries σ (PowerSeries k) :=
  fun e => if ∀ l ∈ s, e l < d l then coeff e h else 0

theorem coeff_boxPart (d : σ → ℕ) (s : Finset σ) (h : MvPowerSeries σ (PowerSeries k))
    (e : σ →₀ ℕ) : coeff e (boxPart d s h) = if ∀ l ∈ s, e l < d l then coeff e h else 0 :=
  rfl

def shiftPart (l : σ) (d : ℕ) (h : MvPowerSeries σ (PowerSeries k)) :
    MvPowerSeries σ (PowerSeries k) :=
  fun e => coeff (e + Finsupp.single l d) h

theorem coeff_shiftPart (l : σ) (d : ℕ) (h : MvPowerSeries σ (PowerSeries k)) (e : σ →₀ ℕ) :
    coeff e (shiftPart l d h) = coeff (e + Finsupp.single l d) h :=
  rfl

theorem coeff_X_pow_mul (l : σ) (d : ℕ) (g : MvPowerSeries σ (PowerSeries k)) (e : σ →₀ ℕ) :
    coeff e (X l ^ d * g) = if d ≤ e l then coeff (e - Finsupp.single l d) g else 0 := by
  rw [X_pow_eq, coeff_monomial_mul, one_mul]
  congr 1
  simp [Finsupp.single_le_iff]

theorem sub_boxPart_mem (d : σ → ℕ) (s : Finset σ) (h : MvPowerSeries σ (PowerSeries k)) :
    h - boxPart d s h ∈ Ideal.span (Set.range fun l => (X l : MvPowerSeries σ (PowerSeries k)) ^ d l) := by
  induction s using Finset.induction_on generalizing h with
  | empty =>
    have : boxPart d ∅ h = h := by
      ext e
      simp [coeff_boxPart]
    rw [this, sub_self]
    exact Ideal.zero_mem _
  | insert a s ha ih =>
    have hsplit : boxPart d s h - boxPart d (insert a s) h =
        X a ^ d a * shiftPart a (d a) (boxPart d s h) := by
      ext e
      rw [map_sub, coeff_boxPart, coeff_boxPart, coeff_X_pow_mul]
      by_cases hea : d a ≤ e a
      · rw [if_pos hea, coeff_shiftPart, coeff_boxPart]
        have hle : Finsupp.single a (d a) ≤ e := by
          rw [Finsupp.single_le_iff]
          exact hea
        rw [tsub_add_cancel_of_le hle]
        have hnot : ¬ ∀ l ∈ insert a s, e l < d l := fun hh =>
          absurd (hh a (Finset.mem_insert_self a s)) (not_lt.2 hea)
        rw [if_neg hnot, sub_zero]
      · rw [if_neg hea]
        push Not at hea
        by_cases hs : ∀ l ∈ s, e l < d l
        · have hins : ∀ l ∈ insert a s, e l < d l := by
            intro l hl
            rcases Finset.mem_insert.1 hl with rfl | hl
            · exact hea
            · exact hs l hl
          rw [if_pos hs, if_pos hins, sub_self]
        · have hins : ¬ ∀ l ∈ insert a s, e l < d l := fun hh =>
            hs fun l hl => hh l (Finset.mem_insert_of_mem hl)
          rw [if_neg hs, if_neg hins, sub_zero]
    have : h - boxPart d (insert a s) h =
        (h - boxPart d s h) + (boxPart d s h - boxPart d (insert a s) h) := by ring
    rw [this, hsplit]
    exact Ideal.add_mem _ (ih h) (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩))

def lsum (f : ℕ → MvPowerSeries σ (PowerSeries k)) : MvPowerSeries σ (PowerSeries k) :=
  fun e => PowerSeries.mk fun m =>
    ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (m - j) (coeff e (f j))

theorem coeff_coeff_lsum (f : ℕ → MvPowerSeries σ (PowerSeries k)) (e : σ →₀ ℕ) (m : ℕ) :
    PowerSeries.coeff m (coeff e (lsum f)) =
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (m - j) (coeff e (f j)) := by
  have : coeff e (lsum f) = PowerSeries.mk fun m =>
      ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff (m - j) (coeff e (f j)) := rfl
  rw [this, PowerSeries.coeff_mk]

theorem coeff_coeff_C_lam_pow_mul (N : ℕ) (g : MvPowerSeries σ (PowerSeries k)) (e : σ →₀ ℕ)
    (m : ℕ) :
    PowerSeries.coeff m (coeff e (C (PowerSeries.X ^ N) * g)) =
      if N ≤ m then PowerSeries.coeff (m - N) (coeff e g) else 0 := by
  rw [coeff_C_mul, PowerSeries.coeff_X_pow_mul']

theorem lsum_eq (f : ℕ → MvPowerSeries σ (PowerSeries k)) (N : ℕ) :
    lsum f = ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) * f j +
      C (PowerSeries.X ^ N) * lsum (fun j => f (j + N)) := by
  ext e m
  rw [coeff_coeff_lsum, map_add, map_add, map_sum, map_sum, coeff_coeff_C_lam_pow_mul]
  simp only [coeff_coeff_C_lam_pow_mul]
  by_cases hN : N ≤ m
  · rw [if_pos hN, coeff_coeff_lsum]
    have h1 : Finset.range (m + 1) = Finset.range N ∪ Finset.Ico N (m + 1) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _)
        (by omega)]
    rw [h1, Finset.sum_union (Finset.disjoint_left.2 fun a ha hb => by
      simp at ha hb; omega)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos (by omega)]
    · rw [Finset.sum_Ico_eq_sum_range, show m + 1 - N = m - N + 1 by omega]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [show m - (N + j) = m - N - j by omega, add_comm N j]
  · rw [if_neg hN, add_zero]
    push Not at hN
    have h1 : Finset.range (m + 1) ⊆ Finset.range N := Finset.range_subset_range.2 (by omega)
    rw [← Finset.sum_subset h1 (fun j hj hj' => by
      simp only [Finset.mem_range] at hj hj'
      rw [if_neg (by omega)])]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos (by omega)]

theorem lsum_sub_dvd (f : ℕ → MvPowerSeries σ (PowerSeries k)) (N : ℕ) :
    C (PowerSeries.X ^ N) ∣ lsum f - ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) * f j := by
  rw [lsum_eq f N, add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem eq_zero_of_forall_dvd {x : MvPowerSeries σ (PowerSeries k)}
    (h : ∀ N, C (PowerSeries.X ^ N) ∣ x) : x = 0 := by
  ext e m
  obtain ⟨g, hg⟩ := h (m + 1)
  rw [hg, coeff_coeff_C_lam_pow_mul, if_neg (by omega)]
  simp

theorem eval₂_mem_span_lam (Q : Polynomial (PowerSeries k))
    (hQ : ∀ j, PowerSeries.constantCoeff (Q.coeff j) = 0) (x : MvPowerSeries σ (PowerSeries k)) :
    Q.eval₂ C x ∈ Ideal.span {(C PowerSeries.X : MvPowerSeries σ (PowerSeries k))} := by
  rw [Polynomial.eval₂_eq_sum]
  refine Ideal.sum_mem _ fun j _ => ?_
  dsimp only
  obtain ⟨c, hc⟩ := PowerSeries.X_dvd_iff.2 (hQ j)
  rw [hc, map_mul, mul_assoc]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)

variable (P : σ → Polynomial (PowerSeries k))

def idealP : Ideal (MvPowerSeries σ (PowerSeries k)) :=
  Ideal.span (Set.range fun l => (P l).eval₂ C (X l))

theorem X_pow_mem (hmon : ∀ l, (P l).Monic)
    (hdist : ∀ l j, j < (P l).natDegree → PowerSeries.constantCoeff ((P l).coeff j) = 0)
    (l : σ) :
    (X l : MvPowerSeries σ (PowerSeries k)) ^ (P l).natDegree ∈
      idealP P ⊔ Ideal.span {(C PowerSeries.X : MvPowerSeries σ (PowerSeries k))} := by
  have hQ : ∀ j, PowerSeries.constantCoeff
      ((P l - Polynomial.X ^ (P l).natDegree).coeff j) = 0 := by
    intro j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow]
    rcases lt_trichotomy j (P l).natDegree with hj | hj | hj
    · rw [if_neg hj.ne, sub_zero]
      exact hdist l j hj
    · rw [if_pos hj, hj, (hmon l).coeff_natDegree, sub_self, map_zero]
    · rw [if_neg hj.ne', sub_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  have h1 := eval₂_mem_span_lam _ hQ (X l : MvPowerSeries σ (PowerSeries k))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow] at h1
  have : (X l : MvPowerSeries σ (PowerSeries k)) ^ (P l).natDegree =
      (P l).eval₂ C (X l) - ((P l).eval₂ C (X l) - X l ^ (P l).natDegree) := by ring
  rw [this]
  exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨l, rfl⟩))
    (Ideal.mem_sup_right h1)

theorem exists_step (hmon : ∀ l, (P l).Monic)
    (hdist : ∀ l j, j < (P l).natDegree → PowerSeries.constantCoeff ((P l).coeff j) = 0)
    (h : MvPowerSeries σ (PowerSeries k)) :
    ∃ a : σ → MvPowerSeries σ (PowerSeries k), ∃ h' : MvPowerSeries σ (PowerSeries k),
      h = boxPart (fun l => (P l).natDegree) Finset.univ h +
        ∑ l, a l * (P l).eval₂ C (X l) + C PowerSeries.X * h' := by
  have hmem := sub_boxPart_mem (fun l => (P l).natDegree) Finset.univ h
  have hle : Ideal.span (Set.range fun l =>
      (X l : MvPowerSeries σ (PowerSeries k)) ^ (P l).natDegree) ≤
      idealP P ⊔ Ideal.span {(C PowerSeries.X : MvPowerSeries σ (PowerSeries k))} := by
    rw [Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    exact X_pow_mem P hmon hdist l
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (hle hmem)
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hy
  obtain ⟨h', hh'⟩ := Ideal.mem_span_singleton'.1 hz
  refine ⟨a, h', ?_⟩
  rw [← ha, ← hh'] at hyz
  linear_combination -hyz

theorem exists_box_sub_mem (hmon : ∀ l, (P l).Monic)
    (hdist : ∀ l j, j < (P l).natDegree → PowerSeries.constantCoeff ((P l).coeff j) = 0)
    (h : MvPowerSeries σ (PowerSeries k)) :
    ∃ L : MvPowerSeries σ (PowerSeries k),
      (∀ e, coeff e L ≠ 0 → ∀ l, e l < (P l).natDegree) ∧ h - L ∈ idealP P := by
  classical
  choose a h' hstep using exists_step P hmon hdist
  let seq : ℕ → MvPowerSeries σ (PowerSeries k) := fun N => Nat.rec h (fun _ g => h' g) N
  have hseq : ∀ N, seq (N + 1) = h' (seq N) := fun N => rfl
  let box : ℕ → MvPowerSeries σ (PowerSeries k) := fun j =>
    boxPart (fun l => (P l).natDegree) Finset.univ (seq j)
  have hpartial : ∀ N, h = ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) *
      (box j + ∑ l, a (seq j) l * (P l).eval₂ C (X l)) + C (PowerSeries.X ^ N) * seq N := by
    intro N
    induction N with
    | zero => simp [seq]
    | succ N ih =>
      rw [Finset.sum_range_succ, hseq, ih]
      conv_lhs => rw [hstep (seq N)]
      simp only [box, map_pow]
      ring
  let L := lsum box
  let Q : σ → MvPowerSeries σ (PowerSeries k) := fun l => lsum fun j => a (seq j) l
  refine ⟨L, ?_, ?_⟩
  · intro e he l
    by_contra hl
    apply he
    ext m
    rw [coeff_coeff_lsum]
    simp only [map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have : coeff e (box j) = 0 := by
      simp only [box]
      rw [coeff_boxPart, if_neg fun hh => hl (hh l (Finset.mem_univ l))]
    rw [this, map_zero]
  · have hzero : h - L - ∑ l, Q l * (P l).eval₂ C (X l) = 0 := by
      apply eq_zero_of_forall_dvd
      intro N
      have e1 := lsum_sub_dvd box N
      have e2 : ∀ l, C (PowerSeries.X ^ N) ∣
          (Q l - ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) * a (seq j) l) *
            (P l).eval₂ C (X l) := fun l =>
        dvd_mul_of_dvd_left (lsum_sub_dvd (fun j => a (seq j) l) N) _
      have e3 : C (PowerSeries.X ^ N) ∣ C (PowerSeries.X ^ N) * seq N := dvd_mul_right _ _
      have key : h - L - ∑ l, Q l * (P l).eval₂ C (X l) =
          C (PowerSeries.X ^ N) * seq N - (L - ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) * box j) -
            ∑ l, (Q l - ∑ j ∈ Finset.range N, C (PowerSeries.X ^ j) * a (seq j) l) *
              (P l).eval₂ C (X l) := by
        conv_lhs => rw [hpartial N]
        simp only [mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.range N) (t := Finset.univ)]
        simp only [mul_assoc]
        ring
      rw [key]
      exact dvd_sub (dvd_sub e3 e1) (Finset.dvd_sum fun l _ => e2 l)
    have : h - L = ∑ l, Q l * (P l).eval₂ C (X l) := by
      rw [← sub_eq_zero, hzero]
    rw [this]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨l, rfl⟩)

def boxSet (d : σ → ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun l => Finset.range (d l)).image Finsupp.equivFunOnFinite.symm

theorem mem_boxSet (d : σ → ℕ) (e : σ →₀ ℕ) : e ∈ boxSet d ↔ ∀ l, e l < d l := by
  constructor
  · intro he l
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 he
    have := Fintype.mem_piFinset.1 hf l
    simpa using this
  · intro he
    refine Finset.mem_image.2 ⟨⇑e, Fintype.mem_piFinset.2 fun l => by simpa using he l, ?_⟩
    simp

theorem map_coe_eq {A : Type*} [CommRing A] (F G : MvPowerSeries σ (PowerSeries k) →+* A)
    (hC : ∀ a, F (C a) = G (C a)) (hX : ∀ l, F (X l) = G (X l))
    (q : MvPolynomial σ (PowerSeries k)) :
    F (q : MvPowerSeries σ (PowerSeries k)) = G q := by
  have : F.comp (MvPolynomial.coeToMvPowerSeries.ringHom) =
      G.comp (MvPolynomial.coeToMvPowerSeries.ringHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [hC]
    · intro l
      simp [hX]
  exact congrArg (fun φ : MvPolynomial σ (PowerSeries k) →+* A => φ q) this

theorem map_eq_of_box {A : Type*} [CommRing A] (F G : MvPowerSeries σ (PowerSeries k) →+* A)
    (hC : ∀ a, F (C a) = G (C a)) (hX : ∀ l, F (X l) = G (X l)) (d : σ → ℕ)
    (L : MvPowerSeries σ (PowerSeries k)) (hL : ∀ e, coeff e L ≠ 0 → ∀ l, e l < d l) :
    F L = G L := by
  classical
  let q : MvPolynomial σ (PowerSeries k) :=
    ∑ e ∈ boxSet d, MvPolynomial.monomial e (coeff e L)
  have hq : (q : MvPowerSeries σ (PowerSeries k)) = L := by
    refine MvPowerSeries.ext fun e => ?_
    rw [MvPolynomial.coeff_coe]
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with he
    · rfl
    · by_contra hne
      exact he ((mem_boxSet d e).2 (hL e (Ne.symm hne)))
  rw [← hq]
  exact map_coe_eq F G hC hX q

theorem ringHom_ext {A : Type*} [CommRing A] (J : Ideal A)
    (hJ : ∀ a, (∀ M : ℕ, a ∈ J ^ M) → a = 0)
    (F G : MvPowerSeries σ (PowerSeries k) →+* A) (hC : ∀ a, F (C a) = G (C a))
    (hX : ∀ l, F (X l) = G (X l)) (hmon : ∀ l, (P l).Monic)
    (hdist : ∀ l j, j < (P l).natDegree → PowerSeries.constantCoeff ((P l).coeff j) = 0)
    (hP : ∀ l, F ((P l).eval₂ C (X l)) ∈ J) : F = G := by
  classical
  have hPG : ∀ l, F ((P l).eval₂ C (X l)) = G ((P l).eval₂ C (X l)) := by
    intro l
    rw [Polynomial.hom_eval₂, Polynomial.hom_eval₂, hX l]
    congr 1
    ext a
    exact hC a
  have hmap : ∀ l, (P l).map PowerSeries.constantCoeff = Polynomial.X ^ (P l).natDegree := by
    intro l
    ext j
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow]
    rcases lt_trichotomy j (P l).natDegree with hj | hj | hj
    · rw [if_neg hj.ne]
      exact hdist l j hj
    · rw [if_pos hj, hj, (hmon l).coeff_natDegree, map_one]
    · rw [if_neg hj.ne', Polynomial.coeff_eq_zero_of_natDegree_lt hj, map_zero]
  ext1 h
  apply sub_eq_zero.1
  apply hJ
  intro M
  let PM : σ → Polynomial (PowerSeries k) := fun l => P l ^ M
  have hmonM : ∀ l, (PM l).Monic := fun l => (hmon l).pow M
  have hdistM : ∀ l j, j < (PM l).natDegree →
      PowerSeries.constantCoeff ((PM l).coeff j) = 0 := by
    intro l j hj
    have h1 : (PM l).map PowerSeries.constantCoeff = Polynomial.X ^ (M * (P l).natDegree) := by
      simp only [PM, Polynomial.map_pow, hmap l, ← pow_mul, mul_comm]
    have h2 : (PM l).natDegree = M * (P l).natDegree := by
      simp only [PM, (hmon l).natDegree_pow]
    have := congrArg (fun Q => Polynomial.coeff Q j) h1
    simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
    rw [this, if_neg (by omega)]
  obtain ⟨L, hL, hmem⟩ := exists_box_sub_mem PM hmonM hdistM h
  obtain ⟨a, ha⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  have hLeq := map_eq_of_box F G hC hX _ L hL
  have : F h - G h = ∑ l, (F (a l) - G (a l)) * F ((P l).eval₂ C (X l)) ^ M := by
    have e1 : h = L + ∑ l, a l * (PM l).eval₂ C (X l) := by rw [ha]; ring
    rw [e1, map_add, map_add, hLeq, map_sum, map_sum]
    simp only [PM, Polynomial.eval₂_pow, map_mul, map_pow, ← hPG]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [this]
  exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hP l) M)

end FineHasseDivision

end LargeCharacteristic

end
