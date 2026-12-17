import Desingularization.SemistableReduction.PthRootSeries.TangentSetting
import Desingularization.CompleteValuedFields.TruncBoxSeries
import Desingularization.SemistableReduction.TaylorPolydiscs.HullPointsJacobian
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution

section
variable {p : ℕ}

theorem orthonormalPBasis_map_of_isometry {A B : Type u} [NormedField A] [NormedField B] {σ : Type} [Fintype σ] [DecidableEq σ]
    (φ : A →+* B) (hs : Function.Surjective φ) (hn : ∀ x, ‖φ x‖ = ‖x‖) (u : σ → A)
    (h : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => φ (u s)) := by
  refine ⟨fun y => ?_, fun b J => ?_⟩
  · obtain ⟨x, rfl⟩ := hs y
    obtain ⟨a, ha⟩ := h.1 x
    exact ⟨fun I => φ (a I), by rw [ha]; simp [map_sum, map_prod, map_pow, map_mul]⟩
  · choose a ha using fun I => hs (b I)
    have e1 : b = fun I => φ (a I) := funext fun I => (ha I).symm
    subst e1
    have := h.2 a J
    refine ⟨?_, fun m => by rw [hn]; exact this.2 m⟩
    have e2 : ∑ I, (∏ m, φ (u m) ^ (I m : ℕ)) * φ (a I) ^ p =
        φ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) := by
      simp [map_sum, map_prod, map_pow, map_mul]
    rw [e2, hn, hn]; exact this.1

theorem isUnit_det_of_lowerTriangular {K : Type u} [Field K] {m : ℕ} (M : Matrix (Fin m) (Fin m) K)
    (hd : ∀ a, M a a ≠ 0) (ht : ∀ a l, a < l → M a l = 0) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M (fun i j h => ht i j h)]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ => hd a)

theorem sphericallyComplete_of_surjective_isometry {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B] (e : A → B)
    (hs : Function.Surjective e) (hd : ∀ x y, dist (e x) (e y) = dist x y)
    (h : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete B := by
  intro S hS hpair
  let S' : Set (A × ℝ) := {q | (e q.1, q.2) ∈ S}
  obtain ⟨⟨b0, r0⟩, h0⟩ := hS
  obtain ⟨a0, rfl⟩ := hs b0
  obtain ⟨c, hc⟩ := h S' ⟨(a0, r0), h0⟩ (by
    rintro ⟨a, r⟩ ha ⟨a', r'⟩ ha'
    obtain ⟨y, hy1, hy2⟩ := hpair _ ha _ ha'
    obtain ⟨x, rfl⟩ := hs y
    refine ⟨x, ?_, ?_⟩
    · simpa [Metric.mem_closedBall, hd] using hy1
    · simpa [Metric.mem_closedBall, hd] using hy2)
  refine ⟨e c, Set.mem_iInter₂.2 fun q hq => ?_⟩
  obtain ⟨b, r⟩ := q
  obtain ⟨a, rfl⟩ := hs b
  have := Set.mem_iInter₂.1 hc (a, r) hq
  simpa [Metric.mem_closedBall, hd] using this

end

section

lemma norm_sub_le_max {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

variable {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist Q] {ι κ : Type*}

def RowsOrthonormal (s : Finset ι) (f : ι → κ → P) : Prop :=
  ∀ c : ι → P, ∀ α ∈ s, ∃ I, ‖c α‖ ≤ ‖∑ β ∈ s, c β * f β I‖

theorem rowsOrthonormal_map_of_isometry [DecidableEq ι] [IsUltrametricDist P] (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) :
    ∀ (n : ℕ) (s : Finset ι) (f : ι → κ → P), s.card = n → (∀ β ∈ s, ∀ I, ‖f β I‖ ≤ 1) →
      RowsOrthonormal s f → ∀ c : ι → Q, ∀ α ∈ s, ∃ I, ‖c α‖ ≤ ‖∑ β ∈ s, c β * i (f β I)‖ := by
  intro n
  induction n with
  | zero =>
    intro s f hs _ _ c α hα
    rw [Finset.card_eq_zero] at hs; subst hs; simp at hα
  | succ n ih =>
    intro s f hs hint horth c α hα
    set α₀ := α with hα₀
    obtain ⟨I₀, hI₀⟩ := horth (Pi.single α₀ 1) α₀ hα
    have hsum1 : ∀ I, ∑ β ∈ s, (Pi.single α₀ (1 : P) : ι → P) β * f β I = f α₀ I := by
      intro I
      rw [Finset.sum_eq_single α₀ (fun b _ hb => by simp [hb]) (fun h => absurd hα h)]
      simp
    rw [hsum1] at hI₀
    simp only [Pi.single_eq_same, norm_one] at hI₀
    set d := f α₀ I₀ with hd
    have hd1 : ‖d‖ = 1 := le_antisymm (hint α₀ hα I₀) hI₀
    have hd0 : d ≠ 0 := fun h => by rw [h, norm_zero] at hd1; exact zero_ne_one hd1
    set s' := s.erase α₀ with hs'
    have hs'c : s'.card = n := by rw [hs', Finset.card_erase_of_mem hα, hs]; rfl
    let f' : ι → κ → P := fun β I => f β I - (f β I₀ / d) * f α₀ I
    have hf'0 : ∀ β, f' β I₀ = 0 := fun β => by
      simp only [f']; rw [← hd, div_mul_cancel₀ _ hd0, sub_self]
    have hq : ∀ β ∈ s, ‖f β I₀ / d‖ ≤ 1 := fun β hβ => by
      rw [norm_div, hd1, div_one]; exact hint β hβ I₀
    have hint' : ∀ β ∈ s', ∀ I, ‖f' β I‖ ≤ 1 := by
      intro β hβ I
      have hβs := Finset.mem_of_mem_erase hβ
      refine (norm_sub_le_max _ _).trans (max_le (hint β hβs I) ?_)
      rw [norm_mul]; exact mul_le_one₀ (hq β hβs) (norm_nonneg _) (hint α₀ hα I)
    have hsplit : ∀ (R : Type u) [CommRing R] (g : ι → R), ∑ β ∈ s, g β = g α₀ + ∑ β ∈ s', g β :=
      fun R _ g => (Finset.add_sum_erase s g hα).symm
    have horth' : RowsOrthonormal s' f' := by
      intro c' γ hγ
      let c'' : ι → P := fun β => if β = α₀ then -(∑ β ∈ s', c' β * (f β I₀ / d)) else c' β
      obtain ⟨I, hI⟩ := horth c'' γ (Finset.mem_of_mem_erase hγ)
      have hγ0 : γ ≠ α₀ := Finset.ne_of_mem_erase hγ
      refine ⟨I, ?_⟩
      have e1 : c'' γ = c' γ := by simp [c'', hγ0]
      have e2 : ∑ β ∈ s, c'' β * f β I = ∑ β ∈ s', c' β * f' β I := by
        rw [hsplit P]
        have e3 : ∑ β ∈ s', c'' β * f β I = ∑ β ∈ s', c' β * f β I :=
          Finset.sum_congr rfl fun β hβ => by simp [c'', Finset.ne_of_mem_erase hβ]
        rw [e3]
        simp only [c'', if_pos rfl, f', mul_sub, Finset.sum_sub_distrib]
        have e4 : ∑ β ∈ s', c' β * (f β I₀ / d * f α₀ I) = ∑ β ∈ s', c' β * (f β I₀ / d) * f α₀ I :=
          Finset.sum_congr rfl fun β _ => by ring
        rw [e4, ← Finset.sum_mul]; ring
      rw [← e1, ← e2]; exact hI
    have IH := ih s' f' hs'c hint' horth'
    set S : κ → Q := fun I => ∑ β ∈ s, c β * i (f β I) with hS
    set lam : Q := c α₀ + ∑ β ∈ s', c β * i (f β I₀ / d) with hlam
    have hSI : ∀ I, ∑ β ∈ s', c β * i (f' β I) = S I - lam * i (f α₀ I) := by
      intro I
      simp only [hS, hlam, f', map_sub, map_mul, mul_sub, Finset.sum_sub_distrib]
      rw [hsplit Q]
      have e5 : ∑ β ∈ s', c β * (i (f β I₀ / d) * i (f α₀ I)) =
          (∑ β ∈ s', c β * i (f β I₀ / d)) * i (f α₀ I) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ => by ring
      rw [e5]; ring
    have hlamS : ‖lam‖ = ‖S I₀‖ := by
      have := hSI I₀
      simp only [hf'0, map_zero, mul_zero, Finset.sum_const_zero] at this
      rw [eq_sub_iff_add_eq, zero_add] at this
      rw [← this, norm_mul, hi, hd1, mul_one]
    have hother : ∀ γ ∈ s', ∃ I, ‖c γ‖ ≤ ‖S I‖ := by
      intro γ hγ
      obtain ⟨I, hI⟩ := IH c γ hγ
      rw [hSI] at hI
      refine (le_max_iff.1 (hI.trans ((norm_sub_le_max _ _).trans ?_))).elim
        (fun h => ⟨I, h⟩) (fun h => ⟨I₀, h⟩)
      refine max_le_max le_rfl ?_
      rw [norm_mul, hi, ← hlamS]
      exact mul_le_of_le_one_right (norm_nonneg _) (hint α₀ hα I)
    have hc0 : c α₀ = lam - ∑ β ∈ s', c β * i (f β I₀ / d) := by rw [hlam]; ring
    rw [hc0]
    rcases s'.eq_empty_or_nonempty with he | hne
    · refine ⟨I₀, ?_⟩
      rw [he, Finset.sum_empty, sub_zero, hlamS]
    · obtain ⟨γ, hγ, hγle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun β => c β * i (f β I₀ / d))
      obtain ⟨Iγ, hIγ⟩ := hother γ hγ
      have h2 : ‖∑ β ∈ s', c β * i (f β I₀ / d)‖ ≤ ‖S Iγ‖ := by
        refine hγle.trans ?_
        rw [norm_mul, hi]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hq γ (Finset.mem_of_mem_erase hγ))).trans hIγ
      rcases le_total ‖lam‖ ‖∑ β ∈ s', c β * i (f β I₀ / d)‖ with h | h
      · exact ⟨Iγ, (norm_sub_le_max _ _).trans (max_le (h.trans h2) h2)⟩
      · exact ⟨I₀, (norm_sub_le_max _ _).trans (max_le hlamS.le (h.trans hlamS.le))⟩

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma pow_card_le_norm_prod_sub (w : Q) {ε : ℝ} (hε : 0 ≤ ε) :
    ∀ s : Multiset Q, (∀ r ∈ s, ε ≤ ‖w - r‖) → ε ^ Multiset.card s ≤ ‖(s.map (fun r => w - r)).prod‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro h
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ, mul_comm (ε ^ _)]
    exact mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih fun r hr => h r (Multiset.mem_cons_of_mem hr))
      (pow_nonneg hε _) (norm_nonneg _)

theorem exists_isAlgebraic_dist_lt_of_isAlgebraic_closure [IsAlgClosed Q] (F₀ : Subfield Q) (w : Q)
    (hw : IsAlgebraic F₀.topologicalClosure w) {ε : ℝ} (hε : 0 < ε) :
    ∃ w', IsAlgebraic F₀ w' ∧ ‖w' - w‖ < ε := by
  classical
  set F₁ := F₀.topologicalClosure
  set g := minpoly F₁ w with hg
  have hgm : g.Monic := minpoly.monic hw.isIntegral
  have hgw : Polynomial.aeval w g = 0 := minpoly.aeval F₁ w
  set d := g.natDegree
  set B : ℝ := (max 1 ‖w‖) ^ d
  have hB : 1 ≤ B := one_le_pow₀ (le_max_left _ _)
  set δ : ℝ := ε ^ d / (2 * B)
  have hδ : 0 < δ := by positivity
  have happ : ∀ i, ∃ c ∈ F₀, ‖c - ((g.coeff i : F₁) : Q)‖ < δ := by
    intro i
    have hmem : ((g.coeff i : F₁) : Q) ∈ closure (F₀ : Set Q) := (g.coeff i).2
    obtain ⟨c, hc, hdist⟩ := Metric.mem_closure_iff.1 hmem δ hδ
    exact ⟨c, hc, by rw [← dist_eq_norm, dist_comm]; exact hdist⟩
  choose c hcF hc using happ
  set q : Polynomial F₀ := ∑ i : Fin d, Polynomial.C (⟨c i, hcF i⟩ : F₀) * Polynomial.X ^ (i : ℕ)
  have hq : q.degree < d := Polynomial.degree_sum_fin_lt _
  set g' : Polynomial F₀ := Polynomial.X ^ d + q
  have hg'm : g'.Monic := Polynomial.monic_X_pow_add hq
  have hg'd : g'.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.natDegree_X_pow]
  set G' := g'.map (algebraMap F₀ Q)
  have hG'm : G'.Monic := hg'm.map _
  have hspl := IsAlgClosed.splits G'
  have hcard : Multiset.card G'.roots = d := by
    rw [← hspl.natDegree_eq_card_roots, hg'm.natDegree_map, hg'd]
  have heval : G'.eval w = (G'.roots.map (fun r => w - r)).prod := by
    rw [hspl.eval_eq_prod_roots, hG'm.leadingCoeff, one_mul]
  have hdiff : G'.eval w = ∑ i : Fin d, (c i - ((g.coeff i : F₁) : Q)) * w ^ (i : ℕ) := by
    have e1 : G'.eval w = w ^ d + ∑ i : Fin d, c i * w ^ (i : ℕ) := by
      simp [G', g', q, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
      rfl
    have e2 : Polynomial.aeval w g = w ^ d + ∑ i : Fin d, ((g.coeff i : F₁) : Q) * w ^ (i : ℕ) := by
      conv_lhs => rw [hgm.as_sum]
      simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C]
      rw [Finset.sum_range (fun i => (algebraMap F₁ Q) (g.coeff i) * w ^ i)]
      rfl
    rw [e1, ← sub_zero (w ^ d + _), ← hgw, e2]
    simp only [sub_mul, Finset.sum_sub_distrib]; ring
  have hsmall : ‖G'.eval w‖ < ε ^ d := by
    rw [hdiff]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        ‖(c i - ((g.coeff i : F₁) : Q)) * w ^ (i : ℕ)‖ ≤ δ * B := by
      intro i _
      rw [norm_mul, norm_pow]
      refine mul_le_mul (hc i).le ?_ (by positivity) hδ.le
      calc ‖w‖ ^ (i : ℕ) ≤ (max 1 ‖w‖) ^ (i : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
        _ ≤ B := pow_le_pow_right₀ (le_max_left _ _) i.2.le
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) hterm) ?_
    have : δ * B = ε ^ d / 2 := by
      simp only [δ]; field_simp
    rw [this]; have := pow_pos hε d; linarith
  by_contra hno
  push Not at hno
  have hall : ∀ r ∈ G'.roots, ε ≤ ‖w - r‖ := by
    intro r hr
    have hr' : IsAlgebraic F₀ r := by
      refine ⟨g', hg'm.ne_zero, ?_⟩
      have := (Polynomial.mem_roots hG'm.ne_zero).1 hr
      rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
      exact this
    rw [← norm_neg, neg_sub]; exact hno r hr'
  have := pow_card_le_norm_prod_sub w hε.le _ hall
  rw [hcard, ← heval] at this
  linarith

end

section
variable {σ : Type*} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

def PolyCoeffsNormLeOne (G : MvPolynomial σ Q) : Prop := ∀ I, ‖G.coeff I‖ ≤ 1

lemma polyCoeffsNormLeOne_mul {G H : MvPolynomial σ Q} (hG : PolyCoeffsNormLeOne G) (hH : PolyCoeffsNormLeOne H) : PolyCoeffsNormLeOne (G * H) := fun I => by
  classical
  rw [MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hG _) (norm_nonneg _) (hH _)

lemma polyCoeffsNormLeOne_C {c : Q} (hc : ‖c‖ ≤ 1) : PolyCoeffsNormLeOne (MvPolynomial.C c : MvPolynomial σ Q) := fun I => by
  classical
  rw [MvPolynomial.coeff_C]; split_ifs <;> simp [hc]

lemma polyCoeffsNormLeOne_one : PolyCoeffsNormLeOne (1 : MvPolynomial σ Q) := by
  simpa using polyCoeffsNormLeOne_C (σ := σ) (c := (1 : Q)) (by simp)

lemma polyCoeffsNormLeOne_X (m : σ) : PolyCoeffsNormLeOne (MvPolynomial.X m : MvPolynomial σ Q) := fun I => by
  classical
  rw [MvPolynomial.coeff_X']; split_ifs <;> simp

lemma polyCoeffsNormLeOne_sum {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ Q) (h : ∀ i ∈ s, PolyCoeffsNormLeOne (G i)) :
    PolyCoeffsNormLeOne (∑ i ∈ s, G i) := fun I => by
  rw [MvPolynomial.coeff_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi I

lemma polyCoeffsNormLeOne_prod {ι : Type*} (s : Finset ι) (G : ι → MvPolynomial σ Q) (h : ∀ i ∈ s, PolyCoeffsNormLeOne (G i)) :
    PolyCoeffsNormLeOne (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polyCoeffsNormLeOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact polyCoeffsNormLeOne_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma polyCoeffsNormLeOne_pow {G : MvPolynomial σ Q} (hG : PolyCoeffsNormLeOne G) (n : ℕ) : PolyCoeffsNormLeOne (G ^ n) := by
  induction n with
  | zero => simpa using polyCoeffsNormLeOne_one
  | succ n ih => rw [pow_succ]; exact polyCoeffsNormLeOne_mul ih hG

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.TaylorLineSubstitution
