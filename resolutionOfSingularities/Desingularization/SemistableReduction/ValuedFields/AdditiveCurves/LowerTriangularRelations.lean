import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RescaledEquationSystem
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions

section
variable {n : ℕ} {K : Type u} [Field K]

def LowOrder (A : Matrix (Fin n) (Fin n) K) : Prop := ∀ a c, a < c → A a c = 0

lemma lowerTriangular_blockTriangular {A : Matrix (Fin n) (Fin n) K} (h : LowOrder A) : A.BlockTriangular OrderDual.toDual :=
  fun i j hij => h i j hij

lemma lowerTriangular_mul {A B : Matrix (Fin n) (Fin n) K} (hA : LowOrder A) (hB : LowOrder B) : LowOrder (A * B) :=
  fun a c hac => (lowerTriangular_blockTriangular hA).mul (lowerTriangular_blockTriangular hB) hac

lemma lowerTriangular_inv {A : Matrix (Fin n) (Fin n) K} (hA : LowOrder A) (hd : A.det ≠ 0) : LowOrder A⁻¹ := by
  haveI := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)
  exact fun a c hac => Matrix.blockTriangular_inv_of_blockTriangular (lowerTriangular_blockTriangular hA) hac

lemma lowerTriangular_mul_diag {A B : Matrix (Fin n) (Fin n) K} (hA : LowOrder A) (hB : LowOrder B) (a : Fin n) :
    (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hB l a h, mul_zero]
    · rw [hA a l h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma lowerTriangular_inv_diag {A : Matrix (Fin n) (Fin n) K} (hA : LowOrder A) (hd : A.det ≠ 0) (a : Fin n) :
    A⁻¹ a a * A a a = 1 := by
  rw [← lowerTriangular_mul_diag (lowerTriangular_inv hA hd) hA, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_apply_eq]

lemma map_inv {K' : Type u} [Field K'] (f : K →+* K') {A : Matrix (Fin n) (Fin n) K}
    (hd : A.det ≠ 0) : (A.map f)⁻¹ = A⁻¹.map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.map_one _ f.map_zero f.map_one]

end

section
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames
variable {p j : ℕ} {P : Type u} [NormedField P] (G : GlobalFrame p j P) (β : Fin j → G.O) {m₀ r : ℕ}
  (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (s : ℝ)

def NormalBasis {H : Type u} [NormedField H] (S T : G.E →+* H) : Prop :=
  ∀ a c : Fin m₀, ‖(M.map T * (M.map S)⁻¹) a c‖ ≤ s ^ ((a : ℤ) - (c : ℤ))

def Relation {H : Type u} [NormedField H] (S T : G.E →+* H) : Prop :=
  AgreeOn G β S T ∧ (∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) ∧
    (∀ i, S (b i) = T (b i)) ∧ NormalBasis G M s S T ∧ NormalBasis G M s T S

variable {G β M b s}

lemma relation_symm {H : Type u} [NormedField H] {S T : G.E →+* H} (h : Relation G β M b s S T) :
    Relation G β M b s T S := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, h1, h2⟩ := h
  refine ⟨⟨fun x => (hn x).symm, fun c => (hP c).symm, fun m => (hβ m).symm⟩,
    ⟨d, hd0, hd1, fun x => by rw [norm_sub_rev]; exact hd x⟩, fun i => (hb i).symm, h2, h1⟩

lemma nearby_trans {H : Type u} [NormedField H] [IsUltrametricDist H] (hM : M.det ≠ 0) (hs : 0 < s)
    {S T U : G.E →+* H} (h1 : NormalBasis G M s S T) (h2 : NormalBasis G M s T U) : NormalBasis G M s S U := by
  intro a c
  have hT : (M.map T).det ≠ 0 := by
    rw [show (M.map T).det = T M.det from (RingHom.map_det T M).symm]; exact (map_ne_zero T).mpr hM
  have e : M.map U * (M.map S)⁻¹ = (M.map U * (M.map T)⁻¹) * (M.map T * (M.map S)⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T)⁻¹, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hT), Matrix.one_mul]
  rw [e, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul]
  calc _ ≤ s ^ ((a : ℤ) - l) * s ^ ((l : ℤ) - c) :=
        mul_le_mul (h2 a l) (h1 l c) (norm_nonneg _) (by positivity)
    _ = s ^ ((a : ℤ) - c) := by rw [← zpow_add₀ hs.ne']; ring_nf

lemma relation_trans {H : Type u} [NormedField H] [IsUltrametricDist H] (hM : M.det ≠ 0) (hs : 0 < s)
    {S T U : G.E →+* H} (h1 : Relation G β M b s S T) (h2 : Relation G β M b s T U) : Relation G β M b s S U := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h1
  obtain ⟨⟨hn', hP', hβ'⟩, ⟨d', hd0', hd1', hd'⟩, hb', n2, n2'⟩ := h2
  refine ⟨⟨fun x => ⟨(hn x).1, (hn' x).2⟩, fun c => (hP c).trans (hP' c),
    fun m => (hβ m).trans (hβ' m)⟩, ⟨max d d', le_max_of_le_left hd0, max_lt hd1 hd1', fun x => ?_⟩,
    fun i => (hb i).trans (hb' i), nearby_trans hM hs n1 n2, nearby_trans hM hs n2' n1'⟩
  have e : U x - S x = (U x - T x) + (T x - S x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hd' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (hd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma nearby_map {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} (h : NormalBasis G M s S T) :
    NormalBasis G M s (σ.comp S) (σ.comp T) := by
  intro a c
  have hS : (M.map S).det ≠ 0 := by
    rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]; exact (map_ne_zero S).mpr hM
  have e1 : ∀ R : G.E →+* H, M.map (σ.comp R) = (M.map R).map σ := fun R => by
    rw [Matrix.map_map]; rfl
  rw [e1, e1, map_inv σ hS, ← Matrix.map_mul, Matrix.map_apply, hσ]
  exact h a c

lemma relation_map {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} (h : Relation G β M b s S T) :
    Relation G β M b s (σ.comp S) (σ.comp T) := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h
  refine ⟨⟨fun x => ⟨by simp [hσ, (hn x).1], by simp [hσ, (hn x).2]⟩, fun c => by simp [hP c],
    fun m => by simp [hβ m]⟩, ⟨d, hd0, hd1, fun x => ?_⟩, fun i => by simp [hb i],
    nearby_map σ hσ hM n1, nearby_map σ hσ hM n1'⟩
  simp only [RingHom.comp_apply, ← map_sub, hσ]; exact hd x

lemma relation_of_le {H : Type u} [NormedField H] {S T : G.E →+* H} (h : Relation G β M b s S T) (hs : 1 ≤ s) :
    LengthLe G M S T (s ^ m₀) := by
  have key : ∀ a c : Fin m₀, s ^ ((a : ℤ) - (c : ℤ)) ≤ s ^ m₀ := fun a c => by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hs (by have := c.2; have := a.2; omega)
  exact ⟨one_le_pow₀ hs, fun a c => ⟨(h.2.2.2.1 a c).trans (key a c), (h.2.2.2.2 a c).trans (key a c)⟩⟩

lemma nearby_of_triangular {H : Type u} [NormedField H] {A B : Matrix (Fin m₀) (Fin m₀) H} (hA : LowOrder A)
    (hB : LowOrder B) (hBd : B.det ≠ 0) (hdiag : ∀ a, A a a = B a a) {c : ℝ} (hc : ∀ a c', ‖(A * B⁻¹) a c'‖ ≤ c)
    (hcs : c ≤ s) (hs : 1 ≤ s) : ∀ a c' : Fin m₀, ‖(A * B⁻¹) a c'‖ ≤ s ^ ((a : ℤ) - (c' : ℤ)) := by
  intro a c'
  rcases lt_trichotomy a c' with h | h | h
  · rw [lowerTriangular_mul hA (lowerTriangular_inv hB hBd) a c' h, norm_zero]; positivity
  · subst h
    rw [lowerTriangular_mul_diag hA (lowerTriangular_inv hB hBd), hdiag, mul_comm, lowerTriangular_inv_diag hB hBd, norm_one, sub_self,
      zpow_zero]
  · refine (hc a c').trans (hcs.trans ?_)
    calc s = s ^ (1 : ℤ) := (zpow_one s).symm
      _ ≤ _ := zpow_le_zpow_right₀ hs (by have : (c' : ℕ) < a := h; omega)

variable (k : Type u) [Field k] [Algebra k P]

lemma isFramed_lowerTriangular {r' : ℕ} {b' : Fin r' → G.E} (hF : IsFramed G β k M b') {H : Type u} [NormedField H]
    (T : G.E →+* H) : LowOrder (M.map T) := fun a c h => by simp [hF.1 a c h]

lemma isFramed_det {r' : ℕ} {b' : Fin r' → G.E} (hF : IsFramed G β k M b') : M.det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular M (lowerTriangular_blockTriangular (fun a c h => hF.1 a c h))]
  refine Finset.prod_ne_zero_iff.mpr fun a _ => ?_
  obtain ⟨c, hc, hM⟩ := hF.2.1 a
  rw [hM]; exact (map_ne_zero (G.ψ.comp (algebraMap P G.O))).mpr hc

lemma isFramed_nearby {r' : ℕ} {b' : Fin r' → G.E} (hF : IsFramed G β k M b') {H : Type u} [NormedField H]
    {S T : G.E →+* H} (hA : AgreeOn G β S T) {c : ℝ} (hc : LengthLe G M S T c) (hcs : c ≤ s) (hs : 1 ≤ s) :
    NormalBasis G M s S T ∧ NormalBasis G M s T S := by
  have hd : ∀ (R : G.E →+* H), (M.map R).det ≠ 0 := fun R => by
    rw [show (M.map R).det = R M.det from (RingHom.map_det R M).symm]
    exact (map_ne_zero R).mpr (isFramed_det k hF)
  have hdiag : ∀ a, T (M a a) = S (M a a) := fun a => by
    obtain ⟨c, _, hM⟩ := hF.2.1 a; rw [hM]; exact (hA.2.1 c).symm
  exact ⟨nearby_of_triangular (isFramed_lowerTriangular k hF T) (isFramed_lowerTriangular k hF S) (hd S) (fun a => hdiag a)
      (fun a c' => (hc.2 a c').1) hcs hs,
    nearby_of_triangular (isFramed_lowerTriangular k hF S) (isFramed_lowerTriangular k hF T) (hd T) (fun a => (hdiag a).symm)
      (fun a c' => (hc.2 a c').2) hcs hs⟩

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DerivationExpansions
