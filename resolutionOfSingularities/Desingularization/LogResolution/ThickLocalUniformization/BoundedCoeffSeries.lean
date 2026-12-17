import Mathlib
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] (P : K →+* Ω) {σ τ : Type}

def CoeffsBoundedBy (F : MvPowerSeries σ K) (t : ℝ) : Prop := ∀ d, ‖P (coeff d F)‖ ≤ t
noncomputable def evalHom (b : σ → Ω) : MvPolynomial σ K →+* Ω := MvPolynomial.eval₂Hom P b
def IsGaussPoint (b : σ → Ω) : Prop := (∀ i, ‖b i‖ ≤ 1) ∧ ∀ (Q : MvPolynomial σ K) d, ‖P (Q.coeff d)‖ ≤ ‖evalHom P b Q‖
def HasValueAt (b : σ → Ω) (F : MvPowerSeries σ K) (z : Ω) : Prop := (∃ t, CoeffsBoundedBy P F t) ∧ ∀ ε : ℝ, 0 < ε →
  ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧ CoeffsBoundedBy P (Q : MvPowerSeries σ K) 1 ∧
    CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z * evalHom P b Q - evalHom P b N‖ ≤ ε

variable {P}
theorem norm_add_le_of_le {x y : Ω} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
theorem norm_sub_le_of_le {x y : Ω} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x - y‖ ≤ t := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le hx (by rwa [norm_neg])
theorem norm_mul_le_mul_of_le {x y : Ω} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ s * t := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

namespace CoeffsBoundedBy
variable {F G : MvPowerSeries σ K} {s t : ℝ}
omit [IsUltrametricDist Ω] in
theorem nonneg (h : CoeffsBoundedBy P F t) : 0 ≤ t := (norm_nonneg _).trans (h 0)
omit [IsUltrametricDist Ω] in
theorem mono (h : CoeffsBoundedBy P F s) (hst : s ≤ t) : CoeffsBoundedBy P F t := fun d => (h d).trans hst
theorem add (h : CoeffsBoundedBy P F t) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F + G) t := fun d => by
  rw [map_add, map_add]; exact norm_add_le_of_le (h d) (h' d)
omit [IsUltrametricDist Ω] in
theorem neg (h : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (-F) t := fun d => by rw [map_neg, map_neg, norm_neg]; exact h d
theorem sub (h : CoeffsBoundedBy P F t) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F - G) t := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem mul (h : CoeffsBoundedBy P F s) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F * G) (s * t) := fun d => by
  classical
  rw [coeff_mul, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nonneg h'.nonneg) fun x _ => by
    rw [map_mul]; exact norm_mul_le_mul_of_le (h _) (h' _)
theorem mul_of_coeffsBoundedBy_one_right (h : CoeffsBoundedBy P F s) (h' : CoeffsBoundedBy P G 1) : CoeffsBoundedBy P (F * G) s := by simpa using h.mul h'
theorem mul_of_coeffsBoundedBy_one_left (h : CoeffsBoundedBy P F 1) (h' : CoeffsBoundedBy P G s) : CoeffsBoundedBy P (F * G) s := by simpa using h.mul h'
omit [IsUltrametricDist Ω] in
theorem of_norm_C_le (c : K) (h : ‖P c‖ ≤ t) : CoeffsBoundedBy P (C c : MvPowerSeries σ K) t := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact h
  · rw [map_zero, norm_zero]; exact (norm_nonneg _).trans h
omit [IsUltrametricDist Ω] in
theorem one : CoeffsBoundedBy P (1 : MvPowerSeries σ K) 1 := by
  have := CoeffsBoundedBy.of_norm_C_le (P := P) (σ := σ) (1 : K) (t := 1) (by simp); simpa using this
omit [IsUltrametricDist Ω] in
theorem coeffsBoundedBy_one_X (i : σ) : CoeffsBoundedBy P (X i : MvPowerSeries σ K) 1 := fun d => by
  classical
  rw [coeff_X]; split_ifs <;> simp
omit [IsUltrametricDist Ω] in
theorem zero (ht : 0 ≤ t) : CoeffsBoundedBy P (0 : MvPowerSeries σ K) t := fun d => by simpa using ht
theorem pow (h : CoeffsBoundedBy P F 1) (n : ℕ) : CoeffsBoundedBy P (F ^ n) 1 := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul_of_coeffsBoundedBy_one_right h
theorem prod {α : Type*} (s : Finset α) (f : α → MvPowerSeries σ K) (h : ∀ a ∈ s, CoeffsBoundedBy P (f a) 1) :
    CoeffsBoundedBy P (∏ a ∈ s, f a) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul_of_coeffsBoundedBy_one_right (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
theorem inv (h : CoeffsBoundedBy P F 1) (h1 : constantCoeff F = 1) : CoeffsBoundedBy P F⁻¹ 1 := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    rw [coeff_inv, h1, inv_one]
    split_ifs
    · simp
    · rw [map_mul, map_neg, map_one, neg_one_mul, norm_neg, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
      split_ifs with hlt
      · rw [map_mul]; simpa using norm_mul_le_mul_of_le (h x.1) (ih _ hlt)
      · simp
theorem of_mul_of_constantCoeff_eq_one (hG : CoeffsBoundedBy P G 1) (h1 : constantCoeff G = 1) (h : CoeffsBoundedBy P (F * G) t) : CoeffsBoundedBy P F t := by
  have : F = F * G * G⁻¹ := by
    rw [mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [h1]; exact one_ne_zero), mul_one]
  rw [this]; exact h.mul_of_coeffsBoundedBy_one_right (hG.inv h1)
theorem subst [Finite σ] {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0) (hcb : ∀ i, CoeffsBoundedBy P (c i) 1)
    (hF : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (MvPowerSeries.subst c F) t := fun d => by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha F d), map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hF.nonneg fun e _ => ?_
  have h1 : CoeffsBoundedBy P (e.prod fun s n => c s ^ n) 1 := prod _ _ fun s _ => (hcb s).pow _
  rw [smul_eq_mul, map_mul]; simpa using norm_mul_le_mul_of_le (hF e) (h1 d)
omit [IsUltrametricDist Ω] in
theorem exists_coe_mvPolynomial (Q : MvPolynomial σ K) : ∃ t, CoeffsBoundedBy P (Q : MvPowerSeries σ K) t :=
  ⟨∑ d ∈ Q.support, ‖P (Q.coeff d)‖, fun d => by
    rw [MvPolynomial.coeff_coe]
    by_cases h : d ∈ Q.support
    · exact Finset.single_le_sum (f := fun d => ‖P (Q.coeff d)‖) (fun _ _ => norm_nonneg _) h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
end CoeffsBoundedBy

variable {b : σ → Ω}
theorem norm_evalHom_le_of_coeffsBoundedBy (hb : ∀ i, ‖b i‖ ≤ 1) {Q : MvPolynomial σ K} {t : ℝ} (h : CoeffsBoundedBy P (Q : MvPowerSeries σ K) t) :
    ‖evalHom P b Q‖ ≤ t := by
  rw [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.nonneg fun d _ => ?_
  have h1 : ‖∏ i ∈ d.support, b i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i)
  have := h d
  rw [MvPolynomial.coeff_coe] at this
  simpa using norm_mul_le_mul_of_le this h1

omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.coeffsBoundedBy_norm_evalHom (h : IsGaussPoint P b) (Q : MvPolynomial σ K) : CoeffsBoundedBy P (Q : MvPowerSeries σ K) ‖evalHom P b Q‖ := fun d => by
  rw [MvPolynomial.coeff_coe]; exact h.2 Q d
omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.one_le_norm_evalHom_of_coeff_zero_eq_one (h : IsGaussPoint P b) {Q : MvPolynomial σ K} (h1 : Q.coeff 0 = 1) : 1 ≤ ‖evalHom P b Q‖ := by
  simpa [h1] using h.2 Q 0
omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.comp_embedding (h : IsGaussPoint P b) (e : τ ↪ σ) : IsGaussPoint P (fun i => b (e i)) := ⟨fun i => h.1 _, fun Q d => by
  have := h.2 (MvPolynomial.rename e Q) (d.mapDomain e)
  rwa [MvPolynomial.coeff_rename_mapDomain _ e.injective, evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename] at this⟩

theorem le_of_forall_pos_le_max {x t : ℝ} (h : ∀ ε, 0 < ε → x ≤ max t ε) (ht : 0 ≤ t) : x ≤ t := by
  refine le_of_forall_pos_le_add fun ε hε => (h ε hε).trans (max_le (by linarith) (by linarith))

namespace HasValueAt
variable {F G : MvPowerSeries σ K} {z w : Ω}
theorem coe_mvPolynomial (Q : MvPolynomial σ K) : HasValueAt P b (Q : MvPowerSeries σ K) (evalHom P b Q) :=
  ⟨CoeffsBoundedBy.exists_coe_mvPolynomial Q, fun ε hε => ⟨Q, 1, by simp, by simpa using CoeffsBoundedBy.one, by simpa using CoeffsBoundedBy.zero hε.le, by simpa using hε.le⟩⟩
theorem hasValueAt_C (c : K) : HasValueAt P b (C c : MvPowerSeries σ K) (P c) := by
  simpa [evalHom] using coe_mvPolynomial (P := P) (b := b) (MvPolynomial.C c)
theorem hasValueAt_X (i : σ) : HasValueAt P b (X i : MvPowerSeries σ K) (b i) := by
  simpa [evalHom] using coe_mvPolynomial (P := P) (b := b) (MvPolynomial.X i)
theorem neg (h : HasValueAt P b F z) : HasValueAt P b (-F) (-z) := ⟨h.1.imp fun _ ht => ht.neg, fun ε hε => by
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  refine ⟨-N, Q, h1, h2, ?_, ?_⟩
  · have : -F * (Q : MvPowerSeries σ K) - ((-N : MvPolynomial σ K) : MvPowerSeries σ K) = -(F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) := by
      have : ((-N : MvPolynomial σ K) : MvPowerSeries σ K) = -(N : MvPowerSeries σ K) :=
        map_neg (MvPolynomial.coeToMvPowerSeries.ringHom) N
      rw [this]; ring
    rw [this]; exact h3.neg
  · rw [map_neg, show -z * evalHom P b Q - -evalHom P b N = -(z * evalHom P b Q - evalHom P b N) by ring, norm_neg]; exact h4⟩
theorem add (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F + G) (z + w) := by
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨t, ht⟩ := h'.1
  refine ⟨⟨max s t, (hs.mono (le_max_left _ _)).add (ht.mono (le_max_right _ _))⟩, fun ε hε => ?_⟩
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  obtain ⟨N', Q', h1', h2', h3', h4'⟩ := h'.2 ε hε
  refine ⟨N * Q' + N' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *; rw [map_mul, h1, h1', mul_one]
  · rw [MvPolynomial.coe_mul]; exact h2.mul_of_coeffsBoundedBy_one_right h2'
  · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      show (F + G) * ((Q : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K)) - ((N : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K) + (N' : MvPowerSeries σ K) * (Q : MvPowerSeries σ K)) =
        (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) * (Q' : MvPowerSeries σ K) +
        (G * (Q' : MvPowerSeries σ K) - (N' : MvPowerSeries σ K)) * (Q : MvPowerSeries σ K) by ring]
    exact (h3.mul_of_coeffsBoundedBy_one_right h2').add (h3'.mul_of_coeffsBoundedBy_one_right h2)
  · rw [map_add, map_mul, map_mul, map_mul, show (z + w) * (evalHom P b Q * evalHom P b Q') - (evalHom P b N * evalHom P b Q' + evalHom P b N' * evalHom P b Q) =
      (z * evalHom P b Q - evalHom P b N) * evalHom P b Q' + (w * evalHom P b Q' - evalHom P b N') * evalHom P b Q by ring]
    exact norm_add_le_of_le (by simpa using norm_mul_le_mul_of_le h4 (norm_evalHom_le_of_coeffsBoundedBy hb h2')) (by simpa using norm_mul_le_mul_of_le h4' (norm_evalHom_le_of_coeffsBoundedBy hb h2))
theorem sub (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F - G) (z - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hb h'.neg
theorem mul (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F * G) (z * w) := by
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨t, ht⟩ := h'.1
  refine ⟨⟨s * t, hs.mul ht⟩, fun ε hε => ?_⟩
  set M := s + t + ‖w‖ + 1 with hM
  have hM0 : 1 ≤ M := by have := hs.nonneg; have := ht.nonneg; have := norm_nonneg w; linarith
  set δ := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδM : δ * M ≤ ε := by
    have := min_le_right 1 (ε / M)
    rwa [le_div_iff₀ (by linarith)] at this
  have hδ1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 δ hδ0
  obtain ⟨N', Q', h1', h2', h3', h4'⟩ := h'.2 δ hδ0
  have hN : CoeffsBoundedBy P (N : MvPowerSeries σ K) M := by
    rw [show (N : MvPowerSeries σ K) = F * (Q : MvPowerSeries σ K) - (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) by ring]
    have := ht.nonneg; have := norm_nonneg w
    exact ((hs.mul_of_coeffsBoundedBy_one_right h2).mono (by linarith)).sub (h3.mono (by linarith))
  refine ⟨N * N', Q * Q', ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *; rw [map_mul, h1, h1', mul_one]
  · rw [MvPolynomial.coe_mul]; exact h2.mul_of_coeffsBoundedBy_one_right h2'
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      show F * G * ((Q : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K)) - (N : MvPowerSeries σ K) * (N' : MvPowerSeries σ K) =
        (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) * (G * (Q' : MvPowerSeries σ K)) +
        (G * (Q' : MvPowerSeries σ K) - (N' : MvPowerSeries σ K)) * (N : MvPowerSeries σ K) by ring]
    have := hs.nonneg; have := norm_nonneg w
    exact ((h3.mul ((ht.mul_of_coeffsBoundedBy_one_right h2').mono (show t ≤ M by linarith))).mono hδM).add ((h3'.mul hN).mono hδM)
  · rw [map_mul, map_mul, show z * w * (evalHom P b Q * evalHom P b Q') - evalHom P b N * evalHom P b N' =
      (z * evalHom P b Q - evalHom P b N) * (w * evalHom P b Q') + (w * evalHom P b Q' - evalHom P b N') * evalHom P b N by ring]
    have := hs.nonneg; have := ht.nonneg
    have hw : ‖w * evalHom P b Q'‖ ≤ M := by
      have := norm_mul_le_mul_of_le (le_refl ‖w‖) (norm_evalHom_le_of_coeffsBoundedBy hb h2'); linarith
    exact norm_add_le_of_le ((norm_mul_le_mul_of_le h4 hw).trans hδM) ((norm_mul_le_mul_of_le h4' (norm_evalHom_le_of_coeffsBoundedBy hb hN)).trans hδM)
theorem norm_le (hg : IsGaussPoint P b) (h : HasValueAt P b F z) {t : ℝ} (ht : CoeffsBoundedBy P F t) : ‖z‖ ≤ t := by
  refine le_of_forall_pos_le_max (fun ε hε => ?_) ht.nonneg
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have hN : CoeffsBoundedBy P (N : MvPowerSeries σ K) (max t ε) := by
    rw [show (N : MvPowerSeries σ K) = F * (Q : MvPowerSeries σ K) - (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) by ring]
    exact ((ht.mul_of_coeffsBoundedBy_one_right h2).mono (le_max_left _ _)).sub (h3.mono (le_max_right _ _))
  have : ‖z * evalHom P b Q‖ ≤ max t ε := by
    rw [show z * evalHom P b Q = (z * evalHom P b Q - evalHom P b N) + evalHom P b N by ring]
    exact norm_add_le_of_le (h4.trans (le_max_right _ _)) (norm_evalHom_le_of_coeffsBoundedBy hg.1 hN)
  rw [norm_mul] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)).trans this
theorem coeffsBoundedBy_norm (hg : IsGaussPoint P b) (h : HasValueAt P b F z) : CoeffsBoundedBy P F ‖z‖ := fun d => by
  refine le_of_forall_pos_le_max (fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have hN : ‖evalHom P b N‖ ≤ max ‖z‖ ε := by
    rw [show evalHom P b N = z * evalHom P b Q - (z * evalHom P b Q - evalHom P b N) by ring]
    exact norm_sub_le_of_le ((by simpa using norm_mul_le_mul_of_le (le_refl ‖z‖) (norm_evalHom_le_of_coeffsBoundedBy hg.1 h2) : ‖z * _root_.Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.evalHom P b Q‖ ≤ ‖z‖).trans (le_max_left _ _))
      (h4.trans (le_max_right _ _))
  have : CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K)) (max ‖z‖ ε) := by
    rw [show F * (Q : MvPowerSeries σ K) = (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) + (N : MvPowerSeries σ K) by ring]
    exact (h3.mono (le_max_right _ _)).add ((hg.coeffsBoundedBy_norm_evalHom N).mono hN)
  exact CoeffsBoundedBy.of_mul_of_constantCoeff_eq_one h2 (by rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, h1]) this d
theorem unique (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (h' : HasValueAt P b F w) : z = w := by
  have := (h.sub hg.1 h').norm_le hg (t := 0) (by rw [sub_self]; exact CoeffsBoundedBy.zero le_rfl)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem norm_eq_one (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (hF : CoeffsBoundedBy P F 1) (h1 : constantCoeff F = 1) : ‖z‖ = 1 :=
  le_antisymm (h.norm_le hg hF) (by simpa [coeff_zero_eq_constantCoeff_apply, h1] using h.coeffsBoundedBy_norm hg 0)
theorem of_ringHom_mvPolynomial (hb : ∀ i, ‖b i‖ ≤ 1) (φ : MvPolynomial τ K →+* MvPowerSeries σ K) (ψ : MvPolynomial τ K →+* Ω)
    (hC : ∀ c, HasValueAt P b (φ (MvPolynomial.C c)) (ψ (MvPolynomial.C c)))
    (hX : ∀ i, HasValueAt P b (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (Q : MvPolynomial τ K) : HasValueAt P b (φ Q) (ψ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hb hq
  | mul_X p i hp => rw [map_mul, map_mul]; exact hp.mul hb (hX i)
end HasValueAt
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
