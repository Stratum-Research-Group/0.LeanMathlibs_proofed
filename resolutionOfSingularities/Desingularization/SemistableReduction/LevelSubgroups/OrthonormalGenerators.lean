import Desingularization.SemistableReduction.LevelSubgroups.SubstitutionSeries
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.FiniteBestApproximation
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames Desingularization.PolydiscAutomorphisms

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] (K' : Subfield M)

lemma exists_best_approximation_of_sphericallyComplete (hK : Desingularization.AbsorbingWords.SphericallyComplete K') {r : ℕ} (m : Fin r → M) (w : M) :
    ∃ c : Fin r → M, (∀ l, c l ∈ K') ∧ ∀ c' : Fin r → M, (∀ l, c' l ∈ K') →
      ‖w - ∑ l, c l * m l‖ ≤ ‖w - ∑ l, c' l * m l‖ := by
  obtain ⟨c, hc⟩ := Desingularization.SemistableReduction.AlgClosedValuedFields.BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) K' hK r (fun l _ => m l) (fun _ => w)
  have key : ∀ c : Fin r → K', ((fun _ : Fin 1 => w) - ∑ i, (c i : M) • fun _ : Fin 1 => m i) =
      fun _ => w - ∑ l, (c l : M) * m l := by
    intro c; funext x; simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨fun l => c l, fun l => (c l).2, fun c' hc' => ?_⟩
  have := hc (fun l => ⟨c' l, hc' l⟩)
  rw [key, key, pi_norm_const, pi_norm_const] at this
  exact this

variable (hK : Desingularization.AbsorbingWords.SphericallyComplete K') (hv : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K', ‖x‖ = r)
  (A : Subring M) (hA : K'.toSubring ≤ A)
include hK hv hA

lemma exists_orthonormal_generators : ∀ (t : ℕ) (w : Fin t → M), (∀ i, w i ∈ A) → ∃ (r : ℕ) (m : Fin r → M) (a : Fin t → Fin r → M),
      (∀ l, m l ∈ A ∧ ‖m l‖ = 1) ∧ (∀ i l, a i l ∈ K') ∧
      (∀ c : Fin r → M, (∀ l, c l ∈ K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * m l‖) ∧
      ∀ i, w i = ∑ l, a i l * m l := by
  intro t
  induction t with
  | zero =>
    intro w _
    exact ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun l => Fin.elim0 l, fun i => Fin.elim0 i,
      fun _ _ l => Fin.elim0 l, fun i => Fin.elim0 i⟩
  | succ t ih =>
    intro w hw
    obtain ⟨r, m, a, hm, ha, horth, hwa⟩ := ih (fun i => w (Fin.castSucc i)) (fun i => hw _)
    obtain ⟨c, hcK, hc⟩ := exists_best_approximation_of_sphericallyComplete K' hK m (w (Fin.last t))
    set d := w (Fin.last t) - ∑ l, c l * m l with hd
    have hcA : ∀ l, c l ∈ A := fun l => hA (hcK l)
    have hdA : d ∈ A := A.sub_mem (hw _) (A.sum_mem fun l _ => A.mul_mem (hcA l) (hm l).1)
    by_cases hd0 : d = 0
    · refine ⟨r, m, Fin.lastCases c a, hm, ?_, horth, ?_⟩
      · intro i l
        induction i using Fin.lastCases with
        | last => simpa using hcK l
        | cast i => simpa using ha i l
      · intro i
        induction i using Fin.lastCases with
        | last => simp only [Fin.lastCases_last]; rw [← sub_eq_zero, ← hd, hd0]
        | cast i => simpa using hwa i
    · obtain ⟨lam, hlK, hln⟩ := hv ‖d‖⁻¹ (by positivity)
      have hdn : ‖d‖ ≠ 0 := norm_ne_zero_iff.2 hd0
      have hl0 : lam ≠ 0 := by
        intro h; rw [h, norm_zero] at hln; exact (inv_ne_zero hdn) hln.symm
      have hld : ‖lam * d‖ = 1 := by rw [norm_mul, hln, inv_mul_cancel₀ hdn]
      refine ⟨r + 1, Fin.snoc m (lam * d),
        Fin.lastCases (Fin.snoc c lam⁻¹) (fun i => Fin.snoc (a i) 0), ?_, ?_, ?_, ?_⟩
      · intro l
        induction l using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact ⟨A.mul_mem (hA hlK) hdA, hld⟩
        | cast l => simpa using hm l
      · intro i l
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          induction l using Fin.lastCases with
          | last => simpa using K'.inv_mem hlK
          | cast l => simpa using hcK l
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          induction l using Fin.lastCases with
          | last => simpa using K'.zero_mem
          | cast l => simpa using ha i l
      · intro c' hc' l'
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        set S := ∑ l : Fin r, c' (Fin.castSucc l) * m l with hS
        set e := c' (Fin.last r) with he
        have h1 : ‖e‖ ≤ ‖S + e * (lam * d)‖ := by
          by_cases he0 : e = 0
          · rw [he0, norm_zero]; exact norm_nonneg _
          have hel : e * lam ≠ 0 := mul_ne_zero he0 hl0
          have hrw : S + e * (lam * d) =
              (e * lam) * (w (Fin.last t) - ∑ l, (c l - c' (Fin.castSucc l) / (e * lam)) * m l) := by
            rw [hd, hS]
            simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
            have : ∀ l, e * lam * (c' (Fin.castSucc l) / (e * lam) * m l) = c' (Fin.castSucc l) * m l := by
              intro l; field_simp
            simp only [this]; ring
          have hmem : ∀ l, c l - c' (Fin.castSucc l) / (e * lam) ∈ K' := fun l =>
            K'.sub_mem (hcK l) (K'.div_mem (hc' _) (K'.mul_mem (hc' _) hlK))
          rw [hrw, norm_mul, norm_mul]
          calc ‖e‖ = ‖e‖ * ‖lam‖ * ‖d‖ := by rw [mul_assoc, hln, inv_mul_cancel₀ hdn, mul_one]
            _ ≤ _ := mul_le_mul_of_nonneg_left (hc _ hmem) (by positivity)
        have h2 : ‖S‖ ≤ ‖S + e * (lam * d)‖ := by
          have : S = (S + e * (lam * d)) + (-(e * (lam * d))) := by ring
          calc ‖S‖ = ‖(S + e * (lam * d)) + (-(e * (lam * d)))‖ := by rw [← this]
            _ ≤ max ‖S + e * (lam * d)‖ ‖-(e * (lam * d))‖ := IsUltrametricDist.norm_add_le_max _ _
            _ ≤ _ := by
              rw [norm_neg, norm_mul, hld, mul_one]; exact max_le le_rfl h1
        induction l' using Fin.lastCases with
        | last => exact h1
        | cast l => exact (horth (fun l => c' (Fin.castSucc l)) (fun l => hc' _) l).trans h2
      · intro i
        induction i using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul, hd]; ring
        | cast i =>
          simp only [Fin.lastCases_castSucc]
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
          exact hwa i

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def denseSubring : Subring U.OO where
  carrier := {r | ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), r = ∑ i, U.jO (c i) * U.jA (m i)}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    refine ⟨s + t, Fin.append c c', Fin.append m m', ?_⟩
    rw [Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, by simp [Finset.sum_neg_distrib]⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    refine ⟨s * t, fun i => c (finProdFinEquiv.symm i).1 * c' (finProdFinEquiv.symm i).2,
      fun i => m (finProdFinEquiv.symm i).1 * m' (finProdFinEquiv.symm i).2, ?_⟩
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ,
      ← finProdFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.symm_apply_apply, map_mul]; ring

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨l, hl, hln⟩ := U.scal.2 r hr
  exact ⟨l, U.le₁ hl, hln⟩

variable {U} {d d' : ℝ} {δ : U.AA ≃+* U.AA} (hδ : MovesByAtMost U d δ) (hδ' : MovesByAtMost U d' δ.symm)
include hδ'

omit hδ' in
lemma sum_seriesEmbedding_mul_eq_of_basis {r : ℕ} (bA : Fin r → U.AA) {s : ℕ} (c : Fin s → U.O) (aK : Fin s → Fin r → U.K')
    (m : Fin s → U.AA) (hmA : ∀ i, m i = ∑ l, inclCoeffField U (aK i l) * bA l) :
    ∑ i, U.jO (c i) * U.jA (m i) = ∑ l, U.jO (∑ i, c i * U.taylor (aK i l)) * U.jA (bA l) := by
  simp_rw [hmA, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show U.jA (inclCoeffField U (aK i l)) = U.jO (U.taylor (aK i l)) from U.compat _]; ring

omit hδ' in
lemma norm_sum_eq_of_orthonormal_of_supNorm_eq {r : ℕ} (bA : Fin r → U.AA) (hb1 : ∀ l, ‖(bA l : P)‖ ≤ 1)
    (horth : ∀ c : Fin r → P, (∀ l, c l ∈ U.K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * (bA l : P)‖)
    (C C' : Fin r → U.O) (bA' : Fin r → U.AA) (hb1' : ∀ l, ‖(bA' l : P)‖ ≤ 1)
    (horth' : ∀ c : Fin r → P, (∀ l, c l ∈ U.K') → ∀ l, ‖c l‖ ≤ ‖∑ l, c l * (bA' l : P)‖)
    (hC : ∀ l, Desingularization.NonarchimedeanAnalysis.supNorm ((C' l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm ((C l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ‖∑ l, U.jO (C' l) * U.jA (bA' l)‖ = ‖∑ l, U.jO (C l) * U.jA (bA l)‖ := by
  have o1 := U.orthO r bA hb1 horth C
  have o2 := U.orthO r bA' hb1' horth' C'
  refine le_antisymm ((o2 _ (norm_nonneg _)).2 fun l => ?_) ((o1 _ (norm_nonneg _)).2 fun l => ?_)
  · rw [hC]; exact (o1 _ (norm_nonneg _)).1 le_rfl l
  · rw [← hC]; exact (o2 _ (norm_nonneg _)).1 le_rfl l

theorem norm_sum_seriesRingHom_mul_eq {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    ‖∑ i, U.jO (seriesRingHom hδ (c i)) * U.jA (δ (m i))‖ = ‖∑ i, U.jO (c i) * U.jA (m i)‖ := by
  obtain ⟨r, b, a, hb, ha, horth, hm⟩ :=
    exists_orthonormal_generators U.K' U.sph (exists_mem_coeffField_norm_eq U) U.AA U.aff.2.2.1 s (fun i => (m i : P)) (fun i => (m i).2)
  set bA : Fin r → U.AA := fun l => ⟨b l, (hb l).1⟩
  set aK : Fin s → Fin r → U.K' := fun i l => ⟨a i l, ha i l⟩
  have hmA : ∀ i, m i = ∑ l, inclCoeffField U (aK i l) * bA l := fun i => by
    apply Subtype.ext
    rw [hm i]; push_cast; rfl
  have hmA' : ∀ i, δ (m i) = ∑ l, inclCoeffField U (restrictCoeffField hδ (aK i l)) * δ (bA l) := fun i => by
    rw [hmA i, map_sum]; simp only [map_mul]; rfl
  rw [sum_seriesEmbedding_mul_eq_of_basis bA c aK m hmA, sum_seriesEmbedding_mul_eq_of_basis (fun l => δ (bA l)) (fun i => seriesRingHom hδ (c i))
    (fun i l => restrictCoeffField hδ (aK i l)) (fun i => δ (m i)) hmA']
  have hPsi : ∀ l, (∑ i, seriesRingHom hδ (c i) * U.taylor (restrictCoeffField hδ (aK i l))) = seriesRingHom hδ (∑ i, c i * U.taylor (aK i l)) :=
    fun l => by rw [map_sum]; simp only [map_mul, seriesRingHom_taylor]
  simp_rw [hPsi]
  refine norm_sum_eq_of_orthonormal_of_supNorm_eq bA (fun l => (hb l).2.le) horth _ _ _ (fun l => by rw [hδ.iso]; exact (hb l).2.le)
    (fun c' hc' l => ?_) (fun l => supNorm_seriesRingHom hδ hδ' _)
  set y : Fin r → U.AA := fun l => δ.symm ⟨c' l, U.aff.2.2.1 (hc' l)⟩
  have hyK : ∀ l, (y l : P) ∈ U.K' := fun l => (hδ'.base _ (hc' l)).1
  have hsum : ∑ l, c' l * (δ (bA l) : P) = (δ (∑ l, y l * bA l) : P) := by
    rw [map_sum]; push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, RingEquiv.apply_symm_apply]; rfl
  have hyn : ‖(y l : P)‖ = ‖c' l‖ := hδ'.iso _
  rw [hsum, hδ.iso, ← hyn]
  have := horth (fun l => (y l : P)) hyK l
  simpa [bA] using this

end
end Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup
