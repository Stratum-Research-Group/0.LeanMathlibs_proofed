import Desingularization.FunctorialResolution.PointLifting.WeightEvaluation
import Desingularization.FunctorialResolution.BlowupChartFiniteness.Conditions
import Desingularization.FunctorialResolution.NormalizedChartIdeals.ChartImage
import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
import Desingularization.FunctorialResolution.LocalizedCharts.RatioPrimeIdeal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.PointLifting

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.ChainConstruction

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

lemma pow_mem_graded_left (Q : BigradedData A K) {C : K} (hC : C ∈ Q.piece (0 + 1, 0)) : ∀ a : ℕ, C ^ a ∈ Q.piece (a, 0) := by
  intro a
  induction a with
  | zero => rw [pow_zero]; exact Q.one_mem_piece
  | succ n ih => rw [pow_succ]; exact Q.mul_mem_piece (n, 0) (0 + 1, 0) _ _ ih hC

lemma pow_mem_graded_right (Q : BigradedData A K) {C : K} (hC : C ∈ Q.piece (0, 0 + 1)) : ∀ a : ℕ, C ^ a ∈ Q.piece (0, a) := by
  intro a
  induction a with
  | zero => rw [pow_zero]; exact Q.one_mem_piece
  | succ n ih => rw [pow_succ]; exact Q.mul_mem_piece (0, n) (0, 0 + 1) _ _ ih hC

lemma mul_mem_graded (Q : BigradedData A K) {x y : K} {a b a' b' : ℕ} (hx : x ∈ Q.piece (a, b)) (hy : y ∈ Q.piece (a', b')) :
    x * y ∈ Q.piece (a + a', b + b') := by
  exact Q.mul_mem_piece (a, b) (a', b') x y hx hy

lemma ringInverse_mul_eq {C C' : K} (h : C * Ring.inverse C = 1) (h' : C' * Ring.inverse C' = 1)
    (hu : IsUnit (C * C')) : Ring.inverse (C * C') = Ring.inverse C * Ring.inverse C' := by
  rw [Ring.mul_inverse_rev, mul_comm]

lemma pow_mem_graded_diag (Q : BigradedData A K) {D : K} (hD : D ∈ Q.piece (1, 1)) : ∀ a : ℕ, D ^ a ∈ Q.piece (a, a) := by
  intro a
  induction a with
  | zero => rw [pow_zero]; exact Q.one_mem_piece
  | succ n ih => rw [pow_succ]; exact Q.mul_mem_piece (n, n) (1, 1) _ _ ih hD

end

private lemma isUnit_of_mem_nonZeroDivisors_of_isLocalization {A K : Type u} [CommRing A] [CommRing K]
    [Algebra A K] [IsLocalization (nonZeroDivisors A) K] {z : K} (hz : z ∈ nonZeroDivisors K) :
    IsUnit z := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) z
  have ha : a ∈ nonZeroDivisors A := by
    dsimp only at hz
    rw [mem_nonZeroDivisors_iff_right]
    intro x hx
    have h1 : algebraMap A K x * IsLocalization.mk' K a s = 0 := by
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul, hx, IsLocalization.mk'_zero]
    have h2 : algebraMap A K x = 0 := (mem_nonZeroDivisors_iff_right.mp hz) _ h1
    exact IsLocalization.injective K le_rfl (h2.trans (map_zero _).symm)
  exact isUnit_iff_exists_inv.2 ⟨_, IsLocalization.mk'_mul_mk'_eq_one (S := K) ⟨a, ha⟩ s⟩

private lemma exists_mul_pow_mem_of_isIntegral {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (T C : Subalgebra A K) (hT : ∀ z : K, IsIntegral T z → z ∈ T) {g : K} (hg : g ∈ T)
    (hC : ∀ c ∈ C, ∃ N : ℕ, c * g ^ N ∈ T) {z : K} (hz : IsIntegral C z) :
    ∃ N : ℕ, z * g ^ N ∈ T := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · exact ⟨0, by rw [Subsingleton.elim (z * g ^ 0) 0]; exact T.zero_mem⟩
  obtain ⟨p, hpm, hp⟩ := hz
  have mono : ∀ (x : K) (N M : ℕ), x * g ^ N ∈ T → N ≤ M → x * g ^ M ∈ T := by
    intro x N M h hNM
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hNM
    rw [pow_add, ← mul_assoc]
    exact T.mul_mem h (T.pow_mem hg j)
  have hex : ∀ i : ℕ, ∃ N : ℕ, (p.map (algebraMap C K)).coeff i * g ^ N ∈ T := fun i => by
    rw [Polynomial.coeff_map]
    exact hC _ (p.coeff i).2
  choose Nf hNf using hex
  obtain ⟨N, hNi⟩ : ∃ N : ℕ, ∀ i ≤ (p.map (algebraMap C K)).natDegree,
      (p.map (algebraMap C K)).coeff i * g ^ N ∈ T :=
    ⟨∑ i ∈ Finset.range ((p.map (algebraMap C K)).natDegree + 1), Nf i, fun i hi =>
      mono _ _ _ (hNf i) (Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))⟩
  have hmK : (p.map (algebraMap C K)).Monic := hpm.map _
  have hlifts : (p.map (algebraMap C K)).scaleRoots (g ^ N) ∈ Polynomial.lifts (algebraMap T K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    suffices h : (p.map (algebraMap C K)).coeff i * (g ^ N) ^ ((p.map (algebraMap C K)).natDegree - i) ∈ T from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy i (p.map (algebraMap C K)).natDegree with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, (p.map (algebraMap C K)).natDegree - i = j + 1 :=
        ⟨(p.map (algebraMap C K)).natDegree - i - 1, by omega⟩
      rw [hj, pow_succ', ← mul_assoc]
      exact T.mul_mem (hNi i hi.le) (T.pow_mem (T.pow_mem hg N) j)
    · rw [hi, hmK.coeff_natDegree, Nat.sub_self, pow_zero, mul_one]
      exact T.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
      exact T.zero_mem
  obtain ⟨q, hqmap, -, hqm⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlifts ((Polynomial.monic_scaleRoots_iff _).2 hmK)
  refine ⟨N, hT _ ⟨q, hqm, ?_⟩⟩
  rw [Polynomial.eval₂_eq_eval_map, hqmap, mul_comm z]
  have h := Polynomial.scaleRoots_eval₂_mul (p := p.map (algebraMap C K)) (RingHom.id K) z (g ^ N)
  simp only [RingHom.id_apply] at h
  have h0 : Polynomial.eval₂ (RingHom.id K) z (p.map (algebraMap C K)) = 0 := by
    show Polynomial.eval z (p.map (algebraMap C K)) = 0
    rw [Polynomial.eval_map]
    exact hp
  show Polynomial.eval₂ (RingHom.id K) (g ^ N * z) _ = 0
  rw [h, h0, mul_zero]

private lemma exists_mul_pow_mem_of_mem_blowup {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (T : Subalgebra A K) (hT : ∀ z : K, IsIntegral T z → z ∈ T) {G : Set K} (hG : G ⊆ T) {g : K}
    (hg : g ∈ T) (hgu : Ring.inverse g * g = 1) {z : K}
    (hz : z ∈ ChainConstruction.normalizedBlowupSubalgebra (A := A) (T : Set K) G g) :
    ∃ N : ℕ, z * g ^ N ∈ T := by
  rw [ValuativeIdealOverlaps.mem_blowupChart] at hz
  refine exists_mul_pow_mem_of_isIntegral T
    (Algebra.adjoin A ((T : Set K) ∪ (fun n => n * Ring.inverse g) '' G)) hT hg ?_ hz
  intro c hc
  let R' : Subalgebra A K :=
    { carrier := {x | ∃ N : ℕ, x * g ^ N ∈ T}
      mul_mem' := by
        rintro x y ⟨N, hN⟩ ⟨M, hM⟩
        exact ⟨N + M, by rw [pow_add, mul_mul_mul_comm]; exact T.mul_mem hN hM⟩
      add_mem' := by
        rintro x y ⟨N, hN⟩ ⟨M, hM⟩
        refine ⟨N + M, ?_⟩
        rw [add_mul]
        refine T.add_mem ?_ ?_
        · rw [pow_add, ← mul_assoc]
          exact T.mul_mem hN (T.pow_mem hg M)
        · rw [pow_add, mul_comm (g ^ N), ← mul_assoc]
          exact T.mul_mem hM (T.pow_mem hg N)
      algebraMap_mem' := fun r => ⟨0, by rw [pow_zero, mul_one]; exact T.algebraMap_mem r⟩ }
  have hle : Algebra.adjoin A ((T : Set K) ∪ (fun n => n * Ring.inverse g) '' G) ≤ R' := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨n, hn, rfl⟩)
    · exact ⟨0, by rw [pow_zero, mul_one]; exact hx⟩
    · refine ⟨1, ?_⟩
      show n * Ring.inverse g * g ^ 1 ∈ T
      rw [pow_one, mul_assoc, hgu, mul_one]
      exact hG hn
  exact hle hc

theorem points_lift_to_normalized_chart : Desingularization.FunctorialResolution.BlowupChartFiniteness.PointLiftsFromGeneratorChart.{u} := by
  unfold Desingularization.FunctorialResolution.BlowupChartFiniteness.PointLiftsFromGeneratorChart
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci0 cj0 hh J k₀ d s e
    hRees hDim hArcs hJet mc cc hspan hcc c c' hc hc' hc𝔠 hc'IS hnz ρ hρinv g hgmem hgnz κ _ _ hκ η
    hηk hηnz hT hnorm
  have hunit : IsUnit (algebraMap A K (c * c')) :=
    IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  have hunit' : IsUnit (algebraMap A K c * algebraMap A K c') := by rwa [← map_mul]
  have hcu : IsUnit (algebraMap A K c) := isUnit_of_mul_isUnit_left hunit'
  have hc'u : IsUnit (algebraMap A K c') := isUnit_of_mul_isUnit_right hunit'
  have hCci : algebraMap A K c * Ring.inverse (algebraMap A K c) = 1 := Ring.mul_inverse_cancel _ hcu
  have hC'ci' : algebraMap A K c' * Ring.inverse (algebraMap A K c') = 1 :=
    Ring.mul_inverse_cancel _ hc'u
  have hDu : algebraMap A K (c * c') * Ring.inverse (algebraMap A K (c * c')) = 1 :=
    Ring.mul_inverse_cancel _ hunit
  have hinv : Ring.inverse (algebraMap A K (c * c')) =
      Ring.inverse (algebraMap A K c) * Ring.inverse (algebraMap A K c') := by
    rw [map_mul]
    exact ringInverse_mul_eq hCci hC'ci' hunit'
  have hTX : ∀ z ∈ (centerChart cc (c * c') : Subalgebra A K),
      z ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g :=
    fun z hz => ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inl hz)
  have hT_eq :=
    NormalizedChartIdeals.diagonalFractionSet_eq_blowupChartAlgebra hRees cc hspan hc𝔠 hc'IS hnz
  have hdiag : ∀ (j : ℕ) (x : K), x ∈ Q.piece (j, j) →
      x * Ring.inverse (algebraMap A K (c * c')) ^ j ∈ (centerChart cc (c * c') : Subalgebra A K) := by
    intro j x hx
    have hmem : x * Ring.inverse (algebraMap A K (c * c')) ^ j ∈ diagonalFractionSet Q c c' :=
      show ∃ j', ∃ x' ∈ Q.piece (j', j'), x * Ring.inverse (algebraMap A K (c * c')) ^ j =
        x' * Ring.inverse (algebraMap A K (c * c')) ^ j' from ⟨j, x, hx, rfl⟩
    rw [hT_eq] at hmem
    exact hmem
  have hgen : ∀ ν : ℕ × ℕ, ∀ x ∈ Q.piece ν,
      x * (Ring.inverse (algebraMap A K c) ^ ν.1 * Ring.inverse (algebraMap A K c') ^ ν.2) ∈
        normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := by
    rintro ⟨a, b⟩ x hx
    dsimp only
    apply hTX
    rcases le_total a b with hab | hab
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hmem : x * algebraMap A K c ^ t ∈ Q.piece (a + t, a + t) := by
        have h := mul_mem_graded Q hx (pow_mem_graded_left Q hc t)
        rwa [add_zero] at h
      have h1 : algebraMap A K c ^ t * Ring.inverse (algebraMap A K c) ^ t = 1 := by
        rw [← mul_pow, hCci, one_pow]
      have h2 := hdiag _ _ hmem
      rw [hinv, mul_pow] at h2
      convert h2 using 1
      linear_combination (-(x * Ring.inverse (algebraMap A K c) ^ a *
        Ring.inverse (algebraMap A K c') ^ (a + t))) * h1
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
      have hmem : x * algebraMap A K c' ^ t ∈ Q.piece (b + t, b + t) := by
        have h := mul_mem_graded Q hx (pow_mem_graded_right Q hc' t)
        rwa [add_zero] at h
      have h1 : algebraMap A K c' ^ t * Ring.inverse (algebraMap A K c') ^ t = 1 := by
        rw [← mul_pow, hC'ci', one_pow]
      have h2 := hdiag _ _ hmem
      rw [hinv, mul_pow] at h2
      convert h2 using 1
      linear_combination (-(x * Ring.inverse (algebraMap A K c) ^ (b + t) *
        Ring.inverse (algebraMap A K c') ^ b)) * h1
  have hu := isUnit_evalRees Q _ _ _ hgen η hc hc' hCci hC'ci'
  have hηmul : ∀ (a b : A), η ⟨algebraMap A K (a * b), Subalgebra.algebraMap_mem _ _⟩ =
      η ⟨algebraMap A K a, Subalgebra.algebraMap_mem _ _⟩ *
        η ⟨algebraMap A K b, Subalgebra.algebraMap_mem _ _⟩ := by
    intro a b
    rw [← map_mul]
    congr 1
    exact Subtype.ext (map_mul _ _ _)
  have hηc' : η ⟨algebraMap A K c', Subalgebra.algebraMap_mem _ _⟩ ≠ 0 := by
    intro h0
    apply hηnz
    rw [hηmul, h0, mul_zero]
  refine ⟨mkPoint Q _ _ _ hgen η hc hc' hu, ?_, ?_⟩
  · unfold JetTubes.JetSetup.IsGoodPoint
    refine ⟨mkPoint_algebraMap_field Q _ _ _ hgen η hc hc' hu hηk,
      mkPoint_isParameter Q _ _ _ hgen η hc hc' hu hC'ci' hT, ?_, ?_, hnorm⟩
    · show IsUnit ((mkPoint Q _ _ _ hgen η hc hc' hu).eval
        ((algebraMap A Q.bigradedAlgebra) (S.jetLift S.f)))
      exact (S.isUnit_jetLift_f.map _).map _
    · have hne : η ⟨algebraMap A K c' * Ring.inverse (algebraMap A K c), hT⟩ ≠ 0 := by
        intro h0
        apply hηnz
        have key : η ⟨algebraMap A K (c * c'), Subalgebra.algebraMap_mem _ _⟩ =
            η ⟨algebraMap A K c' * Ring.inverse (algebraMap A K c), hT⟩ *
              η ⟨algebraMap A K (c * c), Subalgebra.algebraMap_mem _ _⟩ := by
          rw [← map_mul]
          congr 1
          apply Subtype.ext
          show algebraMap A K (c * c') =
            algebraMap A K c' * Ring.inverse (algebraMap A K c) * algebraMap A K (c * c)
          rw [map_mul, map_mul]
          linear_combination (-(algebraMap A K c' * algebraMap A K c)) * hCci
        rw [key, h0, zero_mul]
      unfold FormalTubes.hahnNorm
      rw [if_neg hne]
      exact Real.exp_pos _
  · unfold PointLiesOver
    refine ⟨fun f ν xa xb ha hb hf hne =>
      mkPoint_eval_of_mul Q _ _ _ hgen η hc hc' hu f ν xa xb ha hb hf hne, ?_⟩
    intro f
    set gK : K := awayToFraction (c * c') hnz (g : Localization.Away (algebraMap A K (c * c')))
      with hgK
    have hgT : gK ∈ (centerChart cc (c * c') : Subalgebra A K) :=
      LocalizedCharts.toFraction_mem_chart cc hspan (c * c') hnz g
    have hGT : ((fun y : ↥(Rees.normalizedBlowupChart (𝔠 * (𝔠 * IS)) (c * c')) =>
        awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c')))) ''
          SetLike.coe (Ideal.comap ρ (weightedFittingIdeal k Q hc hc' s e))) ⊆
          ((centerChart cc (c * c') : Subalgebra A K) : Set K) := by
      rintro _ ⟨y, -, rfl⟩
      exact LocalizedCharts.toFraction_mem_chart cc hspan (c * c') hnz y
    have hgu : Ring.inverse gK * gK = 1 :=
      Ring.inverse_mul_cancel _ (isUnit_of_mem_nonZeroDivisors_of_isLocalization (A := A) hgnz)
    have hTint : ∀ z : K, IsIntegral (centerChart cc (c * c') : Subalgebra A K) z →
        z ∈ (centerChart cc (c * c') : Subalgebra A K) :=
      fun z hz => ValuativeIdealOverlaps.blowupChart_integrallyClosed _ _ _ z hz
    obtain ⟨N, hN⟩ := exists_mul_pow_mem_of_mem_blowup _ hTint hGT hgT hgu f.2
    have hgNT : gK ^ N ∈ (centerChart cc (c * c') : Subalgebra A K) := pow_mem hgT N
    rw [← SetLike.mem_coe, ← hT_eq] at hN hgNT
    obtain ⟨j, y, hy, hyeq⟩ := hN
    obtain ⟨i, w, hw, hweq⟩ := hgNT
    have hD : algebraMap A K (c * c') ∈ Q.piece (1, 1) := by
      rw [map_mul]
      exact mul_mem_graded Q hc hc'
    have hDui : algebraMap A K (c * c') ^ i * Ring.inverse (algebraMap A K (c * c')) ^ i = 1 := by
      rw [← mul_pow, hDu, one_pow]
    have hDuj : algebraMap A K (c * c') ^ j * Ring.inverse (algebraMap A K (c * c')) ^ j = 1 := by
      rw [← mul_pow, hDu, one_pow]
    have hgX : gK ∈ normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g := hTX _ hgT
    obtain ⟨hpow, hsub⟩ := NormalizedChartIdeals.exists_pow_subset_normalizedChartImage k p A K hft hred
      𝔠 IS Q q m S T6 hρ F ι Λ Ach ci0 cj0 hh J k₀ d s e hRees hDim hArcs hJet mc cc hspan hcc c c' hc hc'
      hc𝔠 hc'IS hnz ρ hρinv
    have hn0G := hsub _ (Ideal.pow_mem_pow (Ideal.mul_le_right hc'IS) hpow)
    have hn0X : algebraMap A K (c' ^ hpow) * Ring.inverse gK ∈
        normalizedChartSubalgebra k Q 𝔠 IS s e cc c c' hc hc' hnz ρ g :=
      ValuativeIdealOverlaps.generator_mem_blowupChart (Or.inr ⟨_, hn0G, rfl⟩)
    have hηg : η ⟨gK, hgX⟩ ≠ 0 := by
      intro h0
      have key : η ⟨algebraMap A K (c' ^ hpow), Subalgebra.algebraMap_mem _ _⟩ =
          η ⟨_, hn0X⟩ * η ⟨gK, hgX⟩ := by
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        show algebraMap A K (c' ^ hpow) = algebraMap A K (c' ^ hpow) * Ring.inverse gK * gK
        rw [mul_assoc, hgu, mul_one]
      have hpow0 : η ⟨algebraMap A K (c' ^ hpow), Subalgebra.algebraMap_mem _ _⟩ =
          η ⟨algebraMap A K c', Subalgebra.algebraMap_mem _ _⟩ ^ hpow := by
        rw [← map_pow]
        congr 1
        apply Subtype.ext
        rw [Subalgebra.coe_pow]
        exact map_pow _ _ _
      apply pow_ne_zero hpow hηc'
      rw [← hpow0, key, h0, mul_zero]
    refine ⟨(i + j, i + j), y * algebraMap A K (c * c') ^ i, w * algebraMap A K (c * c') ^ j,
      ?_, ?_, ?_, ?_⟩
    · have h := mul_mem_graded Q hy (pow_mem_graded_diag Q hD i)
      rwa [add_comm j i] at h
    · exact mul_mem_graded Q hw (pow_mem_graded_diag Q hD j)
    · linear_combination (-((f : K) * w * algebraMap A K (c * c') ^ j)) * hDui +
        (-((f : K) * algebraMap A K (c * c') ^ (i + j))) * hweq +
        algebraMap A K (c * c') ^ (i + j) * hyeq + (y * algebraMap A K (c * c') ^ i) * hDuj
    · rw [mkPoint_el]
      intro h0
      apply pow_ne_zero N hηg
      rw [← map_pow]
      convert h0 using 2
      apply Subtype.ext
      rw [Subalgebra.coe_pow]
      dsimp only
      rw [hweq, ← mul_pow, ← hinv]
      linear_combination (-(w * Ring.inverse (algebraMap A K (c * c')) ^ i)) * hDuj

end Desingularization.FunctorialResolution.PointLifting
