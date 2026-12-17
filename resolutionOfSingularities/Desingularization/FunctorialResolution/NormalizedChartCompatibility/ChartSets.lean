import Desingularization.FunctorialResolution.NormalizedChartCompatibility.LaurentEmbedding
import Desingularization.FunctorialResolution.ChainConstruction.NormalizedChartSets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FiniteGenerationOfNormalBirees
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.NormalizedChartCompatibility

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.ChainConstruction AddMonoidAlgebra

noncomputable section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]
  (Q : BigradedData A K)

lemma coeff_zero_mul_single_zero (X : AddMonoidAlgebra K (ℤ × ℤ)) (t : K) : (X * single 0 t).coeff 0 = X.coeff 0 * t := by
  exact AddMonoidAlgebra.coeff_mul_single_zero X t 0

private lemma chartToLaurent_invSelf_eq {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hu : IsUnit (algebraMap A K (c * c'))) :
    chartToLaurent Q hc hc' hu (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) =
      single (-1, -1) (Ring.inverse (algebraMap A K (c * c'))) := by
  have h1 : chartToLaurent Q hc hc' hu (algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hc * Q.generator hc')) *
      chartToLaurent Q hc hc' hu (IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc')) = 1 := by
    rw [← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  rw [chartToLaurent_algebraMap, toLaurent_elem_mul] at h1
  have h2 : single ((1 : ℤ), (1 : ℤ)) (algebraMap A K (c * c')) *
      single (-1, -1) (Ring.inverse (algebraMap A K (c * c'))) = 1 := by
    rw [single_mul_single, Ring.mul_inverse_cancel _ hu, AddMonoidAlgebra.one_def]
    congr 1
  exact left_inv_eq_right_inv (by rwa [mul_comm] at h1) h2

theorem chartToLaurent_chartMap (𝔠 IS : Ideal A) (hQ : IsReesData Q 𝔠 IS) {c c' : A} (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0))
    (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1)) (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    (hu : IsUnit (algebraMap A K (c * c')))
    (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
    (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c')) :
    chartToLaurent Q hc hc' hu (ρ y) = single 0 (awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c')))) := by
  have hcc : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  obtain ⟨j, x, hxI, hy⟩ := (mem_normalizedBlowupChart_iff' (𝔠 * (𝔠 * IS)) (c * c') hcc
    (y : Localization.Away (algebraMap A K (c * c')))).1 y.2
  have hx : x ∈ Q.piece (j, j) := (mem_diagonal_iff_integralOver_pow Q 𝔠 IS hQ j x).2 hxI
  rw [hX.2.1 j x hx y hy, map_mul (chartToLaurent Q hc hc' hu), map_pow (chartToLaurent Q hc hc' hu),
    chartToLaurent_algebraMap, toLaurent_elem, chartToLaurent_invSelf_eq, single_pow, single_mul_single, hy,
    map_mul (awayToFraction (c * c') hnz), map_pow (awayToFraction (c * c') hnz),
    toFractionRing_algebraMap, toFractionRing_invSelf]
  congr 1
  ext <;> simp [castPairHom_apply]

private lemma coeff_mem_piece_of_mem {f : AddMonoidAlgebra K (ℕ × ℕ)} (hf : f ∈ Q.bigradedAlgebra) (ν : ℕ × ℕ) :
    f.coeff ν ∈ Q.piece ν := by
  classical
  rw [BigradedData.bigradedAlgebra] at hf
  induction hf using Algebra.adjoin_induction generalizing ν with
  | mem x hx =>
    obtain ⟨μ, y, hy, rfl⟩ := hx
    rw [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hy
    · exact zero_mem _
  | algebraMap a =>
    rw [algebraMap_eq_bigradedMonomial_zero, bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ a Q.one_mem_piece
    · exact zero_mem _
  | add x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx ν) (hy ν)
  | mul x y _ _ hx hy =>
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
    dsimp only
    split_ifs with h
    · exact h ▸ Q.mul_mem_piece a b _ _ (hx a) (hy b)
    · exact zero_mem _

theorem coeff_zero_mem_adjoin_union (𝔠 IS : Ideal A) (hQ : IsReesData Q 𝔠 IS) {mc : ℕ} (cc : Fin mc → A)
    (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS)) {c c' b b' : A}
    (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
    (hb : algebraMap A K b ∈ Q.piece (0 + 1, 0)) (hb' : algebraMap A K b' ∈ Q.piece (0, 0 + 1))
    (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    (hu : IsUnit (algebraMap A K (c * c'))) (hub : IsUnit (algebraMap A K (b * b'))) (β : ChartOverlap Q hc hc' hb hb') :
    (overlapToLaurent Q hc hc' hb hb' hu hub β).coeff 0 ∈
      Algebra.adjoin A ((centerChart (K := K) cc (c * c') : Set K) ∪ (centerChart (K := K) cc (b * b') : Set K)) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj
    (algebraMap Q.bigradedAlgebra (Q.Chart hb hb') (Q.generator hc * Q.generator hc')) β
  obtain ⟨m, s, hs⟩ := IsLocalization.Away.surj (Q.generator hb * Q.generator hb') a
  set u := algebraMap A K (c * c') with hu_def
  set v := algebraMap A K (b * b') with hv_def
  have hLa := congrArg (overlapToLaurent Q hc hc' hb hb' hu hub) ha
  rw [map_mul, map_pow, overlapToLaurent_algebraMap, overlapToLaurent_algebraMap, chartToLaurent_algebraMap,
    toLaurent_elem_mul] at hLa
  have hLs := congrArg (chartToLaurent Q hb hb' hub) hs
  rw [map_mul, map_pow, chartToLaurent_algebraMap, chartToLaurent_algebraMap, toLaurent_elem_mul] at hLs
  set L := overlapToLaurent Q hc hc' hb hb' hu hub β
  set P : AddMonoidAlgebra K (ℤ × ℤ) := single (n • ((-1 : ℤ), (-1 : ℤ)) + m • ((-1 : ℤ), (-1 : ℤ)))
    (Ring.inverse u ^ n * Ring.inverse v ^ m) with hP
  have hu1 : u * Ring.inverse u = 1 := Ring.mul_inverse_cancel u hu
  have hv1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hub
  have hinv : single ((1 : ℤ), (1 : ℤ)) u ^ n * single ((1 : ℤ), (1 : ℤ)) v ^ m * P = 1 := by
    rw [hP, single_pow, single_pow, single_mul_single, single_mul_single, AddMonoidAlgebra.one_def]
    congr 1
    · ext <;> simp <;> ring
    · rw [show u ^ n * v ^ m * (Ring.inverse u ^ n * Ring.inverse v ^ m) =
          (u * Ring.inverse u) ^ n * (v * Ring.inverse v) ^ m by ring, hu1, hv1, one_pow, one_pow, one_mul]
  have hL : L = toLaurent Q (s : Q.bigradedAlgebra) * P := by
    calc L = L * (single ((1 : ℤ), (1 : ℤ)) u ^ n * single ((1 : ℤ), (1 : ℤ)) v ^ m * P) := by rw [hinv, mul_one]
      _ = (L * single ((1 : ℤ), (1 : ℤ)) u ^ n) * single ((1 : ℤ), (1 : ℤ)) v ^ m * P := by ring
      _ = toLaurent Q (s : Q.bigradedAlgebra) * P := by rw [hLa, hLs]
  have hidx : (0 : ℤ × ℤ) + -(n • ((-1 : ℤ), (-1 : ℤ)) + m • ((-1 : ℤ), (-1 : ℤ))) = castPairHom (n + m, n + m) := by
    rw [castPairHom_apply]
    ext <;> simp <;> ring
  rw [hL, hP, AddMonoidAlgebra.coeff_mul_single_apply, hidx, toLaurent_coeff]
  set x := (s : AddMonoidAlgebra K (ℕ × ℕ)).coeff (n + m, n + m)
  have hx : x ∈ Q.piece (n + m, n + m) := coeff_mem_piece_of_mem Q s.2 _
  have hcc : c * c' ∈ 𝔠 * (𝔠 * IS) := Ideal.mul_mem_mul hc𝔠 hc'𝔠
  have hsplit : x * (Ring.inverse u ^ n * Ring.inverse v ^ m) =
      (x * Ring.inverse u ^ (n + m)) * (u * Ring.inverse v) ^ m := by
    rw [show (x * Ring.inverse u ^ (n + m)) * (u * Ring.inverse v) ^ m =
        x * Ring.inverse u ^ n * (u * Ring.inverse u) ^ m * Ring.inverse v ^ m by ring, hu1, one_pow, mul_one]
    ring
  rw [hsplit]
  have h1 : x * Ring.inverse u ^ (n + m) ∈ centerChart (K := K) cc (c * c') :=
    mul_inverse_pow_mem_blowupChartAlgebra Q 𝔠 IS hQ cc hspan (c * c') hnz hcc (n + m) hx
  have h2 : u * Ring.inverse v ∈ centerChart (K := K) cc (b * b') := by
    refine mem_blowupChartAlgebra_of_mem_adjoin cc (b * b') ?_
    exact mul_inverse_mem_adjoin_of_mem_span (K := K) cc (b * b') (g := c * c') (by rw [hspan]; exact hcc)
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (SetLike.mem_coe.2 h1)))
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_union_right _ (SetLike.mem_coe.2 h2))) m)

theorem normalizedChartImage_subset_span (k : Type u) [Field k] [PerfectField k] [Algebra k A] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) (𝔠 IS : Ideal A) (hR : IsReesData Q 𝔠 IS) (s : Finset ℕ) (e : ℕ → K) {mc : ℕ}
    (cc : Fin mc → A) (hspan : Ideal.span (Set.range cc) = 𝔠 * (𝔠 * IS))
    (c c' : A) (hc : algebraMap A K c ∈ Q.piece (0 + 1, 0)) (hc' : algebraMap A K c' ∈ Q.piece (0, 0 + 1))
    (hc𝔠 : c ∈ 𝔠) (hc'𝔠 : c' ∈ 𝔠 * IS) (hnz : c * c' ∈ nonZeroDivisors A)
    (ρ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (c * c') →+* Q.Chart hc hc') (hX : IsInvariantChartEmbedding Q 𝔠 IS c c' hc hc' ρ)
    (b b' : A) (hb : algebraMap A K b ∈ Q.piece (0 + 1, 0)) (hb' : algebraMap A K b' ∈ Q.piece (0, 0 + 1))
    (hb𝔠 : b ∈ 𝔠) (hb'𝔠 : b' ∈ 𝔠 * IS) (hnzb : b * b' ∈ nonZeroDivisors A)
    (ρb : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) (𝔠 * (𝔠 * IS)) (b * b') →+* Q.Chart hb hb') (hXb : IsInvariantChartEmbedding Q 𝔠 IS b b' hb hb' ρb) :
    normalizedChartImage k Q 𝔠 IS s e hc hc' hnz ρ ⊆
      Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (c * c') : Set K) ∪ (centerChart (K := K) cc (b * b') : Set K)))
        (normalizedChartImage k Q 𝔠 IS s e hb hb' hnzb ρb) := by
  classical
  intro z hz
  rw [normalizedChartImage] at hz
  obtain ⟨y, hyI, rfl⟩ := hz
  have hu : IsUnit (algebraMap A K (c * c')) := IsLocalization.map_units K (⟨c * c', hnz⟩ : nonZeroDivisors A)
  have hub : IsUnit (algebraMap A K (b * b')) := IsLocalization.map_units K (⟨b * b', hnzb⟩ : nonZeroDivisors A)
  have hFG : Q.bigradedAlgebra.FG := normalBirees_fg k A K 𝔠 IS Q hR
  have hmem : toChartOverlap Q hc hc' hb hb' (ρ y) ∈
      (weightedFittingIdeal k Q hb hb' s e).map (algebraMap (Q.Chart hb hb') (ChartOverlap Q hc hc' hb hb')) := by
    rw [← map_weightedFittingIdeal_toChartOverlap Q hc hc' hb hb' k hft hFG s e]
    exact Ideal.mem_map_of_mem _ hyI
  rw [← map_comap_weightedFittingIdeal Q hb hb' k hFG s e ρb hXb.2.2, Ideal.map_map] at hmem
  have hLHS : awayToFraction (c * c') hnz (y : Localization.Away (algebraMap A K (c * c'))) =
      (overlapToLaurent Q hc hc' hb hb' hu hub (toChartOverlap Q hc hc' hb hb' (ρ y))).coeff 0 := by
    rw [overlapToLaurent_toChartOverlap, chartToLaurent_chartMap Q 𝔠 IS hR hc hc' hc𝔠 hc'𝔠 hnz hu ρ hX y,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl]
  rw [SetLike.mem_coe]
  beta_reduce
  rw [hLHS]
  suffices H : ∀ w ∈ Ideal.map ((algebraMap (Q.Chart hb hb') (ChartOverlap Q hc hc' hb hb')).comp ρb)
      (Ideal.comap ρb (weightedFittingIdeal k Q hb hb' s e)), ∀ r : ChartOverlap Q hc hc' hb hb',
      (overlapToLaurent Q hc hc' hb hb' hu hub (r * w)).coeff 0 ∈
        Submodule.span (Algebra.adjoin A ((centerChart (K := K) cc (c * c') : Set K) ∪ (centerChart (K := K) cc (b * b') : Set K)))
          (normalizedChartImage k Q 𝔠 IS s e hb hb' hnzb ρb) by
    simpa only [one_mul] using H _ hmem 1
  intro w hw
  have hw' : w ∈ Ideal.span (((algebraMap (Q.Chart hb hb') (ChartOverlap Q hc hc' hb hb')).comp ρb) ''
      (Ideal.comap ρb (weightedFittingIdeal k Q hb hb' s e) : Set _)) := hw
  clear hw
  induction hw' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y', hy', rfl⟩ := hx
    intro r
    rw [RingHom.comp_apply, map_mul, overlapToLaurent_algebraMap,
      chartToLaurent_chartMap Q 𝔠 IS hR hb hb' hb𝔠 hb'𝔠 hnzb hub ρb hXb y', coeff_zero_mul_single_zero]
    have hr := coeff_zero_mem_adjoin_union Q 𝔠 IS hR cc hspan hc hc' hb hb' hc𝔠 hc'𝔠 hnz hu hub r
    have hgen : awayToFraction (b * b') hnzb (y' : Localization.Away (algebraMap A K (b * b'))) ∈
        normalizedChartImage k Q 𝔠 IS s e hb hb' hnzb ρb := by
      rw [normalizedChartImage]
      exact ⟨y', hy', rfl⟩
    exact Submodule.smul_mem _ (⟨_, hr⟩ : Algebra.adjoin A _) (Submodule.subset_span hgen)
  | zero =>
    intro r
    rw [mul_zero, map_zero (overlapToLaurent Q hc hc' hb hb' hu hub)]
    simp
  | add x x' _ _ hx hx' =>
    intro r
    rw [mul_add, map_add (overlapToLaurent Q hc hc' hb hb' hu hub), AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx r) (hx' r)
  | smul a x _ hx =>
    intro r
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (r * a)

end

theorem normalized_chart_sets_compatible : NormalizedChartSetsCompatible.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hA hJ
    mc cc hspan hcc c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hX b b' hb hb' hb𝔠 hb'𝔠 hnzb ρb hXb
  apply le_antisymm
  · rw [Submodule.span_le]
    exact normalizedChartImage_subset_span Q k hft hred 𝔠 IS hR s e cc hspan c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hX
      b b' hb hb' hb𝔠 hb'𝔠 hnzb ρb hXb
  · rw [Submodule.span_le]
    have h := normalizedChartImage_subset_span Q k hft hred 𝔠 IS hR s e cc hspan b b' hb hb' hb𝔠 hb'𝔠 hnzb ρb hXb
      c c' hc hc' hc𝔠 hc'𝔠 hnz ρ hX
    rwa [Set.union_comm] at h

end Desingularization.FunctorialResolution.NormalizedChartCompatibility
