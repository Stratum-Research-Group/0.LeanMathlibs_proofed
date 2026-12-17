import Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent.NormalizedChartMap
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.FormalTubes.AdicApproximation MvPolynomial

theorem exists_monic_of_isIntegral_mul_pow {B R L : Type*} [CommRing B] [CommRing R] [CommRing L] [Nontrivial L] [Algebra B L] (f : R →+* L) (u : L)
    (hu : u ∈ f.range) (hB : ∀ b : B, ∃ m : ℕ, algebraMap B L b * u ^ m ∈ f.range) (y : L) (hy : IsIntegral B y) :
    ∃ (M : ℕ) (q : Polynomial R), q.Monic ∧ q.eval₂ f (y * u ^ M) = 0 := by
  obtain ⟨p, hpm, hpy⟩ := hy
  choose m hm using hB
  let M := ∑ i ∈ Finset.range p.natDegree, m (p.coeff i)
  let P : Polynomial L := (p.map (algebraMap B L)).scaleRoots (u ^ M)
  have hdeg : (p.map (algebraMap B L)).natDegree = p.natDegree := hpm.natDegree_map _
  have hPm : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_scaleRoots]
    exact hpm.map _
  have hPl : P ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots, hdeg, Polynomial.coeff_map, ← RingHom.coe_range, SetLike.mem_coe]
    rcases lt_or_ge i p.natDegree with hi | hi
    · have h1 : m (p.coeff i) ≤ M * (p.natDegree - i) :=
        le_trans (Finset.single_le_sum (f := fun i => m (p.coeff i)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.2 hi)) (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hi))
      rw [← pow_mul, ← Nat.add_sub_cancel' h1, pow_add, ← mul_assoc]
      exact f.range.mul_mem (hm _) (f.range.pow_mem hu _)
    · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
      rcases eq_or_lt_of_le hi with h | h
      · rw [← h, hpm.coeff_natDegree, map_one]
        exact f.range.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact f.range.zero_mem
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hPl hPm
  refine ⟨M, q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq, mul_comm y]
  have h := Polynomial.scaleRoots_eval₂_mul (p := p.map (algebraMap B L)) (RingHom.id L) y (u ^ M)
  rw [RingHom.id_apply, Polynomial.eval₂_map, RingHom.id_comp, hpy, mul_zero] at h
  exact h

section

variable {k : Type u} [Field k] {A₁ : Type u} [CommRing A₁] [Algebra k A₁] (c : ℕ) (σZ : Type)
  (s : MvPolynomial σZ k) (J : Ideal A₁) (j : A₁)

noncomputable abbrev blowupChartPolynomialEval : MvPolynomial σZ (MvPolynomial (Fin c) (blowupChart J j)) →+* ExtendedChartLocalization c σZ s j :=
  (chartPolynomialEval c σZ s j).comp (MvPolynomial.map (MvPolynomial.map (algebraMap (blowupChart J j) (Localization.Away j))))

noncomputable abbrev denominatorInChart : ExtendedChartLocalization c σZ s j :=
  algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j)
    (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (liftedDenominator (A₁ := A₁) c σZ s))

theorem blowupChartPolynomialEval_map (q : DoublePolynomialRing (A₁ := A₁) c σZ) :
    blowupChartPolynomialEval c σZ s J j (MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (blowupChart J j))) q) =
      algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j)
        (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) q) := by
  have key : (blowupChartPolynomialEval c σZ s J j).comp
        (MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (blowupChart J j)))) =
      (algebraMap (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ExtendedChartLocalization c σZ s j)).comp
        (algebraMap (DoublePolynomialRing (A₁ := A₁) c σZ) (AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      induction a using MvPolynomial.induction_on with
      | C r =>
        simp [blowupChartPolynomialEval, chartPolynomialEval, extendedChartMap]
        exact IsLocalization.map_eq _ _
      | add p q hp hq => simp only [map_add] at hp hq ⊢; rw [hp, hq]
      | mul_X p i hp =>
        simp only [map_mul] at hp ⊢
        rw [hp]
        simp [blowupChartPolynomialEval, chartPolynomialEval]
    · intro z
      simp [blowupChartPolynomialEval, chartPolynomialEval]
  exact RingHom.congr_fun key q

theorem denominatorInChart_mem_range : denominatorInChart c σZ s j ∈ (blowupChartPolynomialEval c σZ s J j).range := by
  exact ⟨_, blowupChartPolynomialEval_map c σZ s J j (liftedDenominator (A₁ := A₁) c σZ s)⟩

theorem exists_pow_mul_base_mem_range (x : AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) :
    ∃ m : ℕ, algebraMap _ (ExtendedChartLocalization c σZ s j) x * denominatorInChart c σZ s j ^ m ∈ (blowupChartPolynomialEval c σZ s J j).range := by
  obtain ⟨⟨q, d⟩, hqd⟩ := IsLocalization.surj
    (Submonoid.powers (MvPolynomial.map (algebraMap k (MvPolynomial (Fin c) A₁)) s)) x
  obtain ⟨e, he⟩ := (Submonoid.mem_powers_iff _ _).1 d.2
  refine ⟨e, MvPolynomial.map (MvPolynomial.map (algebraMap A₁ (blowupChart J j))) q, ?_⟩
  rw [blowupChartPolynomialEval_map]
  simp only at hqd
  rw [← hqd, ← he, map_mul, map_pow, map_pow]

private theorem mul_pow_add_mem {L : Type*} [CommRing L] {S : Subring L} {x d : L} (hd : d ∈ S) {m : ℕ}
    (h : x * d ^ m ∈ S) (n : ℕ) : x * d ^ (m + n) ∈ S := by
  rw [pow_add, ← mul_assoc]
  exact S.mul_mem h (S.pow_mem hd n)

theorem exists_pow_mul_generator_mem_range (a : AwayMvPolynomial k (MvPolynomial (Fin c) A₁) σZ s) (ha : a ∈ J.map (baseInclusion k A₁ c σZ s)) :
    ∃ m : ℕ, algebraMap _ (ExtendedChartLocalization c σZ s j) a * IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) * denominatorInChart c σZ s j ^ m ∈
      (blowupChartPolynomialEval c σZ s J j).range := by
  have hden := denominatorInChart_mem_range c σZ s J j
  rw [Ideal.map] at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a', ha', rfl⟩ := hx
    refine ⟨0, ?_⟩
    rw [pow_zero, mul_one]
    have hb : algebraMap A₁ (Localization.Away j) a' * IsLocalization.Away.invSelf j ∈ blowupChart J j := by
      unfold blowupChart
      exact Algebra.subset_adjoin ⟨a', ha', rfl⟩
    have hinv : extendedChartMap c σZ s j (IsLocalization.Away.invSelf j) =
        IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) := by
      have h1 := IsLocalization.Away.mul_invSelf (S := ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s j)
      have h2 := congrArg (extendedChartMap c σZ s j) (IsLocalization.Away.mul_invSelf (S := Localization.Away j) j)
      rw [map_mul, map_one] at h2
      have h3 : extendedChartMap c σZ s j (algebraMap A₁ (Localization.Away j) j) =
          algebraMap _ (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s j) := by
        unfold extendedChartMap
        exact IsLocalization.map_eq _ _
      rw [h3] at h2
      calc extendedChartMap c σZ s j (IsLocalization.Away.invSelf j)
          = extendedChartMap c σZ s j (IsLocalization.Away.invSelf j) *
            (algebraMap _ (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s j) *
              IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j)) := by rw [h1, mul_one]
        _ = (algebraMap _ (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s j) *
              extendedChartMap c σZ s j (IsLocalization.Away.invSelf j)) *
              IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) := by ring
        _ = IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) := by rw [h2, one_mul]
    refine ⟨MvPolynomial.C (MvPolynomial.C ⟨_, hb⟩), ?_⟩
    have h4 : extendedChartMap c σZ s j (algebraMap A₁ (Localization.Away j) a') =
        algebraMap _ (ExtendedChartLocalization c σZ s j) (baseInclusion k A₁ c σZ s a') := by
      unfold extendedChartMap
      exact IsLocalization.map_eq _ _
    simp only [blowupChartPolynomialEval, chartPolynomialEval, RingHom.coe_comp, Function.comp_apply,
      MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
    show extendedChartMap c σZ s j (algebraMap A₁ (Localization.Away j) a' * IsLocalization.Away.invSelf j) = _
    rw [map_mul, h4, hinv]
    rfl
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    rw [map_add, add_mul, add_mul]
    refine add_mem (mul_pow_add_mem hden h1 m2) ?_
    rw [Nat.add_comm m1 m2]
    exact mul_pow_add_mem hden h2 m1
  | smul w x _ hx =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := exists_pow_mul_base_mem_range c σZ s J j w
    refine ⟨m2 + m1, ?_⟩
    have e : algebraMap _ (ExtendedChartLocalization c σZ s j) (w • x) *
        IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) * denominatorInChart c σZ s j ^ (m2 + m1) =
        (algebraMap _ (ExtendedChartLocalization c σZ s j) w * denominatorInChart c σZ s j ^ m2) *
          (algebraMap _ (ExtendedChartLocalization c σZ s j) x *
            IsLocalization.Away.invSelf (baseInclusion k A₁ c σZ s j) * denominatorInChart c σZ s j ^ m1) := by
      rw [smul_eq_mul, map_mul, pow_add]
      ring
    rw [e]
    exact mul_mem h2 h1

theorem exists_pow_mul_mem_range_of_mem_blowupChart (b : ExtendedChartLocalization c σZ s j) (hb : b ∈ blowupChart (J.map (baseInclusion k A₁ c σZ s)) (baseInclusion k A₁ c σZ s j)) :
    ∃ m : ℕ, b * denominatorInChart c σZ s j ^ m ∈ (blowupChartPolynomialEval c σZ s J j).range := by
  have hden := denominatorInChart_mem_range c σZ s J j
  unfold blowupChart at hb
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact exists_pow_mul_generator_mem_range c σZ s J j a ha
  | algebraMap w => exact exists_pow_mul_base_mem_range c σZ s J j w
  | add x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    rw [add_mul]
    refine add_mem (mul_pow_add_mem hden h1 m2) ?_
    rw [Nat.add_comm m1 m2]
    exact mul_pow_add_mem hden h2 m1
  | mul x y _ _ hx hy =>
    obtain ⟨m1, h1⟩ := hx
    obtain ⟨m2, h2⟩ := hy
    refine ⟨m1 + m2, ?_⟩
    have e : x * y * denominatorInChart c σZ s j ^ (m1 + m2) =
        (x * denominatorInChart c σZ s j ^ m1) * (y * denominatorInChart c σZ s j ^ m2) := by
      rw [pow_add]
      ring
    rw [e]
    exact mul_mem h1 h2

end

end Desingularization.FunctorialResolution.AdicRegularityDescent.ChartDescent
