import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FrobeniusDeterminantCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormBoundedByOne
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ResidueCharacteristic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.FieldsOfGivenCharacteristic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing

open IsLocalRing MvPolynomial NNReal

variable {N c : ℕ}

theorem exists_relation_mem_sq_of_not_indepAt (F : Fin c → IntMvPolynomial N) (z : Ideal (IntMvPolynomial N)) [z.IsPrime] (hF : ∀ j, F j ∈ z)
    (hn : ¬ IsCotangentLinearIndependent F z) : ∃ a : Fin c → IntMvPolynomial N, (∃ j, a j ∉ z) ∧ ∑ j, a j * F j ∈ z ^ 2 := by
  classical
  set B := Localization.AtPrime z
  have hr : ∀ j, algebraMap _ B (F j) ∈ maximalIdeal B := fun j =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr (hF j)
  have hn' : ¬ LinearIndependent (ResidueField B)
      (fun j => (maximalIdeal B).toCotangent ⟨_, hr j⟩) := fun h => hn ⟨hr, h⟩
  rw [Fintype.not_linearIndependent_iff] at hn'
  obtain ⟨g, hg, i0, hi0⟩ := hn'
  choose b hb using fun j => IsLocalRing.residue_surjective (R := B) (g j)
  obtain ⟨⟨s, hs⟩, hint⟩ := IsLocalization.exist_integer_multiples z.primeCompl Finset.univ b
  choose a ha using fun j => hint j (Finset.mem_univ j)
  let y : maximalIdeal B := ∑ j, b j • (⟨_, hr j⟩ : maximalIdeal B)
  have hy0 : (maximalIdeal B).toCotangent y = 0 := by
    rw [← hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, ← hb j, ← ResidueField.algebraMap_eq, algebraMap_smul]
  rw [Ideal.toCotangent_eq_zero] at hy0
  have hy : (y : B) = ∑ j, b j * algebraMap _ B (F j) := by
    simp [y, smul_eq_mul]
  have hsum : algebraMap _ B (∑ j, a j * F j) ∈ (z ^ 2).map (algebraMap _ B) := by
    rw [Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    have : algebraMap _ B (∑ j, a j * F j) = algebraMap _ B s * (y : B) := by
      rw [hy, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ha j, Algebra.smul_def, mul_assoc]
    rw [this]; exact Ideal.mul_mem_left _ _ hy0
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff z.primeCompl] at hsum
  obtain ⟨t, ht, htz⟩ := hsum
  refine ⟨fun j => t * a j, ⟨i0, ?_⟩, ?_⟩
  · intro hmem
    have hai : a i0 ∈ z := ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left ht)
    have h2 : algebraMap _ B (a i0) ∈ maximalIdeal B :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff B z _).mpr hai
    rw [ha i0, Algebra.smul_def] at h2
    have h3 := (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units B (⟨s, hs⟩ : z.primeCompl))).mp h2
    apply hi0
    rw [← hb i0, IsLocalRing.residue_eq_zero_iff]; exact h3
  · simpa [Finset.mul_sum, mul_assoc] using htz

section

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [CharP O p] [PerfectRing O p]

theorem det_pDerivationJacobianMinor_mem (V : PerfectCompleteValuation p O) (hAC : MonicPolynomialsHaveRoots V) (hF1 : SeminormEqEvalZMod V) (F G lam : Fin c → IntMvPolynomial N)
    (u z : Ideal (IntMvPolynomial N)) [u.IsPrime] [z.IsPrime] (hFu : ∀ k, F k ∈ u) (huz : u ≤ z)
    (hpu : (p : IntMvPolynomial N) ∉ u) (hpz : (p : IntMvPolynomial N) ∈ z)
    (hG : ∀ k, (p : IntMvPolynomial N) * G k = expand p (F k) - F k ^ p) (j0 : Fin c) (hj0 : lam j0 ∉ u)
    (hrel : ∑ k, lam k * F k ∈ u ^ 2) (e : Fin c ↪ Fin (N + 1)) :
    Matrix.det (Matrix.of fun l k => Fin.cases (G l) (fun i => pderiv i (F l) ^ p) (e k)) ∈ z := by
  classical
  have := SchwarzLemmaLinearPart.isDomain V
  obtain ⟨w, hw, hw1, hw0, hwlt⟩ := exists_le_one_eq_zero_iff_lt_one_iff_of_le u z huz (p : IntMvPolynomial N) hpz hpu
  have hft : @Algebra.FiniteType ℤ (IntMvPolynomial N) _ _ (Ring.toIntAlgebra (IntMvPolynomial N)) := by
    have h : Ring.toIntAlgebra (IntMvPolynomial N) = (inferInstance : Algebra ℤ (MvPolynomial (Fin N) ℤ)) :=
      Subsingleton.elim _ _
    rw [h]; infer_instance
  obtain ⟨ξ, η, hξ, hη⟩ := ChartDistanceProperties.existsPointOfSeminorm V hAC hF1 (IntMvPolynomial N) w hw hw1 ((hwlt _).2 hpz)
  obtain ⟨-, hmul, hadd, -, hzero, hle1, hcong, -, -, -, hp1⟩ := ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have hξ0 : ξ ≠ 0 := SchwarzLemmaLinearPart.ne_zero_of_isDistinguished V hξ
  have hso := ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hAC ξ hξ
  choose τ hτ using fun i : Fin N => hso (Function.surjInv Ideal.Quotient.mk_surjective (η (X i)))
  set j : IntMvPolynomial N →+* WittVector p O :=
    eval₂Hom (Int.castRingHom (WittVector p O)) (fun i => WittVector.teichmuller p (τ i)) with hjdef
  have hjη : ∀ x, Ideal.Quotient.mk (Ideal.span {ξ}) (j x) = η x := by
    have h : (Ideal.Quotient.mk (Ideal.span {ξ})).comp j = η := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have hr : (C r : IntMvPolynomial N) = (r : IntMvPolynomial N) := by simp
        simp only [hr, map_intCast]
      · intro i
        simp only [RingHom.comp_apply, hjdef, coe_eval₂Hom, eval₂_X]
        rw [← Function.surjInv_eq Ideal.Quotient.mk_surjective (η (X i))]
        exact (Ideal.Quotient.eq.2 (hτ i)).symm
    intro x; exact RingHom.congr_fun h x
  have hjexp : ∀ f, j (expand p f) = WittVector.frobenius (j f) := by
    have h : j.comp (expand p (R := ℤ) (σ := Fin N)).toRingHom = WittVector.frobenius.comp j := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have hr : (C r : IntMvPolynomial N) = (r : IntMvPolynomial N) := by simp
        simp only [AlgHom.toRingHom_eq_coe, hr, map_intCast]
      · intro i
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, expand_X, map_pow,
          hjdef, coe_eval₂Hom, eval₂_X, WittVector.frobenius_eq_map_frobenius, WittVector.map_teichmuller,
          frobenius_def]
    intro f; exact RingHom.congr_fun h f
  have hwj : ∀ x, w x = untiltNorm V ξ (j x) := by
    intro x
    rw [← hη x, ← hjη x]
    simp only [untiltRingNorm]
    exact hcong _ _ (Ideal.Quotient.eq.1 (Function.surjInv_eq Ideal.Quotient.mk_surjective _))
  have hspan : ∀ x, j x ∈ Ideal.span {ξ} ↔ x ∈ u := fun x => by rw [← hzero, ← hwj, hw0]
  have hprime : (Ideal.span {ξ} : Ideal (WittVector p O)).IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : WittVector p O) ∈ Ideal.span {ξ} := h ▸ Submodule.mem_top
      have h2 := (hspan 1).1 (by rw [map_one]; exact h1)
      exact (Ideal.IsPrime.ne_top ‹u.IsPrime›) ((Ideal.eq_top_iff_one u).2 h2)
    · rw [← hzero, hmul, mul_eq_zero] at hxy
      rcases hxy with h | h
      · exact Or.inl ((hzero x).1 h)
      · exact Or.inr ((hzero y).1 h)
  have hFj : ∀ k, j (F k) ∈ Ideal.span {ξ} := fun k => (hspan _).2 (hFu k)
  choose a ha using fun k => Ideal.mem_span_singleton'.1 (hFj k)
  obtain ⟨r1, r2⟩ := sum_mul_mem_span_of_sum_mul_mem_sq j ξ hξ0 u (fun x hx => (hspan x).2 hx) F lam a (fun k => (ha k).symm) hrel
  let vv : Fin c → Fin (N + 1) → WittVector p O :=
    fun k => Fin.cases (a k) (fun i => j (pderiv i (F k)))
  have hdetv : Matrix.det (Matrix.of fun l k => vv l (e k)) ∈ Ideal.span {ξ} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    have hμ : (fun k => Ideal.Quotient.mk (Ideal.span {ξ}) (j (lam k))) ≠ 0 := by
      intro h
      have h1 := congrFun h j0
      rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hspan] at h1
      exact hj0 h1
    have hW : ∀ m, ∑ l, Ideal.Quotient.mk (Ideal.span {ξ}) (j (lam l)) *
        Ideal.Quotient.mk (Ideal.span {ξ}) (vv l m) = 0 := by
      intro m
      simp only [← map_mul, ← map_sum]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Fin.cases ?_ (fun i => ?_) m
      · simpa [vv] using r1
      · simpa [vv] using r2 i
    exact det_submatrix_eq_zero_of_sum_mul_rows_eq_zero _ hμ (fun l m => Ideal.Quotient.mk _ (vv l m)) hW e
  obtain ⟨d, hd⟩ := exists_frobenius_eq_pow_add_mul ξ
  let I : Ideal (WittVector p O) := Ideal.span {(p : WittVector p O), ξ}
  have hξI : Ideal.span {ξ} ≤ I := Ideal.span_mono (by simp)
  have hpspan : Ideal.span {(p : WittVector p O)} ≤ I := Ideal.span_mono (by simp)
  have hent : ∀ l (m : Fin (N + 1)), j (Fin.cases (G l) (fun i => pderiv i (F l) ^ p) m) -
      (Fin.cases d (fun _ => 1) m : WittVector p O) * vv l m ^ p ∈ I := by
    intro l m
    refine Fin.cases ?_ (fun i => ?_) m
    · simp only [Fin.cases_zero, vv]
      apply sub_mul_pow_mem_span_pair_of_frobenius_eq ξ (a l) (j (G l)) d hd
      have h1 := congrArg j (hG l)
      rw [map_mul, map_natCast, map_sub, map_pow, hjexp, ← ha l] at h1
      exact h1
    · simp only [Fin.cases_succ, vv, one_mul, map_pow, sub_self]
      exact I.zero_mem
  have hv : Matrix.det (Matrix.of fun l k => vv l (e k) ^ p) ∈ I := by
    have h1 := hpspan (det_map_pow_sub_pow_det_mem_span (fun l k => vv l (e k)))
    have h2 : (Matrix.det (Matrix.of fun l k => vv l (e k))) ^ p ∈ I :=
      Ideal.pow_mem_of_mem _ (hξI hdetv) _ (Fact.out : p.Prime).pos
    simpa using I.add_mem h1 h2
  have hD : j (Matrix.det (Matrix.of fun l k => Fin.cases (G l) (fun i => pderiv i (F l) ^ p) (e k))) ∈
      I := by
    have hmap : j.mapMatrix (Matrix.of fun l k => Fin.cases (G l) (fun i => pderiv i (F l) ^ p) (e k)) =
        Matrix.of fun l k => j (Fin.cases (G l) (fun i => pderiv i (F l) ^ p) (e k)) := by
      ext l k; rfl
    rw [RingHom.map_det, hmap]
    refine det_mem_of_sub_mul_pow_mem p I _ (fun l k => vv l (e k)) (fun k => Fin.cases d (fun _ => 1) (e k))
      (fun l k => ?_) ?_
    · exact hent l (e k)
    · exact hv
  rw [← hwlt, hwj]
  obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.1 hD
  rw [← hxy]
  calc untiltNorm V ξ (x * p + y * ξ) ≤ max (untiltNorm V ξ (x * p)) (untiltNorm V ξ (y * ξ)) := hadd _ _
    _ ≤ untiltNorm V ξ p := by
      rw [hmul, hmul, (hzero ξ).2 (Ideal.mem_span_singleton_self ξ), mul_zero]
      exact max_le (mul_le_of_le_one_left zero_le (hle1 x)) zero_le
    _ < 1 := hp1

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueCharacteristic Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FrobeniusSecondOrderVanishing in
theorem isClosed_singularLocus_of_jacobianCriterion_charZero (h0 : CotangentIndependentIffJacobianMinorCharZero) : PDerivationMinorsVanishOfSpecialization := by
  intro p _ N c F G u z _ _ hFu huz hpu hpz hG hJ
  rintro ⟨e, he⟩
  have hnI : ¬ IsCotangentLinearIndependent F u := fun hI =>
    hJ ((h0 N c F u hFu (intCast_notMem_of_le_of_natCast_mem huz hpu hpz)).1 hI)
  obtain ⟨lam, ⟨j0, hj0⟩, hrel⟩ := exists_relation_mem_sq_of_not_indepAt F u hFu hnI
  obtain ⟨O, _, _, _, V, hAC, hF1, -⟩ := existsAlgClosedPerfectUncountable p
  exact he (det_pDerivationJacobianMinor_mem V hAC hF1 F G lam u z hFu huz hpu hpz hG j0 hj0 hrel e)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
