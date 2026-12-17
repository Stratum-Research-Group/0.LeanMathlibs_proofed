import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ResidueMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.QuotientByFaceBasis
import Desingularization.AlgebraicIndependence.RegularLocalRingQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations

theorem exponent_eq_zero_of_prod_pow_eq_unit_mul {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    (hP : ∀ i, (Ideal.span ({x i} : Set R)).IsPrime)
    (hdiv : ∀ i j, i ≠ j → x j ∉ Ideal.span ({x i} : Set R)) (a b : Fin n → ℕ) (hab : ∀ i, a i = 0 ∨ b i = 0)
    (u : R) (hu : IsUnit u) (h : ∏ i, x i ^ a i = u * ∏ i, x i ^ b i) : a = 0 := by
  classical
  by_contra ha
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hne
    exact ha (funext fun j => by by_contra h; exact hne ⟨j, h⟩)
  have hbi : b i = 0 := (hab i).resolve_left hi
  have := hP i
  have hxi : x i ∈ Ideal.span ({x i} : Set R) := Ideal.subset_span (Set.mem_singleton _)
  have hA : ∏ j, x j ^ a j ∈ Ideal.span ({x i} : Set R) := by
    rw [Ideal.IsPrime.prod_mem_iff]
    exact ⟨i, Finset.mem_univ _, Ideal.pow_mem_of_mem _ hxi _ (Nat.pos_of_ne_zero hi)⟩
  rw [h] at hA
  have hB : ∏ j, x j ^ b j ∈ Ideal.span ({x i} : Set R) := by
    rcases (hP i).mem_or_mem hA with hu' | hB
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ hu' hu) (hP i).ne_top
    · exact hB
  rw [Ideal.IsPrime.prod_mem_iff] at hB
  obtain ⟨j, -, hj⟩ := hB
  by_cases hbj : b j = 0
  · rw [hbj, pow_zero] at hj
    exact (hP i).ne_top ((Ideal.eq_top_iff_one _).2 hj)
  · have hxj := (hP i).mem_of_pow_mem _ hj
    by_cases hij : i = j
    · exact hbj (hij ▸ hbi)
    · exact hdiv i j hij hxj

variable {Λ : Type u} [CommRing Λ] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ}

noncomputable def localizedMonomial (𝔭 : Ideal (ToricPolynomialRing Λ Q c)) [𝔭.IsPrime] (q : Fin r → ℤ) : Localization.AtPrime 𝔭 := by
  classical
  exact if hq : q ∈ Q then algebraMap _ _ (toricMonomial Λ Q c ⟨q, hq⟩) else 0

variable {𝔭 : Ideal (ToricPolynomialRing Λ Q c)} [𝔭.IsPrime]

theorem localizedMonomial_eq_algebraMap {q : Fin r → ℤ} (hq : q ∈ Q) : localizedMonomial 𝔭 q = algebraMap _ _ (toricMonomial Λ Q c ⟨q, hq⟩) := by
  classical
  unfold localizedMonomial
  rw [dif_pos hq]

theorem localizedMonomial_add {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) : localizedMonomial 𝔭 (a + b) = localizedMonomial 𝔭 a * localizedMonomial 𝔭 b := by
  rw [localizedMonomial_eq_algebraMap ha, localizedMonomial_eq_algebraMap hb, localizedMonomial_eq_algebraMap (Q.add_mem ha hb)]
  have e : (⟨a + b, Q.add_mem ha hb⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [e, toricMonomial_add, map_mul]

theorem localizedMonomial_zero : localizedMonomial 𝔭 (0 : Fin r → ℤ) = 1 := by
  rw [localizedMonomial_eq_algebraMap Q.zero_mem]
  have e : (⟨0, Q.zero_mem⟩ : Q) = 0 := rfl
  rw [e, toricMonomial_zero, map_one]

theorem localizedMonomial_nsmul {a : Fin r → ℤ} (ha : a ∈ Q) (n : ℕ) : localizedMonomial 𝔭 (n • a) = localizedMonomial 𝔭 a ^ n := by
  induction n with
  | zero => rw [zero_smul, localizedMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, localizedMonomial_add (Q.nsmul_mem ha n) ha, ih, pow_succ]

theorem localizedMonomial_add_sum {n : ℕ} (t : Fin n → Fin r → ℤ) (ht : ∀ i, t i ∈ Q) (Y : Fin r → ℤ) (hY : Y ∈ Q)
    (e : Fin n → ℕ) (s : Finset (Fin n)) :
    Y + ∑ i ∈ s, e i • t i ∈ Q ∧ localizedMonomial 𝔭 (Y + ∑ i ∈ s, e i • t i) = localizedMonomial 𝔭 Y * ∏ i ∈ s, localizedMonomial 𝔭 (t i) ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hY
  | @insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have he : Y + (e a • t a + ∑ i ∈ s, e i • t i) = (Y + ∑ i ∈ s, e i • t i) + e a • t a := by abel
    rw [he]
    refine ⟨Q.add_mem h1 (Q.nsmul_mem (ht a) _), ?_⟩
    rw [localizedMonomial_add h1 (Q.nsmul_mem (ht a) _), h2, localizedMonomial_nsmul (ht a)]
    ring

theorem quotientByFaceHasBasisOfRegular (Λ : Type u) [CommRing Λ] : QuotientByFaceFreeness.QuotientByFaceHasBasisOfRegular Λ := by
  classical
  intro r c Q 𝔭 _ hQ hreg
  have hmul : ∀ a ∈ Q, ∀ b ∈ Q, residueMonomial Λ Q c 𝔭 (a + b) = residueMonomial Λ Q c 𝔭 a * residueMonomial Λ Q c 𝔭 b := residueMonomial_add
  obtain ⟨T, ⟨hGenOffFace, hgen⟩, hder⟩ := exists_isGeneratingOffFace_dual_derivations hmul residueMonomial_zero hQ.1
  let eT := T.equivFin
  let t : Fin T.card → Fin r → ℤ := fun i => ((eT.symm i : T) : Fin r → ℤ)
  have htT : ∀ i, t i ∈ T := fun i => (eT.symm i).2
  have htQ : ∀ i, t i ∈ Q := fun i => (hGenOffFace _ (htT i)).1
  have hinj : ∀ i j, t i = t j → i = j := fun i j h => eT.symm.injective (Subtype.ext h)
  have hsumT : ∀ g : (Fin r → ℤ) → (Fin r → ℤ), ∑ i, g (t i) = ∑ u ∈ T, g u := fun g => by
    rw [← Finset.sum_coe_sort T g]
    exact Equiv.sum_comp eT.symm (fun x : T => g x)
  have hnot : ∀ f (hf : f ∈ Q), residueMonomial Λ Q c 𝔭 f ≠ 0 → toricMonomial Λ Q c ⟨f, hf⟩ ∉ 𝔭 :=
    fun f hf h => mt (residueMonomial_eq_zero_iff hf).2 h
  refine ⟨T.card, t, htQ, fun a ha => ?_, fun m f₁ f₂ h₁ h₂ hu₁ hu₂ hsum => ?_⟩
  · obtain ⟨d, f₁, f₂, hf₁, hf₂, hs⟩ := hgen a ha
    refine ⟨fun i => d (t i), f₁, f₂, hf₁.1, hf₂.1, hnot _ _ hf₁.2, hnot _ _ hf₂.2, ?_⟩
    rw [hs]
    congr 1
    exact (hsumT (fun u => d u • u)).symm
  have := hreg
  let x : Fin T.card → Localization.AtPrime 𝔭 := fun i => localizedMonomial 𝔭 (t i)
  have hx : ∀ i, x i = algebraMap _ _ (toricMonomial Λ Q c ⟨t i, htQ i⟩) := fun i => localizedMonomial_eq_algebraMap (htQ i)
  have hxm : ∀ i, x i ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) := fun i => by
    rw [hx, IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭, ← residueMonomial_eq_zero_iff]
    exact (hGenOffFace _ (htT i)).2
  have hΦ : ∀ j, ∃ Φ : Localization.AtPrime 𝔭 →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)),
      (∀ y ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ 2, Φ y = 0) ∧
      Φ (x j) = TrivSqZeroExt.inr 1 ∧ ∀ i, i ≠ j → Φ (x i) = 0 := by
    intro j
    obtain ⟨δ, hδ, hδt, hδu⟩ := hder (t j) (htT j)
    obtain ⟨Φ, hΦ2, hΦq⟩ := exists_ringHom_dualNumber_of_derivation δ hδ
    refine ⟨Φ, hΦ2, ?_, fun i hij => ?_⟩
    · rw [hx, hΦq, hδt, (hGenOffFace _ (htT j)).2, TrivSqZeroExt.inl_zero, zero_add]
    · rw [hx, hΦq, hδu _ (htT i) (fun h => hij (hinj _ _ h)), (hGenOffFace _ (htT i)).2, TrivSqZeroExt.inl_zero,
        TrivSqZeroExt.inr_zero, add_zero]
  have hinr : (TrivSqZeroExt.inr 1 : DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))) ≠ 0 := by
    intro h
    have h2 := congrArg TrivSqZeroExt.snd h
    rw [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero] at h2
    exact one_ne_zero h2
  have hxsq : ∀ i, x i ∉ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ 2 := fun i hi => by
    obtain ⟨Φ, hΦ2, hΦi, -⟩ := hΦ i
    exact hinr (by rw [← hΦi]; exact hΦ2 _ hi)
  have hdiv : ∀ i j, i ≠ j → x j ∉ Ideal.span ({x i} : Set (Localization.AtPrime 𝔭)) := by
    intro i j hij hmem
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
    obtain ⟨Φ, -, hΦj, hΦi⟩ := hΦ j
    apply hinr
    rw [← hΦj, ← hy, map_mul, hΦi i hij, mul_zero]
  have hP : ∀ i, (Ideal.span ({x i} : Set (Localization.AtPrime 𝔭))).IsPrime := fun i => by
    have := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isRegularLocalRing_quotient_span_singleton (hxm i) (hxsq i)
    have := Desingularization.LocalCoordinates.RegularAndNormalCrossings.RegularLocalRing.isDomain
      (Localization.AtPrime 𝔭 ⧸ Ideal.span ({x i} : Set (Localization.AtPrime 𝔭)))
    exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance
  let a : Fin T.card → ℕ := fun i => (m i).toNat
  let b : Fin T.card → ℕ := fun i => (-m i).toNat
  have hab : ∀ i, a i = 0 ∨ b i = 0 := fun i => by
    rcases le_total 0 (m i) with h | h
    · right; show (-m i).toNat = 0; omega
    · left; show (m i).toNat = 0; omega
  have hmab : ∀ i, m i = (a i : ℤ) - (b i : ℤ) := fun i => by
    show m i = ((m i).toNat : ℤ) - ((-m i).toNat : ℤ); omega
  have h3 : ∑ i, m i • t i = ∑ i, a i • t i - ∑ i, b i • t i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmab i, sub_smul, natCast_zsmul, natCast_zsmul]
  rw [h3] at hsum
  have hlin : f₂ + ∑ i, a i • t i = f₁ + ∑ i, b i • t i := by
    calc f₂ + ∑ i, a i • t i = f₂ + (∑ i, a i • t i - ∑ i, b i • t i) + ∑ i, b i • t i := by abel
      _ = f₂ + (f₁ - f₂) + ∑ i, b i • t i := by rw [hsum]
      _ = f₁ + ∑ i, b i • t i := by abel
  have hA := localizedMonomial_add_sum (𝔭 := 𝔭) t htQ f₂ h₂ a Finset.univ
  have hB := localizedMonomial_add_sum (𝔭 := 𝔭) t htQ f₁ h₁ b Finset.univ
  rw [hlin] at hA
  have hrel : localizedMonomial 𝔭 f₂ * ∏ i, x i ^ a i = localizedMonomial 𝔭 f₁ * ∏ i, x i ^ b i := hA.2.symm.trans hB.2
  have hU : ∀ f (hf : f ∈ Q), toricMonomial Λ Q c ⟨f, hf⟩ ∉ 𝔭 → IsUnit (localizedMonomial 𝔭 f) := fun f hf h => by
    rw [localizedMonomial_eq_algebraMap hf]
    exact IsLocalization.map_units (Localization.AtPrime 𝔭) (⟨_, h⟩ : 𝔭.primeCompl)
  have hU₁ := hU f₁ h₁ hu₁
  have hU₂ := hU f₂ h₂ hu₂
  have ha0 : a = 0 := exponent_eq_zero_of_prod_pow_eq_unit_mul x hP hdiv a b hab (↑hU₂.unit⁻¹ * localizedMonomial 𝔭 f₁) ((Units.isUnit _).mul hU₁)
    (hU₂.mul_left_cancel (by rw [hrel, ← mul_assoc, ← mul_assoc, hU₂.mul_val_inv, one_mul]))
  have hb0 : b = 0 := exponent_eq_zero_of_prod_pow_eq_unit_mul x hP hdiv b a (fun i => (hab i).symm) (↑hU₁.unit⁻¹ * localizedMonomial 𝔭 f₂)
    ((Units.isUnit _).mul hU₂)
    (hU₁.mul_left_cancel (by rw [← hrel, ← mul_assoc, ← mul_assoc, hU₁.mul_val_inv, one_mul]))
  funext i
  rw [hmab i, show a i = 0 from congrFun ha0 i, show b i = 0 from congrFun hb0 i]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations
