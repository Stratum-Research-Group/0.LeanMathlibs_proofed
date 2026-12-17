import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LexLeadingExponent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LogRegularWeightFiltration
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ExposedFaces
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LogRegularNormality
universe u
open IsLocalRing AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded

section
variable {O : Type u} [CommRing O] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  (χ : Multiplicative Q →* O) (lam : Q →+ ℕ)

theorem reesToAssociatedGraded_reesMonomial_congr {k k' : ℕ} {y y' : O} (hy : y ∈ (weightFiltration χ lam).F k) (hy' : y' ∈ (weightFiltration χ lam).F k')
    (hk : k = k') (he : y = y') : reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) = reesToAssociatedGraded χ lam (reesMonomial χ lam k' y' hy') := by
  subst hk he; rfl

theorem reesToAssociatedGraded_reesMonomial_sub {k : ℕ} {y y' : O} (hy : y ∈ (weightFiltration χ lam).F k) (hy' : y' ∈ (weightFiltration χ lam).F k) :
    reesToAssociatedGraded χ lam (reesMonomial χ lam k (y - y') (sub_mem hy hy')) =
      reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) - reesToAssociatedGraded χ lam (reesMonomial χ lam k y' hy') := by
  rw [← (reesToAssociatedGraded χ lam).map_sub]; congr 1; apply Subtype.ext; simp [reesMonomial, sub_mul]

theorem pow_mem_weightFiltration {k : ℕ} {y : O} (hy : y ∈ (weightFiltration χ lam).F k) (n : ℕ) : y ^ n ∈ (weightFiltration χ lam).F (n * k) := by
  induction n with
  | zero => rw [zero_mul, (weightFiltration χ lam).zero]; trivial
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (weightFiltration χ lam).mul _ _ (Ideal.mul_mem_mul ih hy)

theorem reesToAssociatedGraded_reesMonomial_pow {k : ℕ} {y : O} (hy : y ∈ (weightFiltration χ lam).F k) (n : ℕ) :
    reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) ^ n = reesToAssociatedGraded χ lam (reesMonomial χ lam (n * k) (y ^ n) (pow_mem_weightFiltration χ lam hy n)) := by
  induction n with
  | zero =>
    rw [pow_zero, ← map_one (reesToAssociatedGraded χ lam)]; congr 1; apply Subtype.ext; simp [reesMonomial]
  | succ n ih =>
    rw [pow_succ, ih, reesToAssociatedGraded_reesMonomial_mul]
    exact reesToAssociatedGraded_reesMonomial_congr χ lam _ _ (by ring) (by ring)

theorem exists_homogeneous_monoidAlgebraToAssociatedGraded_eq (N : ℕ) (x : O) (hx : x ∈ (weightFiltration χ lam).F N) :
    ∃ A : AddMonoidAlgebra (O ⧸ (weightFiltration χ lam).F 1) Q, (∀ q ∈ A.coeff.support, lam q = N) ∧
      monoidAlgebraToAssociatedGraded χ lam A = reesToAssociatedGraded χ lam (reesMonomial χ lam N x hx) := by
  classical
  refine Submodule.span_induction (p := fun x hx => ∃ A : AddMonoidAlgebra (O ⧸ (weightFiltration χ lam).F 1) Q,
    (∀ q ∈ A.coeff.support, lam q = N) ∧ monoidAlgebraToAssociatedGraded χ lam A = reesToAssociatedGraded χ lam (reesMonomial χ lam N x hx)) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨q, hq, rfl⟩
    by_cases heq : lam q = N
    · refine ⟨single q 1, fun q' hq' => ?_, ?_⟩
      · rw [coeff_single] at hq'
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hq')]; exact heq
      · rw [← map_one (Ideal.Quotient.mk ((weightFiltration χ lam).F 1)), monoidAlgebraToAssociatedGraded_single, map_one, one_mul]
        exact reesToAssociatedGraded_reesMonomial_congr χ lam _ _ heq rfl
    · refine ⟨0, by simp, ?_⟩
      rw [map_zero, reesMonomial_eq_mul_invT_pow χ lam q hq, map_mul, map_pow, reesToAssociatedGraded_invT, zero_pow (by omega), mul_zero]
  · refine ⟨0, by simp, ?_⟩
    rw [map_zero, ← map_zero (reesToAssociatedGraded χ lam)]; congr 1; apply Subtype.ext; simp [reesMonomial]
  · rintro x y hx hy ⟨A, hA, hA'⟩ ⟨B, hB, hB'⟩
    refine ⟨A + B, fun q hq => ?_, ?_⟩
    · rw [coeff_add] at hq
      rcases Finset.mem_union.1 (Finsupp.support_add hq) with h | h
      exacts [hA q h, hB q h]
    · rw [RingHom.map_add, hA', hB', ← RingHom.map_add]; congr 1; apply Subtype.ext; simp [reesMonomial, add_mul]
  · rintro c x hx ⟨A, hA, hA'⟩
    refine ⟨single 0 (Ideal.Quotient.mk _ c) * A, fun q hq => ?_, ?_⟩
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (support_coeff_single_mul_subset A _ 0 hq)
      rw [zero_add]; exact hA q' hq'
    · rw [map_mul, hA', monoidAlgebraToAssociatedGraded_single, ← map_mul]; congr 1; apply Subtype.ext
      simp [reesMonomial, mul_assoc]

theorem exists_reesToAssociatedGraded_eq_sum_single (k : ℕ) (f : Q → O ⧸ (weightFiltration χ lam).F 1) : ∀ s : Finset Q, (∀ q ∈ s, lam q = k) →
    ∃ c, ∃ hc : c ∈ (weightFiltration χ lam).F k,
      monoidAlgebraToAssociatedGraded χ lam (∑ q ∈ s, single q (f q)) = reesToAssociatedGraded χ lam (reesMonomial χ lam k c hc) := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨0, zero_mem _, ?_⟩
    rw [Finset.sum_empty, map_zero, ← map_zero (reesToAssociatedGraded χ lam)]; congr 1; apply Subtype.ext; simp [reesMonomial]
  | insert q s hqs ih =>
    intro hs
    obtain ⟨c, hc, hc'⟩ := ih (fun q' hq' => hs q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨c0, hc0⟩ := Ideal.Quotient.mk_surjective (f q)
    have hq := hs q (Finset.mem_insert_self q s)
    have hmem : χ (Multiplicative.ofAdd q) * c0 ∈ (weightFiltration χ lam).F k := by
      have := apply_ofAdd_mem_weightIdeal χ lam q
      rw [hq] at this
      exact Ideal.mul_mem_right _ _ this
    refine ⟨χ (Multiplicative.ofAdd q) * c0 + c, add_mem hmem hc, ?_⟩
    rw [Finset.sum_insert hqs, RingHom.map_add, hc', ← hc0, monoidAlgebraToAssociatedGraded_single, ← RingHom.map_add]
    congr 1; apply Subtype.ext
    simp only [reesMonomial, hq, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      LaurentPolynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, map_add, map_mul]
    ring

theorem exists_reesToAssociatedGraded_eq_of_homogeneous (k : ℕ) (F : AddMonoidAlgebra (O ⧸ (weightFiltration χ lam).F 1) Q)
    (hF : ∀ q ∈ F.coeff.support, lam q = k) :
    ∃ c, ∃ hc : c ∈ (weightFiltration χ lam).F k, monoidAlgebraToAssociatedGraded χ lam F = reesToAssociatedGraded χ lam (reesMonomial χ lam k c hc) := by
  classical
  have hFe : F = ∑ q ∈ F.coeff.support, single q (F.coeff q) := by
    rw [← coeff_inj]; ext q
    simp only [coeff_sum, coeff_single, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (Finsupp.notMem_support_iff.1 h)
  obtain ⟨c, hc, hc'⟩ := exists_reesToAssociatedGraded_eq_sum_single χ lam k F.coeff F.coeff.support hF
  exact ⟨c, hc, by rw [hFe]; exact hc'⟩

end

section
variable {O : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  (χ : Multiplicative Q →* O) (lam : Q →+ ℕ)

theorem isCompletelyIntegrallyClosedDvd_of_bijective [IsDomain O] (hQ : Q.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q)
    (hlam0 : ∀ q, lam q = 0 → q = 0) (hχ : ∀ q : Q, q ≠ 0 → χ (Multiplicative.ofAdd q) ∈ maximalIdeal O)
    (hbij : Function.Bijective (monoidAlgebraToAssociatedGraded χ lam)) [IsDomain (O ⧸ (weightFiltration χ lam).F 1)]
    (hdivb : IsCompletelyIntegrallyClosedDvd (O ⧸ (weightFiltration χ lam).F 1)) : IsCompletelyIntegrallyClosedDvd O := by
  classical
  have hF1 := weightFiltration_ideal_one_le_maximalIdeal χ lam hlam0 hχ
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).2 hQ
  haveI := isDomain_addMonoidAlgebra (Q := Q) (O ⧸ (weightFiltration χ lam).F 1)
  intro a b d hb hd h
  have hnz : ∀ {k : ℕ} {y : O} (hy : y ∈ (weightFiltration χ lam).F k), y ∉ (weightFiltration χ lam).F (k + 1) →
      reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) ≠ 0 := fun hy hy' h0 => hy' ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam _ _ hy).1 h0)
  have hpre : ∀ {k : ℕ} {y : O} (hy : y ∈ (weightFiltration χ lam).F k), y ∉ (weightFiltration χ lam).F (k + 1) →
      ∀ A, monoidAlgebraToAssociatedGraded χ lam A = reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) → A ≠ 0 := by
    rintro k y hy hy' A hA rfl
    rw [map_zero] at hA; exact hnz hy hy' hA.symm
  have hsym : ∀ {k k' : ℕ} {y : O} (hy : y ∈ (weightFiltration χ lam).F k) (hy' : y ∈ (weightFiltration χ lam).F k'),
      y ∉ (weightFiltration χ lam).F (k + 1) → y ∉ (weightFiltration χ lam).F (k' + 1) →
      reesToAssociatedGraded χ lam (reesMonomial χ lam k y hy) = reesToAssociatedGraded χ lam (reesMonomial χ lam k' y hy') := by
    intro k k' y hy hy' h1 h2
    refine reesToAssociatedGraded_reesMonomial_congr χ lam _ _ ?_ rfl
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h1 ((weightFiltration χ lam).anti (by omega) hy')
    · exact h2 ((weightFiltration χ lam).anti (by omega) hy)
  have step : ∀ (N : ℕ) (x : O) (hx : x ∈ (weightFiltration χ lam).F N), (∀ n : ℕ, b ^ n ∣ d * x ^ n) →
      ∃ c, x - b * c ∈ (weightFiltration χ lam).F (N + 1) := by
    intro N x hx hxd
    by_cases hx1 : x ∈ (weightFiltration χ lam).F (N + 1)
    · exact ⟨0, by simpa using hx1⟩
    obtain ⟨s, hbs, hbs'⟩ := exists_mem_weightFiltration_notMem_succ χ lam hF1 b hb
    obtain ⟨t, hdt, hdt'⟩ := exists_mem_weightFiltration_notMem_succ χ lam hF1 d hd
    obtain ⟨A, hA, hAe⟩ := exists_homogeneous_monoidAlgebraToAssociatedGraded_eq χ lam N x hx
    obtain ⟨B, hB, hBe⟩ := exists_homogeneous_monoidAlgebraToAssociatedGraded_eq χ lam s b hbs
    obtain ⟨D, -, hDe⟩ := exists_homogeneous_monoidAlgebraToAssociatedGraded_eq χ lam t d hdt
    have hA0 := hpre hx hx1 A hAe
    have hB0 := hpre hbs hbs' B hBe
    have hD0 := hpre hdt hdt' D hDe
    have hx0 : x ≠ 0 := fun h0 => hx1 (h0 ▸ zero_mem _)
    have hdvG : ∀ n : ℕ, B ^ n ∣ D * A ^ n := by
      intro n
      obtain ⟨g, hg⟩ := hxd n
      have hg0 : g ≠ 0 := by
        rintro rfl; rw [mul_zero] at hg; exact mul_ne_zero hd (pow_ne_zero _ hx0) hg
      obtain ⟨u, hgu, hgu'⟩ := exists_mem_weightFiltration_notMem_succ χ lam hF1 g hg0
      obtain ⟨G, -, hGe⟩ := exists_homogeneous_monoidAlgebraToAssociatedGraded_eq χ lam u g hgu
      have hm1 : d * x ^ n ∈ (weightFiltration χ lam).F (t + n * N) :=
        (weightFiltration χ lam).mul _ _ (Ideal.mul_mem_mul hdt (pow_mem_weightFiltration χ lam hx n))
      have hm2 : b ^ n * g ∈ (weightFiltration χ lam).F (n * s + u) :=
        (weightFiltration χ lam).mul _ _ (Ideal.mul_mem_mul (pow_mem_weightFiltration χ lam hbs n) hgu)
      have e1 : monoidAlgebraToAssociatedGraded χ lam (D * A ^ n) = reesToAssociatedGraded χ lam (reesMonomial χ lam (t + n * N) (d * x ^ n) hm1) := by
        rw [map_mul, map_pow, hAe, hDe, reesToAssociatedGraded_reesMonomial_pow, reesToAssociatedGraded_reesMonomial_mul]
      have e2 : monoidAlgebraToAssociatedGraded χ lam (B ^ n * G) = reesToAssociatedGraded χ lam (reesMonomial χ lam (n * s + u) (b ^ n * g) hm2) := by
        rw [map_mul, map_pow, hBe, hGe, reesToAssociatedGraded_reesMonomial_pow, reesToAssociatedGraded_reesMonomial_mul]
      have n1 : reesToAssociatedGraded χ lam (reesMonomial χ lam (t + n * N) (d * x ^ n) hm1) ≠ 0 := by
        rw [← e1]; exact (map_ne_zero_iff _ hbij.1).2 (mul_ne_zero hD0 (pow_ne_zero _ hA0))
      have n2 : reesToAssociatedGraded χ lam (reesMonomial χ lam (n * s + u) (b ^ n * g) hm2) ≠ 0 := by
        rw [← e2]
        exact (map_ne_zero_iff _ hbij.1).2 (mul_ne_zero (pow_ne_zero _ hB0) (hpre hgu hgu' G hGe))
      have hm2' : d * x ^ n ∈ (weightFiltration χ lam).F (n * s + u) := hg ▸ hm2
      refine ⟨G, hbij.1 (e1.trans ((hsym hm1 hm2' (fun h' => n1 ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam _ _ _).2 h'))
        (fun h' => n2 ((reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam _ _ _).2 (hg ▸ h')))).trans ?_))⟩
      rw [e2]; exact reesToAssociatedGraded_reesMonomial_congr χ lam _ _ rfl hg
    obtain ⟨F, hF, hAF⟩ := exists_eq_mul_of_forall_pow_dvd_mul_pow hdivb hQ hsat lam hlam0 N s hB hB0 hD0 A hA hdvG
    have hF0 : F ≠ 0 := by rintro rfl; rw [mul_zero] at hAF; exact hA0 hAF
    obtain ⟨q0, hq0⟩ : F.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; exact fun h0 => hF0 (coeff_eq_zero.1 h0)
    have hsN : s ≤ N := by have := hF q0 hq0; omega
    obtain ⟨c, hc, hcF⟩ := exists_reesToAssociatedGraded_eq_of_homogeneous χ lam (N - s) F (fun q hq => by have := hF q hq; omega)
    have hbc : b * c ∈ (weightFiltration χ lam).F N := by
      have := (weightFiltration χ lam).mul _ _ (Ideal.mul_mem_mul hbs hc)
      rwa [show s + (N - s) = N by omega] at this
    refine ⟨c, ?_⟩
    have h1 : reesToAssociatedGraded χ lam (reesMonomial χ lam N (b * c) hbc) = reesToAssociatedGraded χ lam (reesMonomial χ lam N x hx) := by
      rw [← hAe, hAF, map_mul, hBe, hcF, reesToAssociatedGraded_reesMonomial_mul]
      exact reesToAssociatedGraded_reesMonomial_congr χ lam _ _ (by omega) rfl
    exact (reesToAssociatedGraded_reesMonomial_eq_zero_iff χ lam N _ (sub_mem hx hbc)).1 (by rw [reesToAssociatedGraded_reesMonomial_sub χ lam hx hbc, h1, sub_self])
  have approx : ∀ N : ℕ, ∃ c, a - b * c ∈ (weightFiltration χ lam).F N := by
    intro N
    induction N with
    | zero => exact ⟨0, by rw [(weightFiltration χ lam).zero]; trivial⟩
    | succ N ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨c', hc'⟩ := step N (a - b * c) hc (fun n => pow_dvd_mul_sub_mul_pow h c n)
      exact ⟨c + c', by rw [mul_add, ← sub_sub]; exact hc'⟩
  by_cases hbu : IsUnit b
  · exact hbu.dvd
  set I := Ideal.span ({b} : Set O) with hIdef
  have hIm : I ≤ maximalIdeal O := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact (mem_maximalIdeal b).2 hbu
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal O).ne_top hIm
  have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (O ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have mk_mem : ∀ y ∈ maximalIdeal O, Ideal.Quotient.mk I y ∈ maximalIdeal (O ⧸ I) := by
    intro y hy
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hw
    have h4 : y * w' ∈ maximalIdeal O := Ideal.mul_mem_right _ _ hy
    have := sub_mem h4 (hIm hw)
    simp only [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 this)
  set χ' : Multiplicative Q →* O ⧸ I := (Ideal.Quotient.mk I).toMonoidHom.comp χ with hχ'
  have hmap : ∀ (N : ℕ) (y : O), y ∈ (weightFiltration χ lam).F N → Ideal.Quotient.mk I y ∈ (weightFiltration χ' lam).F N := by
    intro N y hy
    have hle : (weightFiltration χ lam).F N ≤ ((weightFiltration χ' lam).F N).comap (Ideal.Quotient.mk I) := by
      change weightIdeal χ lam N ≤ (weightIdeal χ' lam N).comap _
      rw [weightIdeal, Ideal.span_le]
      rintro _ ⟨q, hq, rfl⟩
      exact Ideal.subset_span ⟨q, hq, rfl⟩
    exact hle hy
  have ha0 : Ideal.Quotient.mk I a = 0 := by
    refine eq_zero_of_forall_mem_weightFiltration χ' lam (weightFiltration_ideal_one_le_maximalIdeal χ' lam hlam0 (fun q hq => mk_mem _ (hχ q hq))) _ (fun N => ?_)
    obtain ⟨c, hc⟩ := approx N
    have := hmap N _ hc
    rwa [map_sub, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self b), zero_mul,
      sub_zero] at this
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ha0)

end

end LogRegularNormality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
