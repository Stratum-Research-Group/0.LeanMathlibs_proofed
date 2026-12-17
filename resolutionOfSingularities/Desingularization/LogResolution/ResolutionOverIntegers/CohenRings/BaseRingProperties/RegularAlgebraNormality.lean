import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularLocalizationPolynomial
import Desingularization.LogResolution.FunctionFieldModels.RegularIsNormal
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.RegularAlgebraLocalization
open IsLocalRing TensorProduct Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
open scoped nonZeroDivisors
universe u

theorem isRegularLocalRing_quotient_of_fiber {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime]
    (Q : Ideal (B ⊗[A] P.ResidueField)) [Q.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime Q)) :
    IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap B (B ⊗[A] P.ResidueField))) ⧸
      P.map ((algebraMap B (Localization.AtPrime (Q.comap (algebraMap B (B ⊗[A] P.ResidueField))))).comp (algebraMap A B))) := by
  let Q' := Q.comap (algebraMap B (B ⊗[A] P.ResidueField))
  have hQ' : Q'.comap (algebraMap A B) = P := FiberLocalization.comap_comap_algebraMap_eq P Q
  let φ := FiberLocalization.tensorResidueFieldToLocalizationQuotient P Q' hQ'
  letI : Algebra (B ⊗[A] P.ResidueField) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := φ.toRingHom.toAlgebra
  have hker : ∀ z ∈ P.map (algebraMap A B), algebraMap B (B ⊗[A] P.ResidueField) z = 0 := by
    intro z hz
    have hle : P.map (algebraMap A B) ≤ RingHom.ker (algebraMap B (B ⊗[A] P.ResidueField)) :=
      Ideal.map_le_iff_le_comap.2 (fun p hp => by
        rw [Ideal.mem_comap, RingHom.mem_ker, ← IsScalarTower.algebraMap_apply]
        exact FiberLocalization.algebraMap_eq_zero_of_mem P hp)
    exact RingHom.mem_ker.1 (hle hz)
  have : IsLocalization Q.primeCompl (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨f, hf⟩
      obtain ⟨b, t, ht, hb⟩ := FiberLocalization.exists_mul_algebraMap_eq_algebraMap P f
      have hunit := FiberLocalization.isUnit_algebraMap_of_not_mem (B := B) P ht
      have hbQ : b ∉ Q' := by
        intro hbQ
        have h1 : algebraMap A (B ⊗[A] P.ResidueField) t ∉ Q := fun h' =>
          ‹Q.IsPrime›.ne_top (Ideal.eq_top_of_isUnit_mem _ h' hunit)
        exact ‹Q.IsPrime›.mul_notMem hf h1 (hb ▸ hbQ)
      have hu : IsUnit (φ (algebraMap B (B ⊗[A] P.ResidueField) b)) := by
        rw [FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap]
        exact IsUnit.map _ (IsLocalization.map_units (Localization.AtPrime Q') (⟨b, hbQ⟩ : Q'.primeCompl))
      rw [← hb, map_mul] at hu
      exact isUnit_of_mul_isUnit_left hu
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨b, s⟩, hw⟩ := IsLocalization.surj Q'.primeCompl w
      refine ⟨⟨algebraMap B _ b, ⟨algebraMap B _ (s : B), s.2⟩⟩, ?_⟩
      change Ideal.Quotient.mk _ w * φ (algebraMap B _ (s : B)) = φ (algebraMap B _ b)
      rw [FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, ← map_mul]
      exact congrArg _ hw
    · intro x y hxy
      have h0 : φ (x - y) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 hxy
      obtain ⟨b, t, ht, hb⟩ := FiberLocalization.exists_mul_algebraMap_eq_algebraMap P (x - y)
      have hb0 : Ideal.Quotient.mk (P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))
          (algebraMap B (Localization.AtPrime Q') b) = 0 := by
        rw [← FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap P Q' hQ', ← hb, map_mul, h0, zero_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem, ← Ideal.map_map,
        IsLocalization.mem_map_algebraMap_iff Q'.primeCompl] at hb0
      obtain ⟨⟨⟨x0, hx0⟩, s⟩, hs⟩ := hb0
      rw [← map_mul] at hs
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q'.primeCompl) hs
      have hu : (c : B) * s ∉ Q' := Q'.primeCompl.mul_mem c.2 s.2
      have hub : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s * b) = 0 := by
        apply hker
        have : (c : B) * s * b = c * x0 := by rw [← hc]; ring
        rw [this]
        exact Ideal.mul_mem_left _ _ hx0
      refine ⟨⟨algebraMap B _ ((c : B) * s), hu⟩, ?_⟩
      have key : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) = 0 := by
        have h2 : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) *
            algebraMap A (B ⊗[A] P.ResidueField) t = 0 := by
          rw [mul_assoc, hb, ← map_mul, hub]
        exact (IsUnit.mul_left_eq_zero (FiberLocalization.isUnit_algebraMap_of_not_mem P ht)).1 h2
      rw [mul_sub, sub_eq_zero] at key
      exact key
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))).toRingEquiv

variable {O A : Type u} [CommRing O] [CommRing A] [IsNoetherianRing O] [IsNoetherianRing A] [Algebra O A]

theorem isRegularLocalRing_localization_of_isRegularAlgebra (h : IsRegularAlgebra O A) (Q : Ideal A) [Q.IsPrime]
    (hO : IsRegularLocalRing (Localization.AtPrime (Q.comap (algebraMap O A)))) : IsRegularLocalRing (Localization.AtPrime Q) := by
  have := h.1
  set P := Q.comap (algebraMap O A) with hP
  have hle : P.map ((algebraMap A (Localization.AtPrime Q)).comp (algebraMap O A)) ≤ maximalIdeal _ :=
    Ideal.map_le_iff_le_comap.2 fun a ha => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).2 ha
  have hmx := Ideal.IsMaximal.map_of_surjective_of_ker_le
    (f := Ideal.Quotient.mk (P.map ((algebraMap A (Localization.AtPrime Q)).comp (algebraMap O A)))) Ideal.Quotient.mk_surjective
    (m := maximalIdeal (Localization.AtPrime Q)) (by rwa [Ideal.mk_ker])
  let Q₁ := ((maximalIdeal (Localization.AtPrime Q)).map
    (Ideal.Quotient.mk (P.map ((algebraMap A (Localization.AtPrime Q)).comp (algebraMap O A))))).comap (FiberLocalization.tensorResidueFieldToLocalizationQuotient P Q rfl)
  have e : Q₁.comap (algebraMap A _) = Q := by
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 hle]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _
  have h1 := isRegularLocalRing_quotient_of_fiber P Q₁ ((h.2 P P.ResidueField (by
    exact ⟨∅, eq_top_iff.2 fun y _ => IntermediateField.algebraMap_mem _ y⟩)).2 Q₁)
  have h2 : ∀ (Q' : Ideal A) [Q'.IsPrime], Q' = Q → IsRegularLocalRing (Localization.AtPrime Q' ⧸
      P.map ((algebraMap A (Localization.AtPrime Q')).comp (algebraMap O A))) → IsRegularLocalRing (Localization.AtPrime Q ⧸
      P.map ((algebraMap A (Localization.AtPrime Q)).comp (algebraMap O A))) := by rintro _ _ rfl h; exact h
  let _ : Algebra (Localization.AtPrime P) (Localization.AtPrime Q) := (Localization.localRingHom P Q _ rfl).toAlgebra
  have : IsScalarTower O (Localization.AtPrime P) (Localization.AtPrime Q) :=
    .of_algebraMap_eq fun c => (Localization.localRingHom_to_map P Q _ rfl c).symm
  have : IsLocalHom (algebraMap (Localization.AtPrime P) (Localization.AtPrime Q)) :=
    Localization.isLocalHom_localRingHom P Q _ rfl
  have : Module.Flat (Localization.AtPrime P) (Localization.AtPrime Q) :=
    (Module.flat_iff_of_isLocalization _ P.primeCompl _).2 inferInstance
  refine (Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.regularIffOfFlatRegularClosedFiber (Localization.AtPrime P) (Localization.AtPrime Q) ?_).1 hO
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq O A]
  exact h2 _ e h1

omit [Algebra O A] [IsNoetherianRing A] [CommRing A] in
theorem isRegularLocalRing_localization_of_le_associatedPrime [IsDomain O] [IsIntegrallyClosed O] {x : O} (hx : x ≠ 0) {q p : Ideal O} [p.IsPrime] (hxp : x ∈ p)
    (hq : IsAssociatedPrime q (O ⧸ Ideal.span {x})) (hpq : p ≤ q) : IsRegularLocalRing (Localization.AtPrime p) := by
  obtain ⟨hqp, y, rfl⟩ := isAssociatedPrime_iff.1 hq
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  set q := (⊥ : Submodule O (O ⧸ Ideal.span {x})).colon {Ideal.Quotient.mk _ y}
  have hm : ∀ r, r ∈ q ↔ x ∣ r * y := fun r => by
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]; rfl
  obtain ⟨t, ht, c, hc, e⟩ : ∃ t ∈ q, ∃ c ∉ q, t * y = x * c := by
    by_contra! H
    have hK : algebraMap O (FractionRing O) x ≠ 0 := by simpa using hx
    obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O)).1 (isIntegral_of_smul_mem_submodule
      (Submodule.map (Algebra.linearMap O (FractionRing O)) q) (fun h0 => hK (by
        rw [← Submodule.mem_bot O, ← h0]; exact Submodule.mem_map_of_mem (hpq hxp))) ((IsNoetherian.noetherian q).map _)
      (algebraMap O (FractionRing O) y / algebraMap O _ x) (by
        rintro _ ⟨t, ht, rfl⟩
        obtain ⟨c, hc⟩ := (hm t).1 ht
        refine ⟨c, by_contra fun hn => H t ht c hn hc, ?_⟩
        simp only [Algebra.linearMap_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, ← map_mul, mul_comm y, hc, map_mul, mul_div_cancel_left₀ _ hK]))
    refine hqp.ne_top ((Ideal.eq_top_iff_one _).2 ((hm 1).2 ⟨w, IsFractionRing.injective O (FractionRing O) ?_⟩))
    rw [one_mul, map_mul, hw, mul_div_cancel₀ _ hK]
  have hpr : (maximalIdeal (Localization.AtPrime q)).IsPrincipal := ⟨algebraMap O _ t, by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr => ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ ht))
    obtain ⟨d, hd⟩ := (hm r).1 hr
    have e1 : c * r = t * d := mul_left_cancel₀ hx (by linear_combination -r * e + t * hd)
    refine Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _
      (IsLocalization.map_units (Localization.AtPrime q) (⟨c, hc⟩ : q.primeCompl))).1 ?_)
    show algebraMap O _ c * algebraMap O _ r ∈ Ideal.span {algebraMap O _ t}
    rw [← map_mul, e1, map_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)⟩
  have hinj := IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
  have : IsPrincipalIdealRing (Localization.AtPrime q) :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime q)).out 1 5).2 hpr
  have hd : Disjoint (q.primeCompl : Set O) p := Set.disjoint_left.2 fun a ha h => ha (hpq h)
  have h1 := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) p inferInstance hd
  have h2 := eq_maximalIdeal (h1.isMaximal fun h0 => hx (hinj (by
    rw [map_zero, ← Ideal.mem_bot, ← h0]; exact Ideal.mem_map_of_mem _ hxp)))
  have h3 : q = p := by
    rw [← IsLocalization.under_map_of_isPrime_disjoint q.primeCompl (Localization.AtPrime q) inferInstance hd, h2]
    exact (Localization.AtPrime.under_maximalIdeal (I := q)).symm
  exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_localization_of_eq h3 inferInstance

omit [Algebra O A] [IsNoetherianRing A] [CommRing A] in
theorem exists_mem_isSMulRegular_of_not_le_associatedPrime (M : Type u) [AddCommGroup M] [Module O M] [Module.Finite O M] (I : Ideal O)
    (h : ∀ q, IsAssociatedPrime q M → ¬ I ≤ q) : ∃ t ∈ I, ∀ z : M, t • z = 0 → z = 0 := by
  by_contra! H
  obtain ⟨q, h1, h2⟩ := (Ideal.subset_union_prime (s := (associatedPrimes.finite O M).toFinset) (f := fun i => i) (I := I) ⊥ ⊥
    fun i hi _ _ => IsAssociatedPrime.isPrime ((Set.Finite.mem_toFinset _).1 hi)).1 fun t ht => by
      obtain ⟨z, h1, h2⟩ := H t ht
      rw [Set.Finite.coe_toFinset, biUnion_associatedPrimes_eq_zero_divisors]
      exact ⟨z, h2, h1⟩
  exact h q ((Set.Finite.mem_toFinset _).1 h1) h2

theorem isDomain_and_isIntegrallyClosed_of_isRegularAlgebra [IsDomain O] [IsIntegrallyClosed O] [IsLocalRing A] (h : IsRegularAlgebra O A) {x : O} (hx : x ≠ 0)
    (hreg : ∀ (p : Ideal O) [p.IsPrime], x ∉ p → IsRegularLocalRing (Localization.AtPrime p)) :
    IsDomain A ∧ IsIntegrallyClosed A := by
  classical
  have := h.1
  have hxA : IsSMulRegular A x := Module.Flat.isSMulRegular_of_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hx)
  have hx1 : ∀ a, algebraMap O A x * a = 0 → a = 0 := fun a ha => hxA (by simpa [Algebra.smul_def] using ha)
  have F1 : ∀ (P : Ideal A) [P.IsPrime], algebraMap O A x ∉ P → IsRegularLocalRing (Localization.AtPrime P) :=
    fun P _ hP => isRegularLocalRing_localization_of_isRegularAlgebra h P (hreg _ hP)
  have F2 : ∀ (P : Ideal A) [P.IsPrime], IsAssociatedPrime P (A ⧸ Ideal.span {algebraMap O A x}) →
      IsRegularLocalRing (Localization.AtPrime P) := fun P _ hP => by
    by_cases hxP : algebraMap O A x ∈ P
    swap; · exact F1 P hxP
    refine isRegularLocalRing_localization_of_isRegularAlgebra h P ?_
    by_cases hq : ∃ q, IsAssociatedPrime q (O ⧸ Ideal.span {x}) ∧ P.comap (algebraMap O A) ≤ q
    · obtain ⟨q, h1, h2⟩ := hq
      exact isRegularLocalRing_localization_of_le_associatedPrime hx hxP h1 h2
    obtain ⟨t, ht, hn⟩ := exists_mem_isSMulRegular_of_not_le_associatedPrime (O ⧸ Ideal.span {x}) (P.comap (algebraMap O A)) fun q h1 h2 => hq ⟨q, h1, h2⟩
    have hr : IsSMulRegular (O ⧸ Ideal.span {x}) t := (isSMulRegular_iff_right_eq_zero_of_smul).2 hn
    obtain ⟨-, y, rfl⟩ := isAssociatedPrime_iff.1 hP
    have h3 := (hr.lTensor A)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h4 : algebraMap O A t * y ∈ (Ideal.span {x}).map (algebraMap O A) := by
      rw [Ideal.map_span, Set.image_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
      exact (Submodule.mem_colon_singleton.1 ht :)
    have h5 : (y ⊗ₜ[O] (1 : O ⧸ Ideal.span {x})) = 0 := h3 (by
      have := congrArg (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (Ideal.span {x}))
        (Ideal.Quotient.eq_zero_iff_mem.2 h4)
      rw [map_zero] at this
      show t • _ = t • (0 : A ⊗[O] _)
      rw [smul_zero, smul_tmul', Algebra.smul_def]; exact this)
    have h6 : y ∈ Ideal.span {algebraMap O A x} := by
      rw [← Set.image_singleton, ← Ideal.map_span, ← Ideal.Quotient.eq_zero_iff_mem]
      exact (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A (Ideal.span {x})).injective (h5.trans (map_zero _).symm)
    refine absurd ((Ideal.eq_top_iff_one _).2 ?_) hP.isPrime.ne_top
    rw [Submodule.mem_colon_singleton, Ideal.Quotient.eq_zero_iff_mem.2 h6, smul_zero]; exact zero_mem _
  have loc : ∀ (P : Ideal A) [P.IsPrime] (a b : A), algebraMap A (Localization.AtPrime P) b ∣ algebraMap A _ a →
      ∃ s ∉ P, b ∣ s * a := fun P _ a b ⟨c, hc⟩ => by
    obtain ⟨⟨c, s⟩, e⟩ := IsLocalization.surj P.primeCompl c
    obtain ⟨d, hd⟩ := (IsLocalization.eq_iff_exists P.primeCompl (Localization.AtPrime P) (x := s * a) (y := b * c)).1 (by
      rw [map_mul, map_mul, hc, ← e]; ring)
    exact ⟨d * s, mul_mem d.2 s.2, d * c, by linear_combination hd⟩
  have L1 : ∀ (m : ℕ) (c : A), (∀ (P : Ideal A) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) →
      ∃ s ∉ P, algebraMap O A x ^ m ∣ s * c) → algebraMap O A x ^ m ∣ c := fun m => by
    induction m with
    | zero => exact fun c _ => by simp
    | succ m ih =>
      intro c hc
      obtain ⟨d, rfl⟩ : algebraMap O A x ∣ c := by
        by_contra hn
        obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A (Ideal.Quotient.mk (Ideal.span {algebraMap O A x}) c)
          (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton])
        have := hP.isPrime
        obtain ⟨s, hs, h1⟩ := hc P (F2 P hP)
        exact hs (hle (Submodule.mem_colon_singleton.2 (Ideal.Quotient.eq_zero_iff_mem.2
          (Ideal.mem_span_singleton.2 ((dvd_pow_self _ m.succ_ne_zero).trans h1)))))
      rw [pow_succ']
      refine mul_dvd_mul_left _ (ih d fun P _ hP => ?_)
      obtain ⟨s, hs, e, he⟩ := hc P hP
      exact ⟨s, hs, e, sub_eq_zero.1 (hx1 _ (by linear_combination he))⟩
  have LG : ∀ a, ∀ b ∈ A⁰, (∀ (P : Ideal A) [P.IsPrime], IsRegularLocalRing (Localization.AtPrime P) →
      algebraMap A (Localization.AtPrime P) b ∣ algebraMap A _ a) → b ∣ a := fun a b hb H => by
    obtain ⟨m, hm⟩ : algebraMap O A x ∈ ((Ideal.span {b}).colon {a}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro P ⟨h1, h2⟩
      by_contra hn
      obtain ⟨s, hs, h3⟩ := loc P a b (H P (F1 P hn))
      exact hs (h1 (Submodule.mem_colon_singleton.2 (Ideal.mem_span_singleton.2 h3)))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Submodule.mem_colon_singleton.1 hm)
    rw [smul_eq_mul] at hc
    obtain ⟨d, rfl⟩ := L1 m c fun P _ hP => by
      obtain ⟨s, hs, e, he⟩ := loc P a b (H P hP)
      exact ⟨s, hs, e, sub_eq_zero.1 (hb.1 _ (by linear_combination -s * hc + algebraMap O A x ^ m * he))⟩
    refine ⟨d, sub_eq_zero.1 ?_⟩
    have hxm : ∀ (m : ℕ) a, algebraMap O A x ^ m * a = 0 → a = 0 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => exact fun a ha => ih a (hx1 _ (by linear_combination ha))
    exact hxm m _ (by linear_combination hc)
  have ass : ∀ P : Ideal A, IsAssociatedPrime P A → ∃ (_ : P.IsPrime), IsRegularLocalRing (Localization.AtPrime P) ∧
      ∀ u ∈ P, ∃ s ∉ P, s * u = 0 := fun P hP => by
    obtain ⟨_, y, rfl⟩ := isAssociatedPrime_iff.1 hP
    have hy : ∀ s, s ∈ (⊥ : Submodule A A).colon {y} ↔ s * y = 0 := fun s => Submodule.mem_colon_singleton
    have hr := F1 _ fun h0 => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 ((hy 1).2 (by rw [hx1 y ((hy _).1 h0), mul_zero])))
    refine ⟨‹_›, hr, fun u hu => ?_⟩
    have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime ((⊥ : Submodule A A).colon {y}))
    rcases mul_eq_zero.1 (by rw [← map_mul, (hy u).1 hu, map_zero] :
      algebraMap A (Localization.AtPrime ((⊥ : Submodule A A).colon {y})) u * algebraMap A _ y = 0) with h0 | h0
    · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Ideal.primeCompl ((⊥ : Submodule A A).colon {y})) _ _).1 h0; exact ⟨s, s.2, hs⟩
    · obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Ideal.primeCompl ((⊥ : Submodule A A).colon {y})) _ _).1 h0; exact absurd ((hy s).2 hs) s.2
  have hdom : IsDomain A := by
    refine @NoZeroDivisors.to_isDomain A _ _ ⟨fun {u v} huv => ?_⟩
    let I : Ideal A := (⊥ : Submodule A A).colon {u}
    have hI : ∀ s, s ∈ I ↔ s * u = 0 := fun s => Submodule.mem_colon_singleton
    obtain ⟨b, hb, hb'⟩ := exists_mem_isSMulRegular_of_not_le_associatedPrime A (I ⊔ Ideal.span {u}) fun P hP hle => by
      obtain ⟨_, -, H⟩ := ass P hP
      obtain ⟨s, hs, e⟩ := H u (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u)))
      exact hs (hle (Ideal.mem_sup_left ((hI s).2 e)))
    have hb0 : b ∈ A⁰ := ⟨hb', fun z hz => hb' z (by rwa [smul_eq_mul, mul_comm])⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hj
    have hij : i * (c * u) = 0 := by linear_combination c * (hI i).1 hi
    obtain ⟨e, he⟩ := LG i _ hb0 fun P _ hP => by
      have := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain (Localization.AtPrime P)
      rcases mul_eq_zero.1 (by rw [← map_mul, hij, map_zero] :
        algebraMap A (Localization.AtPrime P) i * algebraMap A _ (c * u) = 0) with h0 | h0
      · rw [h0]; exact dvd_zero _
      · rw [map_add, h0, add_zero]
    rcases isUnit_or_isUnit_one_sub_self e with hu | hu
    · exact Or.inl (hb0.1 _ (hu.mul_left_eq_zero.1 (by linear_combination (hI i).1 hi - u * he)))
    · exact Or.inr (hb0.1 _ (hu.mul_left_eq_zero.1 (by linear_combination c * huv + v * he)))
  refine ⟨hdom, (isIntegrallyClosed_iff (FractionRing A)).2 fun {z} hz => ?_⟩
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) z
  have hbK : algebraMap A (FractionRing A) b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, rfl⟩ := LG a b hb fun P _ hP => by
    have := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing (Localization.AtPrime P)
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hz.tower_top (A := Localization.AtPrime P))
    refine ⟨w, IsFractionRing.injective _ (FractionRing A) ?_⟩
    rw [map_mul, hw, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, mul_div_cancel₀ _ hbK]
  exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ hbK]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.RegularAlgebraLocalization
