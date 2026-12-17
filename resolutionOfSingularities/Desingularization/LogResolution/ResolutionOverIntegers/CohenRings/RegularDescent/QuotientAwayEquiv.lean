import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.QuotientEquivAway
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousLogChartExistence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousPBasis

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization

theorem exists_quotient_ringEquiv_away_of_mul_pow_eq {A : Type u} [CommRing A] (h0 : A) (B0 : Type u) [CommRing B0] [Algebra A B0]
    [IsLocalization.Away h0 B0] (f : A) {Rb : Type u} [CommRing Rb] (fb : Rb)
    (eb : Rb ⧸ Ideal.span {fb} ≃+* B0 ⧸ Ideal.span {algebraMap A B0 f}) (g : Rb) (k : ℕ) (a : A)
    (heq : eb (Ideal.Quotient.mk _ g) * Ideal.Quotient.mk _ (algebraMap A B0 (h0 ^ k)) =
      Ideal.Quotient.mk _ (algebraMap A B0 a)) :
    (∀ P : Ideal A, a ∈ P → g ∈ correspondingIdeal eb.symm (P.map (algebraMap A B0))) ∧
      ∀ (B : Type u) [CommRing B] [Algebra A B] [IsLocalization.Away (h0 * a) B],
        ∃ E : Localization.Away g ⧸ Ideal.span {algebraMap Rb (Localization.Away g) fb} ≃+*
            B ⧸ Ideal.span {algebraMap A B f},
          ∀ (y : Rb) (z : A), eb (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (algebraMap A B0 z) →
            E (Ideal.Quotient.mk _ (algebraMap Rb (Localization.Away g) y)) =
              Ideal.Quotient.mk _ (algebraMap A B z) := by
  classical
  have hu0 : IsUnit (algebraMap A B0 (h0 ^ k)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit h0).pow k
  obtain ⟨b, hbdef⟩ : ∃ b : B0, b = algebraMap A B0 a * ((hu0.unit⁻¹ : B0ˣ) : B0) := ⟨_, rfl⟩
  have han : b * algebraMap A B0 (h0 ^ k) = algebraMap A B0 a := by
    rw [hbdef, mul_assoc, IsUnit.val_inv_mul, mul_one]
  have hb : Ideal.Quotient.mk (Ideal.span {algebraMap A B0 f}) b = eb (Ideal.Quotient.mk _ g) := by
    have hu1 : IsUnit (Ideal.Quotient.mk (Ideal.span {algebraMap A B0 f}) (algebraMap A B0 (h0 ^ k))) := hu0.map _
    apply hu1.mul_left_injective
    show Ideal.Quotient.mk _ b * _ = eb (Ideal.Quotient.mk _ g) * _
    rw [← map_mul, han, heq]
  set n := k with hn
  refine ⟨fun P haP => ?_, fun B _ _ _ => ?_⟩
  · rw [mem_correspondingIdeal, RingEquiv.symm_symm, ← hb]
    apply Ideal.mem_map_of_mem
    have h1 : b * algebraMap A B0 (h0 ^ n) ∈ P.map (algebraMap A B0) := han ▸ Ideal.mem_map_of_mem _ haP
    have h2 : b = b * algebraMap A B0 (h0 ^ n) * ((hu0.unit⁻¹ : B0ˣ) : B0) := by
      rw [mul_assoc, IsUnit.mul_val_inv, mul_one]
    rw [h2]; exact Ideal.mul_mem_right _ _ h1
  let Rb1 := Localization.Away g
  let I0 : Ideal B0 := Ideal.span {algebraMap A B0 f}
  let J0 : Ideal Rb := Ideal.span {fb}
  let I1 : Ideal B := Ideal.span {algebraMap A B f}
  let J1 : Ideal Rb1 := Ideal.span {algebraMap Rb Rb1 fb}
  have huB : IsUnit (algebraMap A B (h0 * a)) := IsLocalization.Away.algebraMap_isUnit (h0 * a)
  have huh0 : IsUnit (algebraMap A B h0) := by
    rw [map_mul] at huB; exact isUnit_of_mul_isUnit_left huB
  have hua : IsUnit (algebraMap A B a) := by
    rw [map_mul] at huB; exact isUnit_of_mul_isUnit_right huB
  let ι : B0 →+* B := IsLocalization.Away.lift h0 huh0
  have hι : ∀ z : A, ι (algebraMap A B0 z) = algebraMap A B z := fun z => IsLocalization.lift_eq _ z
  let ιb : B0 ⧸ I0 →+* B ⧸ I1 := Ideal.quotientMap I1 ι (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, hι]
    exact Ideal.mem_span_singleton_self _)
  let ρ : Rb ⧸ J0 →+* Rb1 ⧸ J1 := Ideal.quotientMap J1 (algebraMap Rb Rb1) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _)
  have hρ : ∀ y : Rb, ρ (Ideal.Quotient.mk J0 y) = Ideal.Quotient.mk J1 (algebraMap Rb Rb1 y) := fun y => rfl
  have hιb : ∀ w : B0, ιb (Ideal.Quotient.mk I0 w) = Ideal.Quotient.mk I1 (ι w) := fun w => rfl
  let φ0 : Rb →+* B ⧸ I1 := ιb.comp ((eb : Rb ⧸ J0 →+* B0 ⧸ I0).comp (Ideal.Quotient.mk J0))
  have hφ0 : ∀ y, φ0 y = ιb (eb (Ideal.Quotient.mk J0 y)) := fun y => rfl
  have hgu : IsUnit (φ0 g) := by
    rw [hφ0, ← hb, hιb]
    have h3 : ι b * algebraMap A B (h0 ^ n) = algebraMap A B a := by
      rw [← hι, ← map_mul, han, hι]
    have h4 : IsUnit (ι b) := by
      have h5 : IsUnit (ι b * algebraMap A B (h0 ^ n)) := h3 ▸ hua
      exact isUnit_of_mul_isUnit_left h5
    exact h4.map _
  let φ1 : Rb1 →+* B ⧸ I1 := IsLocalization.Away.lift g hgu
  have hφ1 : ∀ y, φ1 (algebraMap Rb Rb1 y) = φ0 y := fun y => IsLocalization.lift_eq _ y
  have hφ1f : ∀ w ∈ J1, φ1 w = 0 := by
    intro w hw
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [map_mul, hφ1, hφ0, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self fb), map_zero, map_zero,
      mul_zero]
  let Φ : Rb1 ⧸ J1 →+* B ⧸ I1 := Ideal.Quotient.lift J1 φ1 hφ1f
  have hΦρ : ∀ w : Rb ⧸ J0, Φ (ρ w) = ιb (eb w) := by
    intro w
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [hρ]
    show φ1 (algebraMap Rb Rb1 y) = _
    rw [hφ1, hφ0]
  let ψA : A →+* Rb1 ⧸ J1 :=
    ρ.comp ((eb.symm : B0 ⧸ I0 →+* Rb ⧸ J0).comp ((Ideal.Quotient.mk I0).comp (algebraMap A B0)))
  have hψA : ∀ z, ψA z = ρ (eb.symm (Ideal.Quotient.mk I0 (algebraMap A B0 z))) := fun z => rfl
  have hψu : IsUnit (ψA (h0 * a)) := by
    rw [map_mul]
    refine IsUnit.mul ?_ ?_
    · rw [hψA]; exact ((IsLocalization.Away.algebraMap_isUnit h0).map _).map _ |>.map _
    · rw [hψA, ← han, map_mul, map_mul, map_mul]
      refine IsUnit.mul ?_ ?_
      · rw [hb, RingEquiv.symm_apply_apply, hρ]
        exact (IsLocalization.Away.algebraMap_isUnit g).map _
      · exact ((hu0.map _).map _).map _
  let ψB : B →+* Rb1 ⧸ J1 := IsLocalization.Away.lift (h0 * a) hψu
  have hψB : ∀ z, ψB (algebraMap A B z) = ψA z := fun z => IsLocalization.lift_eq _ z
  have hψBf : ∀ w ∈ I1, ψB w = 0 := by
    intro w hw
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [map_mul, hψB, hψA, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero,
      mul_zero]
  let Ψ : B ⧸ I1 →+* Rb1 ⧸ J1 := Ideal.Quotient.lift I1 ψB hψBf
  have hΨι : ∀ w : B0 ⧸ I0, Ψ (ιb w) = ρ (eb.symm w) := by
    have hext : Ψ.comp ιb = ρ.comp (eb.symm : B0 ⧸ I0 →+* Rb ⧸ J0) := by
      apply Ideal.Quotient.ringHom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers h0)
      ext z
      simp only [RingHom.comp_apply]
      rw [hιb, hι]
      show ψB (algebraMap A B z) = _
      rw [hψB, hψA]
      rfl
    intro w; exact congrArg (fun F : B0 ⧸ I0 →+* Rb1 ⧸ J1 => F w) hext
  have hl : Ψ.comp Φ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers g)
    ext y
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [← hρ, hΦρ, hΨι, RingEquiv.symm_apply_apply]
  have hr : Φ.comp Ψ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (h0 * a))
    ext z
    simp only [RingHom.comp_apply, RingHom.id_apply]
    show Φ (ψB (algebraMap A B z)) = _
    rw [hψB, hψA, hΦρ, RingEquiv.apply_symm_apply, hιb, hι]
  refine ⟨RingEquiv.ofRingHom Φ Ψ hr hl, fun y z hyz => ?_⟩
  show Φ (Ideal.Quotient.mk J1 (algebraMap Rb Rb1 y)) = _
  rw [← hρ, hΦρ, hyz, hιb, hι]

section

variable (p : ℕ) [hp : Fact p.Prime]

theorem isRegularLocalRing_localization_correspondingIdeal (κ : Type u) [Field κ] [CharP κ p] (hκ : (frobenius κ p).Finite)
    {S : Type u} [CommRing S] [IsNoetherianRing S] {r : ℕ} (xS : Fin r → S) (α : Fin r → ℕ) (hα : ∃ i, α i ≠ 0)
    (hreg : monomial xS α ∈ nonZeroDivisors S) (Q0 : Ideal S) [Q0.IsPrime] (hxQ : ∀ i, xS i ∈ Q0)
    (hht : Q0.height = r) (hgen : ∀ y ∈ Q0, ∃ v ∉ Q0, v * y ∈ Ideal.span (Set.range xS))
    (Rb : Type u) [CommRing Rb] [Algebra κ Rb] [Algebra.FiniteType κ Rb] (X : Fin r → Rb)
    (hX : monomial X α ∈ nonZeroDivisors Rb)
    {I : Ideal S} (hI : I = Ideal.span {monomial xS α}) {J : Ideal Rb} (hJ : J = Ideal.span {monomial X α})
    (eb : Rb ⧸ J ≃+* S ⧸ I)
    (heb : ∀ i, eb (Ideal.Quotient.mk J (X i)) = Ideal.Quotient.mk I (xS i)) :
    ∃ _ : (correspondingIdeal eb.symm Q0).IsPrime, Nontrivial Rb ∧ (∀ i, X i ∈ correspondingIdeal eb.symm Q0) ∧
      IsRegularLocalRing (Localization.AtPrime (correspondingIdeal eb.symm Q0)) ∧
      ringKrullDim (Localization.AtPrime (correspondingIdeal eb.symm Q0)) = ((r : ℕ∞) : WithBot ℕ∞) ∧
      maximalIdeal (Localization.AtPrime (correspondingIdeal eb.symm Q0)) =
        Ideal.span (Set.range fun i => algebraMap Rb (Localization.AtPrime (correspondingIdeal eb.symm Q0)) (X i)) := by
  classical
  haveI : IsNoetherianRing Rb := Algebra.FiniteType.isNoetherianRing κ Rb
  have hfQ : monomial xS α ∈ Q0 := monomial_mem xS α hα Q0 hxQ
  have hIQ : I ≤ Q0 := hI ▸ (Ideal.span_singleton_le_iff_mem _).2 hfQ
  have hmemS : ∀ z : S, Ideal.Quotient.mk I z ∈ Q0.map (Ideal.Quotient.mk I) ↔ z ∈ Q0 :=
    fun z => Ideal.mem_quotient_iff_mem hIQ
  set q' := correspondingIdeal eb.symm Q0 with hq'def
  have hmem' : ∀ y : Rb, y ∈ q' ↔ eb (Ideal.Quotient.mk J y) ∈ Q0.map (Ideal.Quotient.mk I) := by
    intro y; rw [hq'def, mem_correspondingIdeal, RingEquiv.symm_symm]
  haveI hq' : q'.IsPrime := isPrime_correspondingIdeal eb.symm Q0 hIQ
  have lift : ∀ z : S, ∃ y : Rb, eb (Ideal.Quotient.mk J y) = Ideal.Quotient.mk I z := by
    intro z
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (eb.symm (Ideal.Quotient.mk I z))
    exact ⟨y, by rw [hy, RingEquiv.apply_symm_apply]⟩
  haveI : Nontrivial Rb := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h1 : (1 : S ⧸ I) = 0 := by
      rw [← map_one eb, ← map_zero eb]; congr 1; exact Subsingleton.elim _ _
    exact (Ideal.Quotient.zero_ne_one_iff.2 (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top ‹_›) hIQ)) h1.symm
  haveI : CharP Rb p := charP_of_algebra p (R := κ)
  have hFb : (frobenius Rb p).Finite :=
    LogRegularToricCharts.FlatRelativelyPerfectRecognition.frobenius_finite_of_finiteType (p := p) (algebraMap κ Rb) (RingHom.finiteType_algebraMap.2 inferInstance) hκ
  let L := Localization.AtPrime q'
  haveI : CharP L p := charP_of_algebra p (R := Rb)
  haveI : CharP (ResidueField L) p := charP_of_algebra p (R := L)
  have hXq : ∀ i, X i ∈ q' := fun i => by
    rw [hmem', heb]; exact Ideal.mem_map_of_mem _ (hxQ i)
  have hXspan : J ≤ Ideal.span (Set.range X) :=
    hJ ▸ (Ideal.span_singleton_le_iff_mem _).2 (monomial_mem X α hα _ fun i => Ideal.subset_span ⟨i, rfl⟩)
  have hmax : maximalIdeal L = Ideal.span (Set.range fun i => algebraMap Rb L (X i)) := by
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
      intro y hy
      rw [hmem'] at hy
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
      obtain ⟨v, hv, hvz⟩ := hgen z hz
      obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun S).1 hvz
      obtain ⟨vt, hvt⟩ := lift v
      choose ct hct using fun i => lift (cc i)
      have hdiff : vt * y - ∑ i, ct i * X i ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        apply eb.injective
        have h1 : eb (Ideal.Quotient.mk J (vt * y - ∑ i, ct i * X i)) =
            Ideal.Quotient.mk I (v * z - ∑ i, cc i * xS i) := by
          simp only [map_sub, map_mul, map_sum, hvt, hct, heb, hzy]
        rw [h1, map_zero, ← hcc]
        simp [smul_eq_mul]
      have hvy : vt * y ∈ Ideal.span (Set.range X) := by
        have h2 : ∑ i, ct i * X i ∈ Ideal.span (Set.range X) :=
          Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have h3 := Ideal.add_mem _ (hXspan hdiff) h2
        rwa [sub_add_cancel] at h3
      have hvt' : vt ∉ q' := by
        rw [hmem', hvt, hmemS]; exact hv
      have hu : IsUnit (algebraMap Rb L vt) := IsLocalization.map_units L (⟨vt, hvt'⟩ : q'.primeCompl)
      have h4 : algebraMap Rb L (vt * y) ∈ Ideal.span (Set.range fun i => algebraMap Rb L (X i)) := by
        have := Ideal.mem_map_of_mem (algebraMap Rb L) hvy
        rwa [Ideal.map_span, ← Set.range_comp] at this
      rw [map_mul] at h4
      rw [Ideal.mem_comap]
      have h5 : algebraMap Rb L y = ((hu.unit⁻¹ : Lˣ) : L) * (algebraMap Rb L vt * algebraMap Rb L y) := by
        rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
      rw [h5]; exact Ideal.mul_mem_left _ _ h4
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← Localization.AtPrime.map_eq_maximalIdeal]
      exact Ideal.mem_map_of_mem _ (hXq i)
  have hdim : ringKrullDim L = ((r : ℕ∞) : WithBot ℕ∞) := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height q' L, hq'def]
    subst hI hJ
    rw [height_correspondingIdeal hreg hX eb.symm Q0 hfQ, hht]
  haveI hregL : IsRegularLocalRing L := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [hmax, hdim]
    have h6 := Submodule.spanFinrank_span_le_ncard_of_finite (R := L)
      (Set.finite_range fun i => algebraMap Rb L (X i))
    have h7 := ncard_range_le (fun i => algebraMap Rb L (X i))
    exact_mod_cast h6.trans h7
  exact ⟨hq', inferInstance, hXq, hregL, hdim, hmax⟩

end

end HomogeneousPBasis
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
