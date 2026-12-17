import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.RegularSystems
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.LocalizationAwayKernel
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ResidueTranscendenceBasis
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalChartPresentations
open IsLocalRing MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.exists_local_chart_presentation {Λ A Rl : Type u} [CommRing Λ] [IsNoetherianRing Λ] [CommRing A] [Algebra Λ A]
    [Algebra.FiniteType Λ A] (p : ℕ) [Fact p.Prime] (q : Ideal A) [q.IsPrime] [CommRing Rl] [Algebra A Rl]
    [IsLocalization.AtPrime Rl q] [IsDomain Rl] [IsLocalRing Rl] {m d : ℕ} (x : Fin m → A) (α : Fin m → ℕ) (hα : ∃ i, α i ≠ 0)
    (hxq : ∀ i, x i ∈ q) (hmax : q.map (algebraMap A Rl) = Ideal.span (Set.range fun i => algebraMap A Rl (x i)))
    (hdim : ringKrullDim Rl = m) (hΛ : ∀ a : Λ, ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)})
    (s a : A) (hs : s ∉ q) (hp : s * (p : A) = (∏ i, x i ^ α i) * a) (b t : Fin d → A) (ht : ∀ j, t j ∉ q)
    (hws : ∀ (_ : Algebra (ZMod p) (ResidueField Rl)),
      AlgebraicIndependent (ZMod p) (fun j => residue Rl (IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl))) ∧
      Algebra.IsSeparable (IntermediateField.adjoin (ZMod p)
        (Set.range fun j => residue Rl (IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl)))) (ResidueField Rl)) :
    ∃ h : A, h ∉ q ∧ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsLocalization.Away h B)
      (S : Type u) (_ : CommRing S) (τ : MvPolynomial (Fin (m + d)) Λ →+* S),
      τ.FormallyEtale ∧ τ.FinitePresentation ∧ ∃ (gg : S) (σ : S →+* B), Function.Surjective σ ∧
      RingHom.ker σ = Ideal.span {(p : S) - (∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i) * gg} ∧
      ∀ i, σ (τ (X (Fin.castAdd d i))) = algebraMap A B (x i) := by
  classical
  have hAn : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing Λ A
  obtain ⟨h0, hh0, hK⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_mul_mem_of_map_le_map (RingHom.ker (algebraMap A Rl)) ⊥ q (by
    rw [Ideal.map_le_iff_le_comap]
    intro k hk
    rw [Ideal.mem_comap, Ideal.map_bot, Ideal.mem_bot]
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl Rl k).1 hk
    exact (IsLocalization.map_eq_zero_iff q.primeCompl _ k).2 ⟨c, hc⟩)
  set H : A := h0 * s * ∏ j, t j with hH
  have hprod : (∏ j, t j) ∉ q := by
    intro hm
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (p := q)).1 hm
    exact ht j hj
  have hHq : H ∉ q := ‹q.IsPrime›.mul_notMem (‹q.IsPrime›.mul_notMem hh0 hs) hprod
  let A' := Localization.Away H
  have hpow : Submonoid.powers H ≤ q.primeCompl := by
    rintro _ ⟨k, rfl⟩
    exact fun hm => hHq (‹q.IsPrime›.mem_of_pow_mem k hm)
  letI : Algebra A' Rl :=
    IsLocalization.localizationAlgebraOfSubmonoidLe A' Rl (Submonoid.powers H) q.primeCompl hpow
  haveI : IsScalarTower A A' Rl :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A' Rl _ _ hpow
  set q' : Ideal A' := q.map (algebraMap A A') with hq'def
  have hdisj : Disjoint (Submonoid.powers H : Set A) q := by
    rw [Set.disjoint_left]; intro y hy hyq; exact hpow hy hyq
  haveI hq' : q'.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers H) A' q ‹_› hdisj
  have hcq : q'.comap (algebraMap A A') = q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers H) A' ‹q.IsPrime› hdisj
  have hloc0 := IsLocalization.isLocalization_of_submonoid_le A' Rl _ _ hpow
  haveI : IsLocalization.AtPrime Rl q' := by
    refine IsLocalization.isLocalization_of_is_exists_mul_mem (S := Rl) (M := q.primeCompl.map (algebraMap A A'))
      (N := q'.primeCompl) ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩ hm
      exact hy (by rw [← hcq]; exact hm)
    · rintro ⟨z, hz⟩
      obtain ⟨⟨y, w⟩, hyw⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) z
      dsimp only at hyw
      subst hyw
      refine ⟨algebraMap A A' w.1, ⟨y, ?_, (IsLocalization.mk'_spec' A' y w).symm⟩⟩
      intro hy
      apply hz
      show IsLocalization.mk' A' y w ∈ q'
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact q'.mul_mem_right _ (Ideal.mem_map_of_mem _ hy)
  have hinj : Function.Injective (algebraMap A' Rl) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨y, hyH⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) z
    rw [← IsLocalization.mk'_eq_algebraMap_mk'_of_submonoid_le (S := A') (T := Rl) (h := hpow),
      IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨c, hc⟩ := hz
    have hy0 : y ∈ RingHom.ker (algebraMap A Rl) := by
      rw [RingHom.mem_ker]; exact (IsLocalization.map_eq_zero_iff q.primeCompl Rl y).2 ⟨c, hc⟩
    have h0y : h0 * y = 0 := by simpa using hK y hy0
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨H, 1, pow_one H⟩, ?_⟩
    show H * y = 0
    rw [show H * y = (s * ∏ j, t j) * (h0 * y) by rw [hH]; ring, h0y, mul_zero]
  haveI : IsDomain A' := hinj.isDomain _
  haveI : Algebra.FinitePresentation A A' := IsLocalization.Away.finitePresentation H
  haveI : Algebra.FiniteType Λ A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hu : ∀ y : A, y ∣ H → IsUnit (algebraMap A A' y) := fun y hy =>
    isUnit_of_dvd_unit (map_dvd (algebraMap A A') hy) (IsLocalization.Away.algebraMap_isUnit H)
  have hsH : s ∣ H := ⟨h0 * ∏ j, t j, by rw [hH]; ring⟩
  have htH : ∀ j, t j ∣ H := fun j => Dvd.dvd.mul_left (Finset.dvd_prod_of_mem t (Finset.mem_univ j)) _
  set w : Fin d → A' := fun j => algebraMap A A' (b j) * ↑(hu (t j) (htH j)).unit⁻¹ with hwdef
  set g1 : A' := algebraMap A A' a * ↑(hu s hsH).unit⁻¹ with hg1
  have hw : ∀ j, algebraMap A' Rl (w j) = IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl) := by
    intro j
    rw [IsLocalization.eq_mk'_iff_mul_eq, IsScalarTower.algebraMap_apply A A' Rl (t j), ← map_mul, hwdef]
    simp only [mul_assoc, IsUnit.val_inv_mul, mul_one, ← IsScalarTower.algebraMap_apply]
  have hp' : ((p : ℕ) : A') = (∏ i, algebraMap A A' (x i) ^ α i) * g1 := by
    have e1 := congrArg (algebraMap A A') hp
    simp only [map_mul, map_prod, map_pow, map_natCast] at e1
    calc ((p : ℕ) : A') = ↑(hu s hsH).unit⁻¹ * (algebraMap A A' s * (p : A')) := by
          rw [← mul_assoc, IsUnit.val_inv_mul, one_mul]
      _ = (∏ i, algebraMap A A' (x i) ^ α i) * g1 := by rw [e1, hg1]; ring
  have hxq' : ∀ i, algebraMap A A' (x i) ∈ q' := fun i => Ideal.mem_map_of_mem _ (hxq i)
  have hmax' : q'.map (algebraMap A' Rl) =
      Ideal.span (Set.range fun i => algebraMap A' Rl (algebraMap A A' (x i))) := by
    rw [hq'def, Ideal.map_map, ← IsScalarTower.algebraMap_eq, hmax]
    simp only [← IsScalarTower.algebraMap_apply]
  have hfun : (fun j => residue Rl (algebraMap A' Rl (w j))) =
      fun j => residue Rl (IsLocalization.mk' Rl (b j) (⟨t j, ht j⟩ : q.primeCompl)) :=
    funext fun j => by rw [hw]
  obtain ⟨h', hh', B, _, _, hB, S, _, τ, hfe, hfp, gg, σ, hσs, hker, hσx⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_etale_coords_localization_of_p_eq_prod_mul (Λ := Λ) (A := A') p q' Rl (fun i => algebraMap A A' (x i)) w α g1 hp' hα hxq' hmax' hdim hΛ
      (fun inst => by rw [hfun]; exact hws inst)
  obtain ⟨⟨num, w0⟩, hnum⟩ := IsLocalization.mk'_surjective (Submonoid.powers H) h'
  dsimp only at hnum
  have hnumq : num ∉ q := by
    intro hm
    apply hh'
    rw [← hnum, IsLocalization.mk'_eq_mul_mk'_one]
    exact q'.mul_mem_right _ (Ideal.mem_map_of_mem _ hm)
  letI : Algebra A B := ((algebraMap A' B).comp (algebraMap A A')).toAlgebra
  haveI : IsScalarTower A A' B := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsLocalization.Away (algebraMap A A' num) B := by
    refine IsLocalization.Away.of_associated (r := h') ?_
    refine ⟨(IsLocalization.map_units A' w0).unit, ?_⟩
    rw [IsUnit.unit_spec, ← hnum, IsLocalization.mk'_spec]
  haveI : IsLocalization.Away (H * num) B := IsLocalization.Away.mul' A' B H num
  exact ⟨H * num, ‹q.IsPrime›.mul_notMem hHq hnumq, B, inferInstance, inferInstance, inferInstance, S,
    inferInstance, τ, hfe, hfp, gg, σ, hσs, hker, fun i => (hσx i).trans rfl⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.LocalChartPresentations
