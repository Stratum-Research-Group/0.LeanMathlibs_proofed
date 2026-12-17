import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.CoordinateMapAndZeroingVariables
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.InjectiveOfKrullDimension
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.LocalizationAwayKernel
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.EtaleCoordinatesOfMonomialEquation
section

open MvPolynomial IsLocalRing

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_etale_coords_of_p_eq_prod_mul {Λ A : Type u} [CommRing Λ] [IsNoetherianRing Λ] [CommRing A] [IsDomain A] [Algebra Λ A]
    [Algebra.FiniteType Λ A] (p : ℕ) [Fact p.Prime] (q : Ideal A) [q.IsPrime]
    [Algebra (ZMod p) q.ResidueField] {m d : ℕ} (x : Fin m → A) (w : Fin d → A) (α : Fin m → ℕ) (g1 : A)
    (hp : (p : A) = (∏ i, x i ^ α i) * g1) (hα : ∃ i, α i ≠ 0) (hxq : ∀ i, x i ∈ q)
    (hmax : q.map (algebraMap A (Localization.AtPrime q)) =
      Ideal.span (Set.range fun i => algebraMap A (Localization.AtPrime q) (x i)))
    (hdim : ringKrullDim (Localization.AtPrime q) = m)
    (hΛ : ∀ a : Λ, ∃ n : ℤ, a - (n : Λ) ∈ Ideal.span {(p : Λ)})
    (hw : AlgebraicIndependent (ZMod p) (fun j => algebraMap A q.ResidueField (w j)))
    (hsep : Algebra.IsSeparable
      (IntermediateField.adjoin (ZMod p) (Set.range fun j => algebraMap A q.ResidueField (w j)))
      q.ResidueField) :
    ∃ h : A, h ∉ q ∧ ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (_ : IsLocalization.Away h B)
      (S : Type u) (_ : CommRing S) (τ : MvPolynomial (Fin (m + d)) Λ →+* S),
      τ.FormallyEtale ∧ τ.FinitePresentation ∧ ∃ (gg : S) (σ : S →+* B), Function.Surjective σ ∧
      RingHom.ker σ = Ideal.span {(p : S) - (∏ i : Fin m, τ (X (Fin.castAdd d i)) ^ α i) * gg} ∧
      ∀ i, σ (τ (X (Fin.castAdd d i))) = algebraMap A B (x i) := by
  classical
  let φ0 : MvPolynomial (Fin (m + d)) Λ →ₐ[Λ] A := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap x w
  let _ : Algebra (MvPolynomial (Fin (m + d)) Λ) A := φ0.toRingHom.toAlgebra
  have : IsScalarTower Λ (MvPolynomial (Fin (m + d)) Λ) A :=
    IsScalarTower.of_algebraMap_eq (fun a => (φ0.commutes a).symm)
  have : Algebra.FiniteType (MvPolynomial (Fin (m + d)) Λ) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType Λ _ A
  have hpq : (p : A) ∈ q := by
    obtain ⟨i, hi⟩ := hα
    rw [hp]
    refine Ideal.mul_mem_right _ _ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine Ideal.mul_mem_right _ _ ?_
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hk, pow_succ]
    exact Ideal.mul_mem_left _ _ (hxq i)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.isUnramifiedAt_coordMap (Λ := Λ) p q x w hpq hxq hmax hsep
  obtain ⟨f, hfq, E, ψ0, hψ0⟩ :=
    Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := MvPolynomial (Fin (m + d)) Λ) q
  set P := MvPolynomial (Fin (m + d)) Λ
  set S := E.Ring
  set B0 := Localization.Away f
  have hfne : f ≠ 0 := fun h => hfq (h ▸ q.zero_mem)
  have hdisj : Disjoint ((Submonoid.powers f : Submonoid A) : Set A) (q : Set A) :=
    (Ideal.disjoint_powers_iff_notMem_of_isPrime _).mpr hfq
  set qB := q.map (algebraMap A B0)
  have : qB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers f) B0 q ‹_› hdisj
  have hqB : qB.comap (algebraMap A B0) = q :=
    IsLocalization.under_map_of_isPrime_disjoint (.powers f) B0 (I := q) inferInstance hdisj
  set ψ := ψ0.toRingHom
  set z := qB.comap ψ
  have hψt : ∀ t : P, ψ (algebraMap P S t) = algebraMap A B0 (φ0 t) := by
    intro t
    rw [show ψ (algebraMap P S t) = ψ0 (algebraMap P S t) from rfl, ψ0.commutes,
      IsScalarTower.algebraMap_apply P A B0]
    rfl
  obtain ⟨gt, hgt⟩ := hψ0 (algebraMap A B0 g1)
  set FF : S := (p : S) - (∏ i : Fin m, algebraMap P S (X (Fin.castAdd d i)) ^ α i) * gt
  have hFF : ψ FF = 0 := by
    have hx : ∀ i, φ0 (X (Fin.castAdd d i)) = x i := fun i => by
      simp [φ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap]
    simp only [FF, map_sub, map_mul, map_prod, map_pow, map_natCast, hψt, hx]
    have e := congrArg (algebraMap A B0) hp
    simp only [map_natCast, map_mul, map_prod, map_pow] at e
    rw [show ψ gt = algebraMap A B0 g1 from hgt, ← e, sub_self]
  have : z.IsPrime := Ideal.comap_isPrime ψ qB
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  let Sz := Localization.AtPrime z
  let RB := Localization.AtPrime qB
  let ψz : Sz →+* RB := Localization.localRingHom z qB ψ rfl
  have hψz : Function.Surjective ψz := RingHom.surjective_localRingHom_of_surjective ψ hψ0 qB
  have hkerz : RingHom.ker ψz = (RingHom.ker ψ).map (algebraMap S Sz) :=
    IsLocalization.ker_map (M := z.primeCompl) (S := Sz) RB ψ
      (Submonoid.map_comap_eq_of_surjective (f := ψ) hψ0 qB.primeCompl)
  let FFz := algebraMap S Sz FF
  have hFFz : Ideal.span {FFz} ≤ RingHom.ker ψz := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    show ψz (algebraMap S Sz FF) = 0
    rw [Localization.localRingHom_to_map]
    simp [hFF]
  let D := Sz ⧸ Ideal.span {FFz}
  let ψD : D →+* RB := Ideal.Quotient.lift _ ψz (fun a ha => (RingHom.mem_ker).1 (hFFz ha))
  have hψD : Function.Surjective ψD := by
    intro b; obtain ⟨a, rfl⟩ := hψz b; exact ⟨Ideal.Quotient.mk _ a, rfl⟩
  have hne : Ideal.span {FFz} ≠ ⊤ := by
    intro htop
    have h1 : (1 : Sz) ∈ RingHom.ker ψz := hFFz (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have : Nontrivial D := Ideal.Quotient.nontrivial_iff.mpr hne
  have : IsLocalRing D := IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  have : IsDomain B0 := IsLocalization.isDomain_of_le_nonZeroDivisors B0
    (powers_le_nonZeroDivisors_of_noZeroDivisors hfne)
  have hdimRB : ringKrullDim RB = m := by
    have h1 := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers f)
      (S := B0) RB qB
    have h2 : (qB.comap (algebraMap A B0)).primeCompl = q.primeCompl := by
      ext a; rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff]; exact not_congr (SetLike.ext_iff.mp hqB a)
    have h3 : IsLocalization q.primeCompl RB := h2 ▸ h1
    rw [← hdim]
    exact ringKrullDim_eq_of_ringEquiv (IsLocalization.algEquiv q.primeCompl RB (Localization.AtPrime q)).toRingEquiv
  have hgen : (maximalIdeal D).spanFinrank ≤ m := by
    have hunr : Algebra.FormallyUnramified P Sz := by
      have : Algebra.FormallyUnramified S Sz := Algebra.FormallyUnramified.of_isLocalization z.primeCompl
      exact Algebra.FormallyUnramified.comp P S Sz
    let p0 := z.under P
    letI := Localization.AtPrime.algebraOfLiesOver p0 z
    have hmz := ((Algebra.isUnramifiedAt_iff_map_eq P p0 z).mp hunr).2
    have hp0 : p0 = Ideal.span (insert (C (p : Λ)) (Set.range fun i : Fin m => X (Fin.castAdd d i))) := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.comap_coordMap_eq (Λ := Λ) p q x w hpq hxq hΛ hw]
      ext t
      show ψ (algebraMap P S t) ∈ qB ↔ φ0 t ∈ q
      rw [hψt, ← Ideal.mem_comap, hqB]
    let ιD : P →+* D := (Ideal.Quotient.mk _).comp (algebraMap P Sz)
    have hmD : maximalIdeal D = Ideal.span (ιD '' insert (C (p : Λ)) (Set.range fun i : Fin m => X (Fin.castAdd d i))) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularQuotientCotangent.maximalIdeal_quotient_eq_map, ← hmz, hp0, Ideal.map_span, Ideal.map_span, Set.image_image]
      rfl
    have hιS : ∀ t, ιD t = Ideal.Quotient.mk (Ideal.span {FFz}) (algebraMap S Sz (algebraMap P S t)) := fun t => by
      show Ideal.Quotient.mk _ (algebraMap P Sz t) = _
      rw [IsScalarTower.algebraMap_apply P S Sz]
    let T : Set D := Set.range fun i : Fin m => ιD (X (Fin.castAdd d i))
    have hpT : ιD (C (p : Λ)) ∈ Ideal.span T := by
      obtain ⟨i0, hi0⟩ := hα
      have hFF0 : Ideal.Quotient.mk (Ideal.span {FFz}) FFz = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      have e1 : ιD (C (p : Λ)) = (∏ i : Fin m, ιD (X (Fin.castAdd d i)) ^ α i) *
          Ideal.Quotient.mk (Ideal.span {FFz}) (algebraMap S Sz gt) := by
        have : (p : S) = FF + (∏ i : Fin m, algebraMap P S (X (Fin.castAdd d i)) ^ α i) * gt := by
          simp [FF]
        rw [hιS, map_natCast, map_natCast, this]
        simp only [map_add, map_mul, map_prod, map_pow]
        rw [show Ideal.Quotient.mk (Ideal.span {FFz}) (algebraMap S Sz FF) = 0 from hFF0, zero_add]
        simp [hιS]
      rw [e1]
      refine Ideal.mul_mem_right _ _ ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
      refine Ideal.mul_mem_right _ _ ?_
      obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      rw [hk1, pow_succ]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i0, rfl⟩)
    have hmT : maximalIdeal D = Ideal.span T := by
      rw [hmD, Set.image_insert_eq, ← Set.range_comp]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro a (rfl | ⟨i, rfl⟩)
        · exact hpT
        · exact Ideal.subset_span ⟨i, rfl⟩
      · exact Ideal.span_mono (Set.subset_insert _ _)
    rw [hmT]
    have h1 := Submodule.spanFinrank_span_le_encard (R := D) T
    have h2 : T.encard ≤ m := by
      show (Set.range _).encard ≤ _
      rw [← Set.image_univ]
      exact (Set.encard_image_le _ _).trans (by simp [Set.encard_univ])
    exact_mod_cast h1.trans h2
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.injective_of_surjective_of_krullDim ψD hψD m hdimRB hgen
  have hker_le : (RingHom.ker ψ).map (algebraMap S Sz) ≤ (Ideal.span {FF}).map (algebraMap S Sz) := by
    rw [← hkerz, Ideal.map_span, Set.image_singleton]
    intro a ha
    have h0 : ψD (Ideal.Quotient.mk _ a) = ψD 0 := by
      rw [map_zero]; exact (RingHom.mem_ker).1 ha
    exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj h0)
  obtain ⟨s, hsz, hs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.exists_mul_mem_of_map_le_map (RingHom.ker ψ) (Ideal.span {FF}) z hker_le
  obtain ⟨⟨a0, ⟨_, k0, rfl⟩⟩, ha0⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) (ψ s)
  obtain ⟨e, he⟩ := hψ0 (algebraMap A B0 (f ^ k0))
  set s1 := s * e
  have hψs1 : ψ s1 = algebraMap A B0 a0 := by
    rw [map_mul, ← ha0, show ψ e = algebraMap A B0 (f ^ k0) from he]
    exact IsLocalization.mk'_spec _ _ _
  have heu : IsUnit (ψ e) := by
    rw [show ψ e = algebraMap A B0 (f ^ k0) from he, map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit f).pow _
  have hez : e ∉ z := fun hz => (‹qB.IsPrime›.ne_top) (Ideal.eq_top_of_isUnit_mem _ hz heu)
  have hs1z : s1 ∉ z := ‹z.IsPrime›.mul_notMem hsz hez
  have hs1 : ∀ a ∈ RingHom.ker ψ, s1 * a ∈ Ideal.span {FF} := fun a ha => by
    rw [show s1 * a = e * (s * a) by ring]; exact Ideal.mul_mem_left _ _ (hs a ha)
  have ha0q : a0 ∉ q := by
    intro ha; apply hs1z
    show ψ s1 ∈ qB
    rw [hψs1]; exact Ideal.mem_map_of_mem _ ha
  let S' := Localization.Away s1
  let B := Localization.Away (algebraMap A B0 a0)
  have hB : IsLocalization.Away (f * a0) B := IsLocalization.Away.mul' B0 B f a0
  have : IsLocalization.Away (ψ s1) B := by rw [hψs1]; infer_instance
  let σ : S' →+* B := IsLocalization.Away.map S' B ψ s1
  have hFFker : Ideal.span {FF} ≤ RingHom.ker ψ := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hFF
  refine ⟨f * a0, ‹q.IsPrime›.mul_notMem hfq ha0q, B, inferInstance, inferInstance, hB, S', inferInstance,
    (algebraMap S S').comp (algebraMap P S), ?_, ?_, algebraMap S S' gt, σ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.away_map_surjective ψ hψ0 s1, ?_, ?_⟩
  · have h1 : (algebraMap P S).FormallyEtale := RingHom.formallyEtale_algebraMap.mpr inferInstance
    have h2 : (algebraMap S S').FormallyEtale := RingHom.formallyEtale_algebraMap.mpr
      (Algebra.FormallyEtale.of_isLocalization (Submonoid.powers s1))
    exact h1.comp h2
  · have h1 : (algebraMap P S).FinitePresentation := RingHom.finitePresentation_algebraMap.mpr inferInstance
    have h2 : (algebraMap S S').FinitePresentation := RingHom.finitePresentation_algebraMap.mpr
      (IsLocalization.Away.finitePresentation s1)
    exact h2.comp h1
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.ker_away_map_eq ψ s1 (Ideal.span {FF}) hFFker hs1, Ideal.map_span, Set.image_singleton]
    congr 1
    simp [FF, map_sub, map_mul, map_prod, map_pow, map_natCast]
    rfl
  · intro i
    show IsLocalization.Away.map S' B ψ s1 (algebraMap S S' (algebraMap P S (X (Fin.castAdd d i)))) = _
    rw [IsLocalization.Away.map, IsLocalization.map_eq, hψt, IsScalarTower.algebraMap_apply A B0 B]
    simp [φ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.coordMap]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.StrictNormalCrossingsMonomialGenerator.EtaleCoordinatesOfMonomialEquation
