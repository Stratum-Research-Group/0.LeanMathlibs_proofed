import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.IteratedLocalizations
import Desingularization.FunctorialResolution.AdicRegularityDescent.AwayPolynomialMap
universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.AdicRegularityDescent

section

variable {B : Type u} [CommRing B] (J : Ideal B) (j s : B) (B' : Type u) [CommRing B'] [Algebra B B']
  [IsLocalization.Away s B']

theorem isUnit_algebraMap_center : IsUnit (algebraMap B (Localization.Away (algebraMap B B' j)) j) := by
  rw [IsScalarTower.algebraMap_apply B B' (Localization.Away (algebraMap B B' j)) j]
  exact IsLocalization.Away.algebraMap_isUnit _

noncomputable abbrev awayAlgebraOfBaseChange : Algebra (Localization.Away j) (Localization.Away (algebraMap B B' j)) :=
  (IsLocalization.Away.lift j (isUnit_algebraMap_center j B')).toAlgebra

attribute [local instance] awayAlgebraOfBaseChange

theorem isScalarTower_away_baseChange : IsScalarTower B (Localization.Away j) (Localization.Away (algebraMap B B' j)) := by
  refine IsScalarTower.of_algebraMap_eq fun x => ?_
  exact (IsLocalization.Away.lift_eq j (isUnit_algebraMap_center j B') x).symm

attribute [local instance] isScalarTower_away_baseChange

theorem isLocalization_away_away : IsLocalization.Away (algebraMap B (Localization.Away j) s)
    (Localization.Away (algebraMap B B' j)) := by
  exact IsLocalization.Away.commutes (Localization.Away j) B' (Localization.Away (algebraMap B B' j)) j s

theorem invSelf_image_eq : inverseInTarget j (Localization.Away (algebraMap B B' j)) =
    IsLocalization.Away.invSelf (algebraMap B B' j) := by
  rw [inverseInTarget.eq_1]
  have h1 : algebraMap B (Localization.Away (algebraMap B B' j)) j *
      algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (IsLocalization.Away.invSelf j) = 1 := by
    rw [IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B B' j)) j, ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  have h2 : algebraMap B (Localization.Away (algebraMap B B' j)) j *
      IsLocalization.Away.invSelf (algebraMap B B' j) = 1 := by
    rw [IsScalarTower.algebraMap_apply B B' (Localization.Away (algebraMap B B' j)) j, IsLocalization.Away.mul_invSelf]
  calc _ = (algebraMap B (Localization.Away (algebraMap B B' j)) j * IsLocalization.Away.invSelf (algebraMap B B' j)) *
        algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (IsLocalization.Away.invSelf j) := by
        rw [h2, one_mul]
    _ = _ := by rw [mul_comm (algebraMap B _ j), mul_assoc, h1, mul_one]

theorem chartInclusion_mem_blowupChart (x : blowupChart J j) : chartToTarget J j (Localization.Away (algebraMap B B' j)) x ∈
    (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)).restrictScalars B := by
  have hinv : algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (IsLocalization.Away.invSelf j) =
      IsLocalization.Away.invSelf (algebraMap B B' j) := by
    rw [← invSelf_image_eq j B', inverseInTarget.eq_1]
  have key : blowupChart J j ≤ ((blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)).restrictScalars B).comap
      (IsScalarTower.toAlgHom B (Localization.Away j) (Localization.Away (algebraMap B B' j))) := by
    rw [blowupChart.eq_1 J j, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_comap, Subalgebra.mem_restrictScalars, map_mul, IsScalarTower.coe_toAlgHom',
      ← IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B B' j)), hinv,
      IsScalarTower.algebraMap_apply B B' (Localization.Away (algebraMap B B' j)), blowupChart.eq_1]
    exact Algebra.subset_adjoin ⟨_, Ideal.mem_map_of_mem _ ha, rfl⟩
  exact key x.2

noncomputable abbrev blowupChartAlgebraOfBaseChange : Algebra (blowupChart J j) (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)) :=
  ((chartToTarget J j (Localization.Away (algebraMap B B' j))).codRestrict
    ((blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)).restrictScalars B)
    (chartInclusion_mem_blowupChart J j B')).toRingHom.toAlgebra

attribute [local instance] blowupChartAlgebraOfBaseChange

theorem blowupChartAlgebra_val (x : blowupChart J j) :
    ((algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)) x :
      blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)) : Localization.Away (algebraMap B B' j)) =
      chartToTarget J j (Localization.Away (algebraMap B B' j)) x := rfl

theorem chartInclusion_algebraMap (b : B) : chartToTarget J j (Localization.Away (algebraMap B B' j)) (algebraMap B _ b) =
    algebraMap B (Localization.Away (algebraMap B B' j)) b := by
  exact (chartToTarget J j (Localization.Away (algebraMap B B' j))).commutes b

private theorem algebraMap_algebraMap_blowupChart (b : B) :
    algebraMap (blowupChart J j) (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j))
        (algebraMap B (blowupChart J j) b) =
      algebraMap B' (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)) (algebraMap B B' b) := by
  apply Subtype.ext
  rw [blowupChartAlgebra_val, chartInclusion_algebraMap, Subalgebra.coe_algebraMap,
    ← IsScalarTower.algebraMap_apply]

theorem isLocalization_blowupChart_away : IsLocalization.Away (algebraMap B (blowupChart J j) s)
    (blowupChart (J.map (algebraMap B B')) (algebraMap B B' j)) := by
  have hinv : algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (IsLocalization.Away.invSelf j) =
      IsLocalization.Away.invSelf (algebraMap B B' j) := by
    rw [← invSelf_image_eq j B', inverseInTarget.eq_1]
  have hct : ∀ x : blowupChart J j, chartToTarget J j (Localization.Away (algebraMap B B' j)) x =
      algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (x : Localization.Away j) :=
    fun x => rfl
  have hpow : ∀ n : ℕ, algebraMap B (Localization.Away (algebraMap B B' j)) s ^ n =
      algebraMap B' (Localization.Away (algebraMap B B' j)) (algebraMap B B' (s ^ n)) := by
    intro n
    rw [map_pow, map_pow, ← IsScalarTower.algebraMap_apply]
  have key : ∀ w ∈ blowupChart (J.map (algebraMap B B')) (algebraMap B B' j), ∃ (n : ℕ) (x : blowupChart J j),
      w * algebraMap B (Localization.Away (algebraMap B B' j)) s ^ n =
        chartToTarget J j (Localization.Away (algebraMap B B' j)) x := by
    intro w hw
    rw [blowupChart.eq_1] at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨a', ha', rfl⟩ := hw
      obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, hn⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B').mp ha'
      dsimp only at hn
      have hmem : algebraMap B (Localization.Away j) a * IsLocalization.Away.invSelf j ∈ blowupChart J j := by
        rw [blowupChart.eq_1]
        exact Algebra.subset_adjoin ⟨a, ha, rfl⟩
      refine ⟨n, ⟨_, hmem⟩, ?_⟩
      rw [hct, map_mul, ← IsScalarTower.algebraMap_apply B (Localization.Away j) (Localization.Away (algebraMap B B' j)),
        hinv, hpow, mul_right_comm, ← map_mul, hn, ← IsScalarTower.algebraMap_apply]
    | algebraMap r =>
      obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) r
      dsimp only at hb
      refine ⟨n, algebraMap B _ b, ?_⟩
      rw [chartInclusion_algebraMap, hpow, ← map_mul, hb, ← IsScalarTower.algebraMap_apply]
    | add x y _ _ hx hy =>
      obtain ⟨n₁, x₁, h₁⟩ := hx
      obtain ⟨n₂, x₂, h₂⟩ := hy
      refine ⟨n₁ + n₂, x₁ * algebraMap B _ s ^ n₂ + x₂ * algebraMap B _ s ^ n₁, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, chartInclusion_algebraMap, ← h₁, ← h₂]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n₁, x₁, h₁⟩ := hx
      obtain ⟨n₂, x₂, h₂⟩ := hy
      refine ⟨n₁ + n₂, x₁ * x₂, ?_⟩
      rw [map_mul, ← h₁, ← h₂]
      ring
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · rw [algebraMap_algebraMap_blowupChart]
    exact (IsLocalization.Away.algebraMap_isUnit s).map _
  · intro y
    obtain ⟨n, x, hx⟩ := key y y.2
    refine ⟨n, x, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, blowupChartAlgebra_val, blowupChartAlgebra_val,
      chartInclusion_algebraMap]
    exact hx
  · intro a b hab
    have h' : algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (a : Localization.Away j) =
        algebraMap (Localization.Away j) (Localization.Away (algebraMap B B' j)) (b : Localization.Away j) :=
      congrArg Subtype.val hab
    haveI := isLocalization_away_away j s B'
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      IsLocalization.exists_of_eq (M := Submonoid.powers (algebraMap B (Localization.Away j) s)) h'
    refine ⟨n, Subtype.ext ?_⟩
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Subalgebra.coe_algebraMap]
    exact hn

end

private theorem blowupChart_le_comap_of_mul_unit {R : Type u} [CommRing R] (I : Ideal R) (f g v : R)
    (hfg : f * v = g) (ψ : Localization.Away f →ₐ[R] Localization.Away g) :
    blowupChart I f ≤ (blowupChart I g).comap ψ := by
  have hinv : ψ (IsLocalization.Away.invSelf f) = algebraMap R _ v * IsLocalization.Away.invSelf g := by
    have h1 : ψ (IsLocalization.Away.invSelf f) * algebraMap R (Localization.Away g) f = 1 := by
      rw [← ψ.commutes, ← map_mul, mul_comm, IsLocalization.Away.mul_invSelf, map_one]
    have h2 : algebraMap R (Localization.Away g) f * (algebraMap R _ v * IsLocalization.Away.invSelf g) = 1 := by
      rw [← mul_assoc, ← map_mul, hfg, IsLocalization.Away.mul_invSelf]
    calc _ = ψ (IsLocalization.Away.invSelf f) *
          (algebraMap R (Localization.Away g) f * (algebraMap R _ v * IsLocalization.Away.invSelf g)) := by
          rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [blowupChart.eq_1 I f, Algebra.adjoin_le_iff]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, Subalgebra.mem_comap, map_mul, ψ.commutes, hinv, ← mul_assoc, ← map_mul, blowupChart.eq_1]
  exact Algebra.subset_adjoin ⟨a * v, I.mul_mem_right v ha, rfl⟩

private theorem nonempty_blowupChart_algEquiv_of_mul_unit {R : Type u} [CommRing R] (I : Ideal R) (f g v : R)
    (hv : IsUnit v) (hfg : f * v = g) : Nonempty (blowupChart I f ≃ₐ[R] blowupChart I g) := by
  haveI : IsLocalization.Away g (Localization.Away f) :=
    IsLocalization.Away.of_associated ⟨hv.unit, by rw [IsUnit.unit_spec]; exact hfg⟩
  let φ : Localization.Away f ≃ₐ[R] Localization.Away g :=
    IsLocalization.algEquiv (Submonoid.powers g) (Localization.Away f) (Localization.Away g)
  have hgf : g * ((hv.unit⁻¹ : Rˣ) : R) = f := by
    rw [← hfg, mul_assoc, IsUnit.mul_val_inv, mul_one]
  have le₁ := blowupChart_le_comap_of_mul_unit I f g v hfg φ.toAlgHom
  have le₂ := blowupChart_le_comap_of_mul_unit I g f _ hgf φ.symm.toAlgHom
  exact ⟨AlgEquiv.ofAlgHom
    ((φ.toAlgHom.comp (blowupChart I f).val).codRestrict (blowupChart I g) (fun x => le₁ x.2))
    ((φ.symm.toAlgHom.comp (blowupChart I g).val).codRestrict (blowupChart I f) (fun x => le₂ x.2))
    (AlgHom.ext fun x => Subtype.ext (φ.apply_symm_apply x.1))
    (AlgHom.ext fun x => Subtype.ext (φ.symm_apply_apply x.1))⟩

private theorem isRegularLocalRing_atPrime_of_ringEquiv {A A' : Type u} [CommRing A] [CommRing A'] (e : A ≃+* A')
    (P : Ideal A') [P.IsPrime] (h : IsRegularLocalRing (Localization.AtPrime (P.comap e))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  haveI := h
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.ringEquivOfRingEquiv
    (Localization.AtPrime (P.comap e)) (Localization.AtPrime P) e (e.map_primeCompl_comap_eq P))

private theorem isRegularLocalRing_atPrime_of_isLocalization {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (M : Submonoid R) [IsLocalization M S] (P : Ideal S) [P.IsPrime]
    (h : IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap R S)))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  haveI := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := M)
    (T := Localization.AtPrime P) P
  haveI := h
  exact IsRegularLocalRing.of_ringEquiv (IsLocalization.algEquiv (P.comap (algebraMap R S)).primeCompl
    (Localization.AtPrime (P.comap (algebraMap R S))) (Localization.AtPrime P)).toRingEquiv

theorem regularOverBlowup_away {B : Type u} [CommRing B] (s : B) (B' : Type u) [CommRing B'] [Algebra B B']
    [IsLocalization.Away s B'] (J : Ideal B) (T : B) (h : RegularOverParameter J T) :
    RegularOverParameter (J.map (algebraMap B B')) (algebraMap B B' T) := by
  intro j' hj' Q' hQ'
  obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B').mp hj'
  dsimp only at hm
  have hu : IsUnit (algebraMap B B' (s ^ n)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit s).pow n
  obtain ⟨e⟩ := nonempty_blowupChart_algEquiv_of_mul_unit (J.map (algebraMap B B')) j' (algebraMap B B' a) _ hu hm
  letI := awayAlgebraOfBaseChange a B'
  haveI := isScalarTower_away_baseChange a B'
  letI := blowupChartAlgebraOfBaseChange J a B'
  haveI := isLocalization_blowupChart_away J a s B'
  refine isRegularLocalRing_atPrime_of_ringEquiv e.symm.toRingEquiv Q'.asIdeal ?_
  haveI hP : (Q'.asIdeal.comap e.symm.toRingEquiv).IsPrime := Ideal.comap_isPrime _ _
  refine isRegularLocalRing_atPrime_of_isLocalization (Submonoid.powers (algebraMap B (blowupChart J a) s))
    (Q'.asIdeal.comap e.symm.toRingEquiv) ?_
  haveI hP' : ((Q'.asIdeal.comap e.symm.toRingEquiv).comap
      (algebraMap (blowupChart J a) (blowupChart (J.map (algebraMap B B')) (algebraMap B B' a)))).IsPrime :=
    Ideal.comap_isPrime _ _
  refine h a ha ⟨_, hP'⟩ ?_
  show e.symm (algebraMap (blowupChart J a) _ (algebraMap B (blowupChart J a) T)) ∈ Q'.asIdeal
  rw [algebraMap_algebraMap_blowupChart, AlgEquiv.commutes]
  exact hQ'

section

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] (b : B) {σZ : Type} (s : MvPolynomial σZ k)

noncomputable abbrev localizedCoefficientsMap : AwayMvPolynomial k B σZ s →+* AwayMvPolynomial k (Localization.Away b) σZ s :=
  awayMvPolynomialMap (IsScalarTower.toAlgHom k B (Localization.Away b)) s

theorem localizedCoefficientsMap_algebraMap (p : MvPolynomial σZ B) :
    localizedCoefficientsMap b s (algebraMap _ _ p) = algebraMap _ _ (MvPolynomial.map (algebraMap B (Localization.Away b)) p) := by
  exact awayMvPolynomialMap_algebraMap (IsScalarTower.toAlgHom k B (Localization.Away b)) s p

theorem regularOverBlowup_localization_map (JB : Ideal (AwayMvPolynomial k B σZ s)) (T : AwayMvPolynomial k B σZ s) (h : RegularOverParameter JB T) :
    RegularOverParameter (JB.map (localizedCoefficientsMap b s)) (localizedCoefficientsMap b s T) := by
  letI : Algebra (MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b)) := MvPolynomial.algebraMvPolynomial
  letI : Algebra (AwayMvPolynomial k B σZ s) (AwayMvPolynomial k (Localization.Away b) σZ s) :=
    (localizedCoefficientsMap b s).toAlgebra
  haveI : IsScalarTower (MvPolynomial σZ B) (AwayMvPolynomial k B σZ s)
      (AwayMvPolynomial k (Localization.Away b) σZ s) := by
    refine IsScalarTower.of_algebraMap_eq fun p => ?_
    rw [IsScalarTower.algebraMap_apply (MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b))
      (AwayMvPolynomial k (Localization.Away b) σZ s) p]
    exact (localizedCoefficientsMap_algebraMap b s p).symm
  haveI : IsLocalization.Away (MvPolynomial.C b : MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b)) := by
    have := MvPolynomial.isLocalization (σ := σZ) (Submonoid.powers b) (Localization.Away b)
    rwa [Submonoid.map_powers] at this
  haveI : IsLocalization.Away (algebraMap (MvPolynomial σZ B) (MvPolynomial σZ (Localization.Away b))
      (MvPolynomial.map (algebraMap k B) s)) (AwayMvPolynomial k (Localization.Away b) σZ s) :=
    isLocalization_away_map_map (IsScalarTower.toAlgHom k B (Localization.Away b)) s
  haveI : IsLocalization.Away (algebraMap (MvPolynomial σZ B) (AwayMvPolynomial k B σZ s) (MvPolynomial.C b))
      (AwayMvPolynomial k (Localization.Away b) σZ s) :=
    IsLocalization.Away.commutes (AwayMvPolynomial k B σZ s) (MvPolynomial σZ (Localization.Away b))
      (AwayMvPolynomial k (Localization.Away b) σZ s) (MvPolynomial.map (algebraMap k B) s) (MvPolynomial.C b)
  exact regularOverBlowup_away (algebraMap (MvPolynomial σZ B) (AwayMvPolynomial k B σZ s) (MvPolynomial.C b)) _ JB T h

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity
