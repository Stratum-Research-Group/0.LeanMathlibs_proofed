import LargeCharacteristic.Excellent.Descent.DescentTheorem
import LargeCharacteristic.CharZero.Defs
import LargeCharacteristic.CharZero.FormalFibreCompletion
import LargeCharacteristic.CharZero.ClassDDSemicontinuity
import LargeCharacteristic.CharZero.ClassDDBaseChange
import LargeCharacteristic.CharZero.ExcDescentCompletion

noncomputable section

universe u

open IsLocalRing LargeCharacteristic.Descent

namespace LargeCharacteristic.CharZero

private theorem excDescentStep_exists_completion_map {A B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
    ∃ θ : AdicCompletion (maximalIdeal A) A →+* AdicCompletion (maximalIdeal B) B,
      θ.comp (algebraMap A _) = (algebraMap B _).comp ρ := by
  have hmax : (maximalIdeal A).map ρ ≤ maximalIdeal B := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (mem_maximalIdeal _).mpr fun h => (mem_maximalIdeal x).mp hx (isUnit_of_map_unit ρ x h)
  have hle : ∀ n : ℕ, maximalIdeal A ^ n ≤ (maximalIdeal B ^ n).comap ρ := fun n => by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
    exact Ideal.pow_right_mono hmax n
  let f : (n : ℕ) → AdicCompletion (maximalIdeal A) A →+* B ⧸ maximalIdeal B ^ n := fun n =>
    (Ideal.quotientMap (maximalIdeal B ^ n) ρ (hle n)).comp
      (AdicCompletion.evalₐ (maximalIdeal A) n : AdicCompletion (maximalIdeal A) A →+* _)
  have hf : ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorPow (maximalIdeal B) hmn).comp (f n) = f m := by
    intro m n hmn
    refine RingHom.ext fun x => ?_
    obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective (maximalIdeal A) A x
    have hs : s.val m - s.val n ∈ maximalIdeal A ^ m := by
      have h := SModEq.sub_mem.mp (s.property hmn)
      simpa [smul_eq_mul, Ideal.mul_top] using h
    have h2 : ρ (s.val n) - ρ (s.val m) ∈ maximalIdeal B ^ m := by
      have h := hle m hs
      rw [Ideal.mem_comap, map_sub] at h
      simpa [neg_sub] using (maximalIdeal B ^ m).neg_mem h
    simp only [f, RingHom.comp_apply, AlgHom.coe_toRingHom, AdicCompletion.evalₐ_mk,
      Ideal.quotientMap_mk, Ideal.Quotient.factor_mk]
    exact Ideal.Quotient.eq.mpr h2
  refine ⟨AdicCompletion.liftRingHom (maximalIdeal B) f hf, RingHom.ext fun a => ?_⟩
  simp only [RingHom.comp_apply]
  apply AdicCompletion.ext_evalₐ
  intro n
  simp [f, AdicCompletion.algebraMap_apply]

variable {k : Type u} [Field k] [CharZero k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

omit [CharZero k] in

private theorem excDescentStep_infinite_residueField {R : Type*} [CommRing R] [IsLocalRing R]
    (ψ : O →+* R) (s : O) (hs : ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g)) :
    Infinite (ResidueField R) := by
  let F : Polynomial k →+* ResidueField R :=
    (residue R).comp (ψ.comp (Polynomial.aeval s : Polynomial k →ₐ[k] O).toRingHom)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    by_contra h0
    have hu : IsUnit (F q) := ((hs q h0).map ψ).map (residue R)
    rw [hq] at hu
    exact not_isUnit_zero hu
  exact Infinite.of_injective F hF

omit [IsLocalRing O] [IsNoetherianRing O] [Algebra k O] in

private theorem excDescentStep_charZero {R : Type*} [CommRing R] [Nontrivial R] (f : k →+* R) :
    CharZero R := by
  let := f.toAlgebra
  exact charZero_of_injective_algebraMap f.injective

private theorem excDescentStep_dim_completion_lt (hO : Excellent.ExcLocal k d O) :
    ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
  rw [completion_ringKrullDim O]
  exact lt_of_le_of_lt hO.dim_le (by exact_mod_cast (by omega : d + 1 < d + 2))

theorem comap_eq_of_mem_minimalPrimes (hO : Excellent.ExcLocal k d O)
    (y : Ideal O) [y.IsPrime]
    (y' : Ideal (Completion O)) (hy' : y' ∈ (y.map (algebraMap O (Completion O))).minimalPrimes) :
    y'.comap (algebraMap O (Completion O)) = y :=
  formalFibreZero_comap_eq y y' hy'

theorem centre_isPrime (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O) :
    (centre g O).IsPrime := by
  have : CharZero (ResidueField (Completion O)) :=
    excDescentStep_charZero ((residue (Completion O)).comp (algebraMap k (Completion O)))
  have hP := CharZero.ClassDD.pStar_isPrime (CharZero.isClassDD_completion hO) g hg
    (excDescentStep_dim_completion_lt hO)
  exact Ideal.IsPrime.comap _

theorem comparison_step (g : Gauge (d + 2)) (hg : GoodLarge g) (hO : Excellent.ExcLocal k d O)
    (y₁ : Ideal O) [y₁.IsPrime] (hy₁ : ringKrullDim (O ⧸ y₁) = 1)
    (y' : Ideal (Completion O)) [y'.IsPrime]
    (hy' : y' ∈ (y₁.map (algebraMap O (Completion O))).minimalPrimes)
    (hc : y'.comap (algebraMap O (Completion O)) = y₁)
    (hdesc₁ : DescentAt g (Localization.AtPrime y₁)) :
    io g O ≤ io g (Localization.AtPrime y₁) ∧
      (io g (Localization.AtPrime y₁) = io g O ↔ ClassDD.pStar (Completion O) g ≤ y') ∧
      (ClassDD.pStar (Completion O) g ≤ y' →
        (∀ a : ℝ, 0 < a → a ≤ 1 →
          (ideal g (Localization.AtPrime y₁) a).map
              (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) =
            (ClassDD.dIdeal (Completion O) g a).map
              (algebraMap (Completion O) (Localization.AtPrime y'))) ∧
        (centre g (Localization.AtPrime y₁)).map
            (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm) =
          (ClassDD.pStar (Completion O) g).map
            (algebraMap (Completion O) (Localization.AtPrime y'))) := by
  classical
  have : IsNoetherianRing (Completion O) := completion_isNoetherianRing O
  have hD : IsClassDD (Completion O) := CharZero.isClassDD_completion hO
  have : CharZero (ResidueField (Completion O)) :=
    excDescentStep_charZero ((residue (Completion O)).comp (algebraMap k (Completion O)))
  have hdimD := excDescentStep_dim_completion_lt hO

  have hy'dim : ringKrullDim (Completion O ⧸ y') = 1 :=
    formalFibreZero_ringKrullDim_quotient y₁ hy₁ y' hy'
  obtain ⟨s, hs⟩ := hO.infinite_field
  have hinf : Infinite (ResidueField (Localization.AtPrime y')) :=
    excDescentStep_infinite_residueField
      ((algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap O (Completion O))) s hs

  have : IsNoetherianRing (Localization.AtPrime y') :=
    IsLocalization.isNoetherianRing y'.primeCompl _ inferInstance
  have : IsNoetherianRing (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y')) := completion_isNoetherianRing (Localization.AtPrime y')
  have : CharZero (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y'))) :=
    excDescentStep_charZero ((residue _).comp ((algebraMap (Localization.AtPrime y') _).comp
      ((algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap k (Completion O)))))
  have hdim₂ : ringKrullDim (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y')) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim (Localization.AtPrime y'),
      IsLocalization.AtPrime.ringKrullDim_eq_height y' (Localization.AtPrime y')]
    exact lt_of_le_of_lt Ideal.height_le_ringKrullDim_of_isPrime hdimD
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y')
  obtain ⟨hD₂, hle, hiff, himp⟩ := CharZero.ClassDD.sc1 hD g hg hdimD y' hy'dim hinf hι₂

  have hO₁ : Excellent.ExcLocal k d (Localization.AtPrime y₁) :=
    Excellent.Descent.eftLocal_localization hO y₁
  have hD₁ : IsClassDD (Completion (Localization.AtPrime y₁)) := CharZero.isClassDD_completion hO₁
  have : CharZero (ResidueField (Completion (Localization.AtPrime y₁))) :=
    excDescentStep_charZero ((residue _).comp (algebraMap k _))
  have hdim₁ := excDescentStep_dim_completion_lt hO₁
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y₁)

  have hflatρ := formalFibreZero_flat y₁ y' hc
  have hS := formalFibreZero_closedFibre_isRegularLocalRing hO.excellent.2.1 y₁ y' hc
  obtain ⟨θ, hθ⟩ := excDescentStep_exists_completion_map
    (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm)
  have hιid : LocalInvariant.IsLocalCompletion (RingHom.id (AdicCompletion
      (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) :=
    ⟨hι₂.isAdicComplete, fun n => Ideal.comap_id _, fun n x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨a, rfl⟩⟩
  have hflat : ((RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y'))).comp (formalFibreZeroMap y₁ y' hc)).Flat := by
    rw [RingHom.id_comp]
    exact hflatρ
  have hθ' : θ.comp (algebraMap (Localization.AtPrime y₁) (Completion (Localization.AtPrime y₁))) =
      (RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
        (Localization.AtPrime y'))).comp (formalFibreZeroMap y₁ y' hc) := by
    rw [RingHom.id_comp]
    exact hθ
  obtain ⟨hio, hdI, hpS⟩ := CharZero.ClassDD.io_eq_of_fs hD₁ hD₂ g hg hdim₁ hdim₂
    (formalFibreZeroMap y₁ y' hc) hι₁ hιid hflat hθ' hS
  have e0 : io g O = ClassDD.io (Completion O) g := rfl
  have e1 : io g (Localization.AtPrime y₁) = ClassDD.io (Completion (Localization.AtPrime y₁)) g :=
    rfl

  have hinj : ∀ I J : Ideal (Localization.AtPrime y'),
      I.map (algebraMap (Localization.AtPrime y') (AdicCompletion
        (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) =
      J.map (algebraMap (Localization.AtPrime y') (AdicCompletion
        (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) → I = J := by
    intro I J h
    rw [← flatLocal_comap_map_eq (B := AdicCompletion (maximalIdeal (Localization.AtPrime y'))
        (Localization.AtPrime y')) I,
      ← flatLocal_comap_map_eq (B := AdicCompletion (maximalIdeal (Localization.AtPrime y'))
        (Localization.AtPrime y')) J, h]
  refine ⟨?_, ?_, fun hP => ?_⟩
  · rw [e0, e1, ← hio]
    exact hle
  · rw [e0, e1, ← hio]
    exact hiff
  · obtain ⟨hdD₂, hpD₂⟩ := himp (hiff.mpr hP)
    refine ⟨fun a ha ha' => hinj _ _ ?_, hinj _ _ ?_⟩
    · rw [Ideal.map_map, Ideal.map_map, ← hθ, ← Ideal.map_map, hdesc₁.map_ideal a ha ha',
        ← hdI a ha ha', hdD₂ a ha ha']
    · rw [Ideal.map_map, Ideal.map_map, ← hθ, ← Ideal.map_map, hdesc₁.map_centre, ← hpS, hpD₂]

end LargeCharacteristic.CharZero

end
