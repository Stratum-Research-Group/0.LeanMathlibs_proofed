import LargeCharacteristic.Excellent.Descent.Localize
import LargeCharacteristic.Excellent.Descent.Completion
import LargeCharacteristic.LocalInvariant.BaseChangeSemicontinuity
import LargeCharacteristic.Excellent.FormalFibre
import LargeCharacteristic.Foundations.Dimension
import LargeCharacteristic.Foundations.CompleteLocal

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

open IsLocalRing LargeCharacteristic.Descent

universe u

section Aux

private theorem step_exists_completion_map {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B]
    [IsLocalRing B] (ρ : A →+* B) [IsLocalHom ρ] :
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

private theorem step_natCast_lt {a b : ℕ} (h : a < b) : (a : WithBot ℕ∞) < b := by
  exact_mod_cast h

private def step_derivationCongr {S : Type*} [CommRing S] (inst₁ inst₂ : Algebra ℤ S)
    (D : @Derivation ℤ S S _ _ _ inst₁ _ _) : @Derivation ℤ S S _ _ _ inst₂ _ _ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  exact D

private theorem step_derivationCongr_apply {S : Type*} [CommRing S] (inst₁ inst₂ : Algebra ℤ S)
    (D : @Derivation ℤ S S _ _ _ inst₁ _ _) (x : S) : step_derivationCongr inst₁ inst₂ D x = D x := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _
  rfl

end Aux

variable {k : Type u} [Field k] {d : ℕ}
  {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra k O]

section Aux2

variable (k) {p : ℕ} [Fact p.Prime] [CharP k p]

private theorem step_charP_residueField {R : Type*} [CommRing R] [IsLocalRing R] (f : k →+* R) :
    CharP (ResidueField R) p :=
  charP_of_injective_ringHom ((residue R).comp f).injective p

private theorem step_charP {R : Type*} [CommRing R] [Nontrivial R] (f : k →+* R) : CharP R p :=
  charP_of_injective_ringHom f.injective p

variable {k}

private theorem step_infinite_residueField {R : Type*} [CommRing R] [IsLocalRing R] (ψ : O →+* R)
    (s : O) (hs : ∀ g : Polynomial k, g ≠ 0 → IsUnit (Polynomial.aeval s g)) :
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

private theorem step_dim_completion_lt (hO : ExcLocal k d O) [CharP O p] :
    ringKrullDim (Completion O) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
  rw [completion_ringKrullDim O p]
  exact lt_of_le_of_lt hO.dim_le (step_natCast_lt (by omega))

end Aux2

theorem comap_eq_of_mem_minimalPrimes (p : ℕ) [Fact p.Prime] [CharP k p] (hO : ExcLocal k d O)
    (y : Ideal O) [y.IsPrime]
    (y' : Ideal (Completion O)) (hy' : y' ∈ (y.map (algebraMap O (Completion O))).minimalPrimes) :
    y'.comap (algebraMap O (Completion O)) = y := by
  have : IsDomain O := hO.isDomain
  have : CharP O p := step_charP k (algebraMap k O)
  have : IsNoetherianRing (Completion O) := completion_isNoetherianRing O p
  have hass : y' ∈ associatedPrimes (Completion O)
      (Completion O ⧸ y.map (algebraMap O (Completion O))) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rwa [Ideal.annihilator_quotient]
  exact (excFormalFibre_associatedPrimes hO.excellent y y' hass).2.1

variable {p : ℕ} [Fact p.Prime] [CharP k p]

theorem centre_isPrime (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O) :
    (centre g O).IsPrime := by
  have : CharP O p := step_charP k (algebraMap k O)
  have : CharP (ResidueField (Completion O)) p :=
    step_charP_residueField k (algebraMap k (Completion O))
  have hP := ClassDD.pStar_isPrime (isClassDD_completion p hO) g hg (step_dim_completion_lt hO)
  exact Ideal.IsPrime.comap _

theorem comparison_step (g : Gauge (d + 2)) (hg : g.Good p) (hO : ExcLocal k d O)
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
  have : IsDomain O := hO.isDomain
  have : CharP O p := step_charP k (algebraMap k O)
  have : IsNoetherianRing (Completion O) := completion_isNoetherianRing O p
  have hD : IsClassDD (Completion O) := isClassDD_completion p hO
  have : CharP (ResidueField (Completion O)) p :=
    step_charP_residueField k (algebraMap k (Completion O))
  have hdimD := step_dim_completion_lt hO

  have hass : y' ∈ associatedPrimes (Completion O)
      (Completion O ⧸ y₁.map (algebraMap O (Completion O))) := by
    apply Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes
    rwa [Ideal.annihilator_quotient]
  have hy'dim : ringKrullDim (Completion O ⧸ y') = 1 := by
    rw [(excFormalFibre_associatedPrimes hO.excellent y₁ y' hass).2.2, hy₁]
  obtain ⟨s, hs⟩ := hO.infinite_field
  have hinf : Infinite (ResidueField (Localization.AtPrime y')) :=
    step_infinite_residueField
      ((algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap O (Completion O))) s hs

  have : CharP (Localization.AtPrime y') p :=
    step_charP k ((algebraMap (Completion O) (Localization.AtPrime y')).comp
      (algebraMap k (Completion O)))
  have : IsNoetherianRing (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y')) := completion_isNoetherianRing (Localization.AtPrime y') p
  have : CharP (ResidueField (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y'))) p :=
    step_charP_residueField k ((algebraMap (Localization.AtPrime y') _).comp
      ((algebraMap (Completion O) (Localization.AtPrime y')).comp (algebraMap k (Completion O))))
  have hdim₂ : ringKrullDim (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y')) < ((d + 2 : ℕ) : WithBot ℕ∞) := by
    rw [completion_ringKrullDim (Localization.AtPrime y') p,
      IsLocalization.AtPrime.ringKrullDim_eq_height y' (Localization.AtPrime y')]
    exact lt_of_le_of_lt Ideal.height_le_ringKrullDim_of_isPrime hdimD
  have hι₂ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y')
  obtain ⟨hD₂, hle, hiff, himp⟩ := ClassDD.sc1 hD g hg hdimD y' hy'dim hinf hι₂

  have hO₁ : ExcLocal k d (Localization.AtPrime y₁) := eftLocal_localization hO y₁
  have : CharP (Localization.AtPrime y₁) p := step_charP k (algebraMap k _)
  have hD₁ : IsClassDD (Completion (Localization.AtPrime y₁)) := isClassDD_completion p hO₁
  have : CharP (ResidueField (Completion (Localization.AtPrime y₁))) p :=
    step_charP_residueField k (algebraMap k _)
  have hdim₁ := step_dim_completion_lt hO₁
  have hι₁ := LocalInvariant.isLocalCompletion_adicCompletion (Localization.AtPrime y₁)

  obtain ⟨hflatρ, hS, B, hB, dd, hdd⟩ := excFormalFibre_fs (p := p) hO.excellent y₁ y' hc
  obtain ⟨θ, hθ⟩ := step_exists_completion_map
    (Localization.localRingHom y₁ y' (algebraMap O (Completion O)) hc.symm)
  have hιid : LocalInvariant.IsLocalCompletion (RingHom.id (AdicCompletion
      (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) :=
    ⟨hι₂.isAdicComplete, fun n => Ideal.comap_id _, fun n x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨a, rfl⟩⟩
  have hflat : ((RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
      (Localization.AtPrime y'))).comp (excFormalFibreMap y₁ y' hc)).Flat := by
    rw [RingHom.id_comp]
    exact hflatρ
  have hθ' : θ.comp (algebraMap (Localization.AtPrime y₁) (Completion (Localization.AtPrime y₁))) =
      (RingHom.id (AdicCompletion (maximalIdeal (Localization.AtPrime y'))
        (Localization.AtPrime y'))).comp (excFormalFibreMap y₁ y' hc) := by
    rw [RingHom.id_comp]
    exact hθ
  obtain ⟨hio, hdI, hpS⟩ := ClassDD.io_eq_of_fs hD₁ hD₂ g hg hdim₁ hdim₂
    (excFormalFibreMap y₁ y' hc) hι₁ hιid hflat hθ' hS
    (fun i : B => (i : Localization.AtPrime y₁)) hB
    (fun i => step_derivationCongr _ _ (dd i))
    (fun i j => by rw [step_derivationCongr_apply]; simpa [Subtype.ext_iff] using hdd i j)
  have e0 : io g O = ClassDD.io (Completion O) g := rfl
  have e1 : io g (Localization.AtPrime y₁) = ClassDD.io (Completion (Localization.AtPrime y₁)) g :=
    rfl

  have hinj : ∀ I J : Ideal (Localization.AtPrime y'),
      I.map (algebraMap (Localization.AtPrime y') (AdicCompletion
        (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) =
      J.map (algebraMap (Localization.AtPrime y') (AdicCompletion
        (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) → I = J := by
    intro I J h
    have : IsLocalHom (algebraMap (Localization.AtPrime y') (AdicCompletion
      (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) := inferInstance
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

end Descent

end LargeCharacteristic.Excellent

end
