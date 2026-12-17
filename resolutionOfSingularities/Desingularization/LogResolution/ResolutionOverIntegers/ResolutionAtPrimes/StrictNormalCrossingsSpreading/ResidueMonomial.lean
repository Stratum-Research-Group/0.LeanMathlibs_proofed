import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.FaceDerivation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations

variable {Λ : Type u} [CommRing Λ] {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {c : ℕ}

theorem toricMonomial_add (a b : Q) : toricMonomial Λ Q c (a + b) = toricMonomial Λ Q c a * toricMonomial Λ Q c b := by
  unfold toricMonomial
  rw [← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem toricMonomial_zero : toricMonomial Λ Q c 0 = 1 := by
  show MvPolynomial.C (AddMonoidAlgebra.single (0 : Q) 1) = 1
  rw [← AddMonoidAlgebra.one_def, map_one]

variable (Λ Q c) in
noncomputable def residueMonomial (𝔭 : Ideal (ToricPolynomialRing Λ Q c)) [𝔭.IsPrime] (q : Fin r → ℤ) :
    IsLocalRing.ResidueField (Localization.AtPrime 𝔭) := by
  classical
  exact if hq : q ∈ Q then
    IsLocalRing.residue _ (algebraMap _ (Localization.AtPrime 𝔭) (toricMonomial Λ Q c ⟨q, hq⟩)) else 0

variable {𝔭 : Ideal (ToricPolynomialRing Λ Q c)} [𝔭.IsPrime]

theorem residueMonomial_eq_residue {q : Fin r → ℤ} (hq : q ∈ Q) :
    residueMonomial Λ Q c 𝔭 q = IsLocalRing.residue _ (algebraMap _ (Localization.AtPrime 𝔭) (toricMonomial Λ Q c ⟨q, hq⟩)) := by
  classical
  unfold residueMonomial
  rw [dif_pos hq]

theorem residueMonomial_add : ∀ a ∈ Q, ∀ b ∈ Q, residueMonomial Λ Q c 𝔭 (a + b) = residueMonomial Λ Q c 𝔭 a * residueMonomial Λ Q c 𝔭 b := by
  intro a ha b hb
  rw [residueMonomial_eq_residue ha, residueMonomial_eq_residue hb, residueMonomial_eq_residue (Q.add_mem ha hb)]
  have e : (⟨a + b, Q.add_mem ha hb⟩ : Q) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
  rw [e, toricMonomial_add, map_mul, map_mul]

theorem residueMonomial_zero : residueMonomial Λ Q c 𝔭 0 = 1 := by
  rw [residueMonomial_eq_residue Q.zero_mem]
  have e : (⟨0, Q.zero_mem⟩ : Q) = 0 := rfl
  rw [e, toricMonomial_zero, map_one, map_one]

theorem residueMonomial_eq_zero_iff {q : Fin r → ℤ} (hq : q ∈ Q) : residueMonomial Λ Q c 𝔭 q = 0 ↔ toricMonomial Λ Q c ⟨q, hq⟩ ∈ 𝔭 := by
  rw [residueMonomial_eq_residue hq, IsLocalRing.residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭]

set_option maxHeartbeats 600000 in
theorem exists_ringHom_dualNumber_of_derivation (δ : (Fin r → ℤ) → IsLocalRing.ResidueField (Localization.AtPrime 𝔭))
    (hδ : ∀ a ∈ Q, ∀ b ∈ Q, δ (a + b) = residueMonomial Λ Q c 𝔭 a * δ b + residueMonomial Λ Q c 𝔭 b * δ a) :
    ∃ Φ : Localization.AtPrime 𝔭 →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)),
      (∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) ^ 2, Φ x = 0) ∧
      ∀ (q : Fin r → ℤ) (hq : q ∈ Q), Φ (algebraMap _ _ (toricMonomial Λ Q c ⟨q, hq⟩)) =
        TrivSqZeroExt.inl (residueMonomial Λ Q c 𝔭 q) + TrivSqZeroExt.inr (δ q) := by
  classical
  set ρ : ToricPolynomialRing Λ Q c →+* (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) := (IsLocalRing.residue _).comp (algebraMap _ (Localization.AtPrime 𝔭)) with hρ
  have hδ0 : δ 0 = 0 := by
    have h1 := hδ 0 Q.zero_mem 0 Q.zero_mem
    rw [add_zero, residueMonomial_zero, one_mul] at h1
    linear_combination -h1
  let g : Multiplicative Q →* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) :=
    { toFun := fun q => TrivSqZeroExt.inl (residueMonomial Λ Q c 𝔭 ((Multiplicative.toAdd q : Q) : Fin r → ℤ)) +
        TrivSqZeroExt.inr (δ ((Multiplicative.toAdd q : Q) : Fin r → ℤ))
      map_one' := by
        show TrivSqZeroExt.inl (residueMonomial Λ Q c 𝔭 0) + TrivSqZeroExt.inr (δ 0) = 1
        rw [residueMonomial_zero, hδ0, TrivSqZeroExt.inr_zero, add_zero, TrivSqZeroExt.inl_one]
      map_mul' := fun a b => by
        have e : ((Multiplicative.toAdd (a * b) : Q) : Fin r → ℤ) =
            ((Multiplicative.toAdd a : Q) : Fin r → ℤ) + ((Multiplicative.toAdd b : Q) : Fin r → ℤ) := rfl
        rw [e]
        refine TrivSqZeroExt.ext ?_ ?_
        · simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
            TrivSqZeroExt.fst_mul]
          exact residueMonomial_add _ (Multiplicative.toAdd a).2 _ (Multiplicative.toAdd b).2
        · simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
          rw [hδ _ (Multiplicative.toAdd a).2 _ (Multiplicative.toAdd b).2]
          ring }
  have hg : ∀ q : Q, g (Multiplicative.ofAdd q) =
      TrivSqZeroExt.inl (residueMonomial Λ Q c 𝔭 (q : Fin r → ℤ)) + TrivSqZeroExt.inr (δ q) := fun _ => rfl
  let f : Λ →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) := (TrivSqZeroExt.inlHom (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))).comp (ρ.comp (algebraMap Λ (ToricPolynomialRing Λ Q c)))
  let ψ : AddMonoidAlgebra Λ Q →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) := AddMonoidAlgebra.liftNCRingHom f g (fun _ _ => Commute.all _ _)
  have hψq : ∀ q : Q, ψ (AddMonoidAlgebra.single q 1) = g (Multiplicative.ofAdd q) := by
    intro q
    show AddMonoidAlgebra.liftNC f.toAddMonoidHom g (AddMonoidAlgebra.single q 1) = _
    rw [AddMonoidAlgebra.liftNC_single]
    simp
  have hψ0 : ∀ b : Λ, ψ (AddMonoidAlgebra.single 0 b) = f b := by
    intro b
    show AddMonoidAlgebra.liftNC f.toAddMonoidHom g (AddMonoidAlgebra.single 0 b) = _
    rw [AddMonoidAlgebra.liftNC_single]
    simp
  let Φ : ToricPolynomialRing Λ Q c →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) :=
    MvPolynomial.eval₂Hom ψ (fun i => TrivSqZeroExt.inl (ρ (MvPolynomial.X i)))
  have hΦq : ∀ q : Q, Φ (toricMonomial Λ Q c q) = g (Multiplicative.ofAdd q) := by
    intro q
    show MvPolynomial.eval₂Hom ψ _ (MvPolynomial.C (AddMonoidAlgebra.single q 1)) = _
    rw [MvPolynomial.eval₂Hom_C, hψq]
  let fst : DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) →+* (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) := (TrivSqZeroExt.fstHom (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) (IsLocalRing.ResidueField (Localization.AtPrime 𝔭))).toRingHom
  have hfstv : ∀ x, fst x = TrivSqZeroExt.fst x := fun _ => rfl
  have hfst : fst.comp Φ = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      have hA : fst.comp ψ = ρ.comp MvPolynomial.C := by
        apply AddMonoidAlgebra.ringHom_ext
        · intro b
          show fst (ψ (AddMonoidAlgebra.single 0 b)) = ρ (MvPolynomial.C (AddMonoidAlgebra.single 0 b))
          rw [hψ0]
          rfl
        · intro q
          show fst (ψ (AddMonoidAlgebra.single q 1)) = ρ (MvPolynomial.C (AddMonoidAlgebra.single q 1))
          rw [hψq, hg, hfstv, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
            residueMonomial_eq_residue q.2]
          rfl
      have h2 := RingHom.congr_fun hA a
      show fst (MvPolynomial.eval₂Hom ψ _ (MvPolynomial.C a)) = _
      rw [MvPolynomial.eval₂Hom_C]
      exact h2
    · intro i
      show fst (MvPolynomial.eval₂Hom ψ _ (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      rfl
  have hunits : ∀ s : 𝔭.primeCompl, IsUnit (Φ s) := by
    intro s
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, ← hfstv, ← RingHom.comp_apply, hfst, isUnit_iff_ne_zero]
    show IsLocalRing.residue _ (algebraMap _ (Localization.AtPrime 𝔭) (s : ToricPolynomialRing Λ Q c)) ≠ 0
    rw [Ne, IsLocalRing.residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime 𝔭) 𝔭]
    exact s.2
  let Ψ : Localization.AtPrime 𝔭 →+* DualNumber (IsLocalRing.ResidueField (Localization.AtPrime 𝔭)) :=
    IsLocalization.lift (M := 𝔭.primeCompl) (S := Localization.AtPrime 𝔭) hunits
  have hΨ : ∀ x, Ψ (algebraMap _ _ x) = Φ x := fun x => IsLocalization.lift_eq hunits x
  have hfst' : fst.comp Ψ = IsLocalRing.residue _ := by
    apply IsLocalization.ringHom_ext 𝔭.primeCompl
    refine RingHom.ext fun x => ?_
    show fst (Ψ (algebraMap _ _ x)) = _
    rw [hΨ, ← RingHom.comp_apply, hfst]
  have hm : ∀ a ∈ IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭), TrivSqZeroExt.fst (Ψ a) = 0 := by
    intro a ha
    rw [← hfstv, ← RingHom.comp_apply, hfst']
    exact (IsLocalRing.residue_eq_zero_iff a).2 ha
  have hsq : IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭) * IsLocalRing.maximalIdeal (Localization.AtPrime 𝔭)
      ≤ RingHom.ker Ψ := by
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    rw [RingHom.mem_ker, map_mul]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_mul, hm a ha, zero_mul, TrivSqZeroExt.fst_zero]
    · rw [DualNumber.snd_mul, hm a ha, hm b hb, zero_mul, mul_zero, add_zero, TrivSqZeroExt.snd_zero]
  refine ⟨Ψ, fun x hx => ?_, fun q hq => ?_⟩
  · rw [pow_two] at hx
    exact (RingHom.mem_ker).1 (hsq hx)
  · rw [hΨ, hΦq]
    rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FaceDerivations
