import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CoefficientDerivations
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.UnitJacobianMinorExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction

universe u

theorem exists_common_denominator_residueField {A : Type u} [CommRing A] (Q : Ideal A) [Q.IsPrime] {c : ℕ}
    (x : Fin c → IsLocalRing.ResidueField (Localization.AtPrime Q)) :
    ∃ l : Fin c → A, ∃ B : A, B ∉ Q ∧ ∀ k, (algebraMap (Localization.AtPrime Q) _ (algebraMap A _ (l k))) =
      x k * algebraMap (Localization.AtPrime Q) _ (algebraMap A _ B) := by
  classical
  let P := Localization.AtPrime Q
  let ι : A →+* IsLocalRing.ResidueField P := (algebraMap P _).comp (algebraMap A P)
  have hd1 : ∀ k, ∃ a b : A, b ∉ Q ∧ x k * ι b = ι a := by
    intro k
    obtain ⟨y, hy⟩ := IsLocalRing.residue_surjective (x k)
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective Q.primeCompl y
    refine ⟨a, b, b.2, ?_⟩
    rw [← hy]
    show IsLocalRing.residue P _ * IsLocalRing.residue P (algebraMap A P b) = IsLocalRing.residue P (algebraMap A P a)
    rw [← map_mul, IsLocalization.mk'_spec]
  choose a b hb hab using hd1
  refine ⟨fun k => a k * ∏ j ∈ Finset.univ.erase k, b j, ∏ k, b k, fun hBQ => ?_, fun k => ?_⟩
  · obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hBQ
    exact hb k hk
  · show ι (a k * ∏ j ∈ Finset.univ.erase k, b j) = x k * ι (∏ k, b k)
    rw [map_mul, map_prod, map_prod, ← hab k, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun x => ι (b x)) (Finset.mem_univ k)]

variable (p : ℕ) [hp : Fact p.Prime]

theorem existsJacobianMinorNotMemOfPNotMem_of_memSq_of_independent (h2 : MemSqOfDerivativesMemAtClosedPoint.{u} p) (h3 : IndependentAtClosedPointOfIndependent.{u} p) : ExistsJacobianMinorNotMemOfPNotMem.{u} p := by
  intro Λ κ0 _ _ _ _ red e m s0 t0 φ hBase D hD N c Q hQ hpQ G hGQ hInd
  classical
  obtain ⟨Q', hQQ', hcl, hInd'⟩ := h3 Λ κ0 red e m s0 t0 φ hBase N c Q hQ hpQ G hGQ hInd
  have hQ' : Q'.IsPrime := hcl.1
  let Dt : Fin m → Derivation ℤ Λ Λ := fun i => D (Fin.natAdd e i)
  suffices H : ∃ sel : Fin c → Fin (m + N), jacobianMinor Dt G sel ∉ Q' by
    obtain ⟨sel, hsel⟩ := H
    exact ⟨sel, fun h => hsel (hQQ' h)⟩
  by_contra hall
  push Not at hall
  let A := MvPolynomial (Fin N) Λ
  let P := Localization.AtPrime Q'
  let kQ := IsLocalRing.ResidueField P
  let ι : A →+* kQ := (algebraMap P kQ).comp (algebraMap A P)
  have hι : ∀ f, ι f = 0 ↔ f ∈ Q' := fun f => by
    show algebraMap P kQ (algebraMap A P f) = 0 ↔ _
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalization.AtPrime.to_map_mem_maximal_iff P Q']
  let Mx : Matrix (Fin (m + N)) (Fin c) kQ := fun i k => ι (derivativeRow Dt (G k) i)
  have hMx : ∀ sel : Fin c → Fin (m + N), (Matrix.of fun a k => Mx (sel a) k).det = 0 := by
    intro sel
    have h1 : ι (jacobianMinor Dt G sel) = 0 := (hι _).2 (hall sel)
    rw [jacobianMinor, RingHom.map_det] at h1
    convert h1 using 2
    ext a k
    rfl
  obtain ⟨μ, hμ0, hμ⟩ := MinorsAndDehomogenization.exists_ne_zero_mulVec_eq_zero_of_minors_eq_zero Mx hMx
  obtain ⟨l, B, hB, hlB⟩ := exists_common_denominator_residueField Q' μ
  have hlB' : ∀ k, ι (l k) = μ k * ι B := hlB
  have hιB : ι B ≠ 0 := fun h0 => hB ((hι B).1 h0)
  let f := ∑ k, l k * G k
  have hf : f ∈ Q' := Q'.sum_mem fun k _ => Q'.mul_mem_left _ (hQQ' (hGQ k))
  have hd : ∀ j, derivativeRow Dt f j ∈ Q' := by
    intro j
    rw [← derivativeRowDerivation_apply]
    simp only [f, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    refine Q'.add_mem ?_ (Q'.sum_mem fun k _ => by
      first | exact Q'.mul_mem_left _ (hQQ' (hGQ k)) | exact Q'.mul_mem_right _ (hQQ' (hGQ k)))
    rw [← hι, map_sum]
    have : ∑ k, ι (l k) * ι (derivativeRowDerivation Dt j (G k)) = ι B * ∑ k, Mx j k * μ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hlB', derivativeRowDerivation_apply]; ring
    simp only [map_mul]
    rw [this, hμ j, mul_zero]
  obtain ⟨h, hh, hhf⟩ := h2 Λ κ0 red e m s0 t0 φ hBase D hD N Q' hcl f hf hd
  have hl : ∀ k, l k ∈ Q' := hInd' l h hh hhf
  apply hμ0
  funext k
  have h1 : ι (l k) = 0 := (hι _).2 (hl k)
  rw [hlB' k] at h1
  exact (mul_eq_zero.1 h1).resolve_right hιB

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
