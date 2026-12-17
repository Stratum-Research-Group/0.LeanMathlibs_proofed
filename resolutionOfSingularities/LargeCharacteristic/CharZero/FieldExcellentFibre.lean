import Mathlib
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Foundations.DerivationCompletion
import LargeCharacteristic.Foundations.PowerSeriesRing
import LargeCharacteristic.Foundations.EssFiniteTypePresentation
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.Foundations.FormalFibreTransfer
import LargeCharacteristic.Excellent.CompletionFacts
import LargeCharacteristic.CharZero.CompletionFacts
import LargeCharacteristic.CharZero.FieldExcellentJacobian

noncomputable section

namespace LargeCharacteristic.CharZero

open IsLocalRing

theorem fieldExcellentFibre_abstract {R H : Type*} [CommRing R] [CommRing H] [Algebra R H]
    [IsRegularRing H] {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → R →+ R) (D : ι → H →+ H)
    (hDl : ∀ i a c, D i (a * c) = a * D i c + c * D i a)
    (hD : ∀ i z, D i (algebraMap R H z) = algebraMap R H (d i z))
    (r : Ideal R) [r.IsPrime] (g : ι → R) (hgr : ∀ j, g j ∈ r)
    (hspan : Ideal.span (Set.range fun j => algebraMap R (Localization.AtPrime r) (g j)) =
      maximalIdeal (Localization.AtPrime r))
    (hdet : (Matrix.of fun i j => d i (g j)).det ∉ r)
    (Y : Ideal H) [Y.IsPrime] (hY : Y.comap (algebraMap R H) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸ r.map (algebraMap R (Localization.AtPrime Y))) := by
  have hG : ∀ j, algebraMap R H (g j) ∈ Y := fun j => by
    rw [← Ideal.mem_comap, hY]; exact hgr j
  have hdetH : (Matrix.of fun i j => D i (algebraMap R H (g j))).det ∉ Y := by
    have hM : (Matrix.of fun i j => D i (algebraMap R H (g j))) =
        (algebraMap R H).mapMatrix (Matrix.of fun i j => d i (g j)) := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hD]
    rw [hM, ← RingHom.map_det, ← Ideal.mem_comap, hY]
    exact hdet
  have hind := regularQuotient_independent_of_derivation Y (fun j => algebraMap R H (g j)) hG D hDl
    hdetH
  have : IsRegularLocalRing (Localization.AtPrime Y) := (isRegularRing_iff.mp inferInstance) Y
  have hx : ∀ j, algebraMap H (Localization.AtPrime Y) (algebraMap R H (g j)) ∈
      maximalIdeal (Localization.AtPrime Y) := fun j => by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ (hG j)
  obtain ⟨hreg, -⟩ := regularQuotient_of_independent
    (fun j => algebraMap H (Localization.AtPrime Y) (algebraMap R H (g j))) hx hind
  have hunit : ∀ s : r.primeCompl, IsUnit (algebraMap R (Localization.AtPrime Y) s) := by
    rintro ⟨s, hs⟩
    have hs' : algebraMap R H s ∈ Y.primeCompl := fun h => hs (by rw [← hY]; exact h)
    rw [IsScalarTower.algebraMap_apply R H]
    exact IsLocalization.map_units (Localization.AtPrime Y) (⟨_, hs'⟩ : Y.primeCompl)
  let ψ : Localization.AtPrime r →+* Localization.AtPrime Y :=
    IsLocalization.lift (M := r.primeCompl) (S := Localization.AtPrime r) hunit
  have hspanY : Ideal.span (Set.range fun j =>
      algebraMap H (Localization.AtPrime Y) (algebraMap R H (g j))) =
        r.map (algebraMap R (Localization.AtPrime Y)) := by
    have h1 : r.map (algebraMap R (Localization.AtPrime Y)) =
        (r.map (algebraMap R (Localization.AtPrime r))).map ψ := by
      rw [Ideal.map_map, IsLocalization.lift_comp]
    rw [h1, Localization.AtPrime.map_eq_maximalIdeal, ← hspan, Ideal.map_span, ← Set.range_comp]
    congr 1
    ext z
    simp only [Set.mem_range, Function.comp_apply, ψ, IsLocalization.lift_eq,
      ← IsScalarTower.algebraMap_apply]
  rw [← hspanY]
  exact hreg

variable {k : Type*} [Field k] [CharZero k] {m : ℕ}

theorem fieldExcellentFibre_isRegularRing (q : Ideal (MvPolynomial (Fin m) k)) [q.IsPrime] :
    IsRegularRing (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) := by
  have := Excellent.completionFacts_isNoetherianRing (Localization.AtPrime q)
  have : IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) :=
    (Excellent.completionFacts_isRegularLocalRing_iff _).mpr inferInstance
  have : CharZero (ResidueField
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) :=
    charZero_of_injective_ringHom ((residue _).comp ((algebraMap (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))).comp
        (algebraMap k (Localization.AtPrime q)))).injective
  obtain ⟨n, -, ⟨e⟩⟩ := exists_ringEquiv_mvPowerSeries_of_isRegularLocalRing
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))
  have := mvPowerSeries_isRegularRing (k := ResidueField
    (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) (Fin n)
  exact IsRegularRing.of_ringEquiv e

private theorem fieldExcellentFibre_extend (q : Ideal (MvPolynomial (Fin m) k)) [q.IsPrime]
    (d : MvPolynomial (Fin m) k →+ MvPolynomial (Fin m) k) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    ∃ D : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+
        AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q),
      (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ x, D (algebraMap (MvPolynomial (Fin m) k)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) x) =
        algebraMap (MvPolynomial (Fin m) k)
          (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (d x) := by
  obtain ⟨d₁, hd₁l, hd₁⟩ := derivationCompletion_exists_localization_addMonoidHom q.primeCompl
    (Localization.AtPrime q) d hd
  obtain ⟨d₂, hd₂l, hd₂⟩ := derivationCompletion_exists_adicCompletion_addMonoidHom
    (maximalIdeal (Localization.AtPrime q)) d₁ hd₁l
  refine ⟨d₂, hd₂l, fun x => ?_⟩
  rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q),
    IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) (d x),
    hd₂, hd₁]

theorem fieldExcellentFibre_core (q r : Ideal (MvPolynomial (Fin m) k)) [q.IsPrime] [r.IsPrime]
    (Y : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))
    [Y.IsPrime] (hY : Y.comap (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) = r) :
    IsRegularLocalRing (Localization.AtPrime Y ⧸
      r.map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime Y))) := by
  classical
  obtain ⟨h, g, e, hg, hspan, hdet⟩ := jacobianZero_exists r
  let d : Fin h → MvPolynomial (Fin m) k →+ MvPolynomial (Fin m) k := fun i =>
    (MvPolynomial.pderiv (e i)).toLinearMap.toAddMonoidHom
  have hdl : ∀ i a b, d i (a * b) = a * d i b + b * d i a := fun i a b => by
    simp only [d, LinearMap.toAddMonoidHom_coe, Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul]
  choose D hDl hD using fun i => fieldExcellentFibre_extend q (d i) (hdl i)
  have := fieldExcellentFibre_isRegularRing q
  exact fieldExcellentFibre_abstract d D hDl hD r g hg hspan hdet Y hY

section EssFiniteType

variable {O : Type*} [CommRing O] [IsLocalRing O] [Algebra k O] [Algebra.EssFiniteType k O]

private theorem fieldExcellentFibre_setup :
    ∃ (m : ℕ) (q : Ideal (MvPolynomial (Fin m) k)) (_ : q.IsPrime)
      (φ : Localization.AtPrime q →+* O)
      (ψ : AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q) →+*
        AdicCompletion (maximalIdeal O) O),
      Function.Surjective φ ∧ Function.Surjective ψ ∧
      RingHom.ker ψ = (RingHom.ker φ).map (algebraMap (Localization.AtPrime q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) ∧
      ∀ x, ψ (algebraMap (Localization.AtPrime q)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) x) =
        algebraMap O (AdicCompletion (maximalIdeal O) O) (φ x) := by
  obtain ⟨m, q, hq, f, hf⟩ := essFiniteTypePresentation_exists (k := k) (A := O)
  have hK : (maximalIdeal (Localization.AtPrime q)).map (f : Localization.AtPrime q →+* O) =
      maximalIdeal O := map_maximalIdeal_of_surjective _ hf
  obtain ⟨E, hE⟩ := completionQuotient_exists_ringEquiv (f : Localization.AtPrime q →+* O) hf
    (maximalIdeal (Localization.AtPrime q)) (maximalIdeal O) hK
  refine ⟨m, q, hq, f, E.toRingHom.comp (Ideal.Quotient.mk _), hf,
    E.surjective.comp Ideal.Quotient.mk_surjective, ?_, fun x => hE x⟩
  ext z
  rw [RingHom.mem_ker, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    map_eq_zero_iff _ E.injective, Ideal.Quotient.eq_zero_iff_mem]

include k in

theorem fieldExcellentFibre_isRegularLocalRing (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  obtain ⟨m, q, hq, φ, ψ, hφ, hψ, hker, hcompat⟩ := fieldExcellentFibre_setup (k := k) (O := O)
  obtain ⟨f, hfdef⟩ : ∃ f : MvPolynomial (Fin m) k →+* O,
      f = φ.comp (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime q)) := ⟨_, rfl⟩
  have hψf : ∀ t, ψ (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)) t) =
      algebraMap O (AdicCompletion (maximalIdeal O) O) (f t) := by
    intro t
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) k) (Localization.AtPrime q), hcompat,
      hfdef, RingHom.comp_apply]
  have hr : (P.comap f).IsPrime := Ideal.comap_isPrime _ _
  have hYr : (y.comap ψ).comap (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        P.comap f := by
    ext t
    rw [Ideal.mem_comap, Ideal.mem_comap, hψf, ← Ideal.mem_comap, hy, Ideal.mem_comap]
  have hY : (y.comap ψ).IsPrime := Ideal.comap_isPrime _ _
  have hreg := fieldExcellentFibre_core q (P.comap f) (y.comap ψ) hYr
  have hJ : RingHom.ker φ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (Localization.AtPrime q)) := by
    intro x hx
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl x
    rw [RingHom.mem_ker] at hx
    rw [IsLocalization.mem_map_algebraMap_iff q.primeCompl]
    refine ⟨⟨⟨t, ?_⟩, s⟩, IsLocalization.mk'_spec _ _ _⟩
    rw [Ideal.mem_comap, hfdef, RingHom.comp_apply, ← IsLocalization.mk'_spec
      (Localization.AtPrime q) t s, map_mul, hx, zero_mul]
    exact zero_mem _
  have hkerle : RingHom.ker ψ ≤ (P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) := by
    rw [hker, IsScalarTower.algebraMap_eq (MvPolynomial (Fin m) k) (Localization.AtPrime q)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)),
      ← Ideal.map_map]
    exact Ideal.map_mono hJ
  have hfP : (P.comap f).map f = P := by
    apply le_antisymm Ideal.map_comap_le
    intro z hz
    obtain ⟨w, rfl⟩ := hφ z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl w
    have hs : IsUnit (φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k))) :=
      (IsLocalization.map_units (Localization.AtPrime q) s).map φ
    have ht : f t = φ (IsLocalization.mk' (Localization.AtPrime q) t s) *
        φ (algebraMap _ (Localization.AtPrime q) (s : MvPolynomial (Fin m) k)) := by
      rw [hfdef, RingHom.comp_apply, ← map_mul, IsLocalization.mk'_spec]
    have htP : t ∈ P.comap f := by
      rw [Ideal.mem_comap, ht]; exact Ideal.mul_mem_right _ _ hz
    obtain ⟨u, hu⟩ := hs
    have : φ (IsLocalization.mk' (Localization.AtPrime q) t s) = f t * ↑u⁻¹ := by
      rw [ht, ← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ htP)
  have hI1 : ((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map
        (algebraMap _ (Localization.AtPrime (y.comap ψ))) =
      (P.comap f).map (algebraMap (MvPolynomial (Fin m) k) (Localization.AtPrime (y.comap ψ))) := by
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  have hI2 : (((P.comap f).map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)))).map ψ).map
        (algebraMap _ (Localization.AtPrime y)) = P.map (algebraMap O (Localization.AtPrime y)) := by
    have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin m) k)
        (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) =
        (algebraMap O (AdicCompletion (maximalIdeal O) O)).comp f := RingHom.ext hψf
    rw [Ideal.map_map (algebraMap (MvPolynomial (Fin m) k)
      (AdicCompletion (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q))) ψ, hcomp,
      ← Ideal.map_map f, hfP, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  obtain ⟨e, -⟩ := formalFibreTransfer_equiv ψ hψ y _ hkerle
  exact IsRegularLocalRing.of_ringEquiv
    (((Ideal.quotEquivOfEq hI1).symm.trans e).trans (Ideal.quotEquivOfEq hI2))

end EssFiniteType

end LargeCharacteristic.CharZero

end
