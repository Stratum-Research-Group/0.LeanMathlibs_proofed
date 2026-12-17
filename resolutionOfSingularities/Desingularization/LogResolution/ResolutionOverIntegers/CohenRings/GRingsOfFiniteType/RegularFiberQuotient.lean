import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.RegularFiberBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (P : Ideal A) [P.IsPrime]

theorem map_comp_le_maximalIdeal (Q' : Ideal B) [Q'.IsPrime] (hQ' : Q'.comap (algebraMap A B) = P) :
    P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)) ≤
      maximalIdeal (Localization.AtPrime Q') := by
  rw [Ideal.map_le_iff_le_comap]
  intro p hp
  rw [Ideal.mem_comap, RingHom.comp_apply,
    IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q') Q']
  rw [← hQ'] at hp
  exact hp

theorem quotient_mk_mem_maximalIdeal_iff (Q' : Ideal B) [Q'.IsPrime] (hQ' : Q'.comap (algebraMap A B) = P)
    [IsLocalRing (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))]
    (x : Localization.AtPrime Q') :
    Ideal.Quotient.mk (P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) x ∈
      maximalIdeal (Localization.AtPrime Q' ⧸
        P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) ↔
      x ∈ maximalIdeal (Localization.AtPrime Q') := by
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hx
    exact h (hx.map _)
  · intro hx hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hy
    have h1 := map_comp_le_maximalIdeal P Q' hQ' hy
    have h2 : x * y ∈ maximalIdeal (Localization.AtPrime Q') :=
      Ideal.mul_mem_right _ _ ((IsLocalRing.mem_maximalIdeal _).2 hx)
    have h3 : (1 : Localization.AtPrime Q') ∈ maximalIdeal (Localization.AtPrime Q') := by
      have := Ideal.sub_mem _ h2 h1
      simpa using this
    exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h3)

theorem isRegularLocalRing_quotient_of_isRegularFiber (Q' : Ideal B) [Q'.IsPrime] (hQ' : Q'.comap (algebraMap A B) = P)
    (h : IsRegularFiber A B P) :
    IsRegularLocalRing (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := by
  haveI : Nontrivial (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (map_comp_le_maximalIdeal P Q' hQ'))
  haveI : IsLocalRing (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  let φ := FiberLocalization.tensorResidueFieldToLocalizationQuotient P Q' hQ'
  letI : Algebra (B ⊗[A] P.ResidueField) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B))) := φ.toRingHom.toAlgebra
  let Q : Ideal (B ⊗[A] P.ResidueField) := (maximalIdeal _).comap φ.toRingHom
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQQ : ∀ b : B, algebraMap B (B ⊗[A] P.ResidueField) b ∈ Q ↔ b ∈ Q' := by
    intro b
    change φ (algebraMap B (B ⊗[A] P.ResidueField) b) ∈ maximalIdeal _ ↔ _
    rw [FiberLocalization.tensorResidueFieldToLocalizationQuotient_algebraMap, quotient_mk_mem_maximalIdeal_iff P Q' hQ',
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q') Q']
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
      have hf' : φ f ∉ maximalIdeal _ := hf
      have hu : IsUnit (φ f) := by simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using hf'
      exact hu
    · intro z
      obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
      obtain ⟨⟨b, s⟩, hw⟩ := IsLocalization.surj Q'.primeCompl w
      refine ⟨⟨algebraMap B _ b, ⟨algebraMap B _ (s : B), fun hs => s.2 ((hQQ _).1 hs)⟩⟩, ?_⟩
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
      refine ⟨⟨algebraMap B _ ((c : B) * s), fun h' => hu ((hQQ _).1 h')⟩, ?_⟩
      have key : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) = 0 := by
        have h2 : algebraMap B (B ⊗[A] P.ResidueField) ((c : B) * s) * (x - y) *
            algebraMap A (B ⊗[A] P.ResidueField) t = 0 := by
          rw [mul_assoc, hb, ← map_mul, hub]
        exact (IsUnit.mul_left_eq_zero (FiberLocalization.isUnit_algebraMap_of_not_mem P ht)).1 h2
      rw [mul_sub, sub_eq_zero] at key
      exact key
  haveI := h Q
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) (Localization.AtPrime Q' ⧸
      P.map ((algebraMap B (Localization.AtPrime Q')).comp (algebraMap A B)))).toRingEquiv

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.RegularFiberBaseChange
