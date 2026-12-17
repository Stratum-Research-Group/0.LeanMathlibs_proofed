import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularityAndEtaleConditions
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.FlatUnramifiedLocalization
open Polynomial
section
section
universe u
variable {O : Type u} [CommRing O] [IsLocalRing O]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero (O : Type u) [CommRing O] [IsLocalRing O] : O[X] →+* IsLocalRing.ResidueField O :=
  eval₂RingHom (IsLocalRing.residue O) 0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply (p : O[X]) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero O p = IsLocalRing.residue O (p.coeff 0) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero, eval₂_at_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_surjective : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero O) := by
  intro y
  obtain ⟨o, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨C o, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply]⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_polynomialResidueAtZero : RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero O) =
    Ideal.map C (IsLocalRing.maximalIdeal O) ⊔ Ideal.span {X} := by
  apply le_antisymm
  · intro p hp
    rw [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply, IsLocalRing.residue_eq_zero_iff] at hp
    rw [← divX_mul_X_add p]
    exact Ideal.add_mem _ (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hp))
  · rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
    constructor
    · intro a ha
      simp [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply, (IsLocalRing.residue_eq_zero_iff a).2 ha]
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) :
    O[X] ⧸ Ideal.span {f} →+* IsLocalRing.ResidueField O :=
  Ideal.Quotient.lift _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero O) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply (O := O) f, hf0])

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) (p : O[X]) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0 (Ideal.Quotient.mk _ p) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero O p := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_residueAtOrigin (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) :
    RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk, ← RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_polynomialResidueAtZero] at hx
    exact Ideal.mem_map_of_mem _ hx
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin
    rw [Ideal.map_le_iff_le_comap, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_polynomialResidueAtZero]
    intro p hp
    rw [RingHom.mem_ker] at hp
    simp [RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk, hp]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_surjective (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0) := by
  intro y
  obtain ⟨p, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_surjective (O := O) y
  exact ⟨Ideal.Quotient.mk _ p, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk f hf0 p⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.idealAtOrigin_isMaximal (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsMaximal := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_residueAtOrigin f hf0]
  exact RingHom.ker_isMaximal_of_surjective _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_surjective f hf0)

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_algebraMap (f : O[X]) (hf0 : IsLocalRing.residue O (f.coeff 0) = 0) (o : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0 (algebraMap O (O[X] ⧸ Ideal.span {f}) o) = IsLocalRing.residue O o := by
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0 (Ideal.Quotient.mk _ (C o)) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply, coeff_C_zero]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residue_coeff_zero_eq_zero_and_coeff_one_ne_zero (f : O[X])
    (hf : f.map (IsLocalRing.residue O) = X * (X - 1) ^ (f.natDegree - 1)) :
    IsLocalRing.residue O (f.coeff 0) = 0 ∧ IsLocalRing.residue O (f.coeff 1) ≠ 0 := by
  have h0 := congrArg (fun q => Polynomial.coeff q 0) hf
  have h1 := congrArg (fun q => Polynomial.coeff q 1) hf
  simp only [coeff_map] at h0 h1
  refine ⟨by rw [h0]; simp, ?_⟩
  rw [h1, coeff_X_mul, coeff_zero_eq_eval_zero]
  simp

end

section
open IsLocalRing
universe u
variable {O : Type u} [CommRing O] [IsLocalRing O]

section
variable (f : O[X]) (hf0 : residue O (f.coeff 0) = 0) [(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsPrime]
include hf0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mem_idealAtOrigin_iff (a : O[X] ⧸ Ideal.span {f}) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0 a = 0 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_residueAtOrigin f hf0, RingHom.mem_ker]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.algebraMap_mem_maximalIdeal {o : O} (ho : o ∈ maximalIdeal O) :
    algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) o ∈ maximalIdeal (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) := by
  rw [IsScalarTower.algebraMap_apply O (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)),
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mem_idealAtOrigin_iff f hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_algebraMap,
    residue_eq_zero_iff]
  exact ho

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.isLocalHom_algebraMap : IsLocalHom (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) := by
  refine ⟨fun o hu => ?_⟩
  by_contra h
  have ho : o ∈ maximalIdeal O := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)
  exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.algebraMap_mem_maximalIdeal f hf0 ho))) hu

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mk_X_mem_map_maximalIdeal (hf1 : residue O (f.coeff 1) ≠ 0) :
    algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (Ideal.Quotient.mk _ X) ∈
      Ideal.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) (maximalIdeal O) := by
  have hu : IsUnit (algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))
      (Ideal.Quotient.mk _ (divX f))) := by
    by_contra h
    have hm := (mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mem_idealAtOrigin_iff f hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.polynomialResidueAtZero_apply,
      coeff_divX] at hm
    exact hf1 hm
  obtain ⟨w, hw⟩ := hu
  have hrel : (w : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) *
      algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (Ideal.Quotient.mk _ X) +
      algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (f.coeff 0) = 0 := by
    rw [hw, IsScalarTower.algebraMap_apply O (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)),
      ← map_mul, ← RingHom.map_add]
    have hA : Ideal.Quotient.mk (Ideal.span {f}) (divX f) * Ideal.Quotient.mk _ X +
        algebraMap O (O[X] ⧸ Ideal.span {f}) (f.coeff 0) = Ideal.Quotient.mk _ f := by
      have h := congrArg (Ideal.Quotient.mk (Ideal.span {f})) (divX_mul_X_add f)
      rw [map_add, map_mul] at h
      exact h
    rw [hA, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f), map_zero]
  have hinv : ((w⁻¹ : (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))ˣ) : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) * w = 1 :=
    Units.inv_mul w
  have hx : algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (Ideal.Quotient.mk _ X) =
      -(((w⁻¹ : (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))ˣ) : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) *
        algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (f.coeff 0)) := by
    linear_combination (((w⁻¹ : (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))ˣ) : Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) * hrel -
      algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (Ideal.Quotient.mk _ X) * hinv
  rw [hx]
  exact neg_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ((residue_eq_zero_iff _).1 hf0)))

end
end

section
open IsLocalRing
universe u
variable {O : Type u} [CommRing O] [IsLocalRing O]

section
variable (f : O[X]) (hf0 : residue O (f.coeff 0) = 0) [(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsPrime]
include hf0

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.maximalIdeal_sup_span_X_le_comap (hf1 : residue O (f.coeff 1) ≠ 0) :
    Ideal.map C (maximalIdeal O) ⊔ Ideal.span {X} ≤
      Ideal.comap ((algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))).comp
        (Ideal.Quotient.mk (Ideal.span {f})))
        (Ideal.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) (maximalIdeal O)) := by
  rw [sup_le_iff, Ideal.map_le_iff_le_comap, Ideal.span_le]
  constructor
  · intro o ho
    rw [Ideal.mem_comap, Ideal.mem_comap, RingHom.comp_apply]
    have h : algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))
        (Ideal.Quotient.mk _ (C o)) = algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) o := by
      rw [IsScalarTower.algebraMap_apply O (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))]
      rfl
    rw [h]
    exact Ideal.mem_map_of_mem _ ho
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.comp_apply]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mk_X_mem_map_maximalIdeal f hf0 hf1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.map_maximalIdeal_eq (hf1 : residue O (f.coeff 1) ≠ 0) :
    Ideal.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) (maximalIdeal O) =
      maximalIdeal (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro o ho
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.algebraMap_mem_maximalIdeal f hf0 ho
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)),
      Ideal.map_le_iff_le_comap]
    intro a ha
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mem_idealAtOrigin_iff f hf0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_mk, ← RingHom.mem_ker, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.ker_polynomialResidueAtZero] at ha
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.maximalIdeal_sup_span_X_le_comap f hf0 hf1 ha

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.exists_residue_eq_map_residue [IsLocalHom (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)))]
    (a : O[X] ⧸ Ideal.span {f}) : ∃ o : O,
    residue (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) (algebraMap _ (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) a) =
      ResidueField.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))) (residue O o) := by
  obtain ⟨o, ho⟩ := residue_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin f hf0 a)
  refine ⟨o, ?_⟩
  rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply O (O[X] ⧸ Ideal.span {f})
      (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)), ← sub_eq_zero, ← RingHom.map_sub, ← RingHom.map_sub, residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.mem_idealAtOrigin_iff f hf0, map_sub,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueAtOrigin_algebraMap, ho, sub_self]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueField_map_surjective [IsLocalHom (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)))] :
    Function.Surjective (ResidueField.map (algebraMap O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)))) := by
  intro z
  obtain ⟨y, rfl⟩ := residue_surjective z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).primeCompl y
  dsimp only
  obtain ⟨o1, h1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.exists_residue_eq_map_residue f hf0 a
  obtain ⟨o2, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.exists_residue_eq_map_residue f hf0 (s : O[X] ⧸ Ideal.span {f})
  have hs : IsUnit (algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) s) :=
    IsLocalization.map_units _ s
  have hs' : residue (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))
      (algebraMap (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) s) ≠ 0 := by
    intro h
    rw [residue_eq_zero_iff] at h
    exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 h)) hs
  refine ⟨residue O o1 / residue O o2, ?_⟩
  rw [map_div₀, ← h1, ← h2, div_eq_iff hs', ← map_mul,
    IsLocalization.mk'_spec (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) a s]

end

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.flat_localization (f : O[X]) (hmon : f.Monic) [(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsPrime] :
    Module.Flat O (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) := by
  have : Module.Free O (O[X] ⧸ Ideal.span {f}) := Module.Free.of_basis (AdjoinRoot.powerBasis' hmon).basis
  have : Module.Flat O (O[X] ⧸ Ideal.span {f}) := inferInstance
  exact Module.Flat.trans O (O[X] ⧸ Ideal.span {f}) (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f))

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.isNoetherianRing_localization (f : O[X]) [(_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).IsPrime] (hN : IsNoetherianRing O) :
    IsNoetherianRing (Localization.AtPrime (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f)) :=
  IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.idealAtOrigin O f).primeCompl _ inferInstance

end

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.standardEtaleLocalizationIsFlatUnramified : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalizationIsFlatUnramified.{u} := by
  intro O _ _ f hmon _ hf
  obtain ⟨hf0, hf1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residue_coeff_zero_eq_zero_and_coeff_one_ne_zero f hf
  have hM := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.idealAtOrigin_isMaximal f hf0
  refine ⟨hM.isPrime, ?_⟩
  have := hM.isPrime
  have hl := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.isLocalHom_algebraMap f hf0
  refine ⟨hl, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.flat_localization f hmon, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.map_maximalIdeal_eq f hf0 hf1,
    ⟨RingHom.injective _, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.residueField_map_surjective f hf0⟩, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.isNoetherianRing_localization f⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.StandardEtaleLocalization.FlatUnramifiedLocalization
