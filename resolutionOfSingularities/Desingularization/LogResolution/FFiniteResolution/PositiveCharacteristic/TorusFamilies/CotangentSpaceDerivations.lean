import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
open IsLocalRing
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

section
variable {R : Type u} [CommRing R] [IsLocalRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]

theorem charP_quotient_of_le_maximalIdeal (I : Ideal R) (hI : I ≤ maximalIdeal R) : CharP (R ⧸ I) p := by
  refine CharP.quotient' p I fun x hx => ?_
  by_contra h0
  have hpx : ¬ (p ∣ x) := fun hd => h0 ((CharP.cast_eq_zero_iff R p x).2 hd)
  have hu : IsUnit ((x : ZMod p)) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff]; exact hpx
  have hu' : IsUnit ((x : R)) := by
    have := hu.map (ZMod.castHom (dvd_refl p) R)
    simpa using this
  exact (hI hx) hu'

theorem exists_cotangentSpace_derivation_of_isPBasis {d : ℕ} (w : Fin d → R)
    (hw : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (fun i => residue R (w i))) :
    ∃ ψ : R → CotangentSpace R,
      (∀ a b, ψ (a + b) = ψ a + ψ b) ∧
      (∀ a b, ψ (a * b) = residue R a • ψ b + residue R b • ψ a) ∧
      (∀ x : maximalIdeal R, ψ x = (maximalIdeal R).toCotangent x) ∧
      (∀ c : ResidueField R, ∃ f : R, residue R f = c ∧ ψ f = 0) := by
  set m := maximalIdeal R with hm
  let I : Ideal (R ⧸ m ^ 2) := m.cotangentIdeal
  have hI2 : I ^ 2 = ⊥ := m.cotangentIdeal_square
  haveI : CharP (ResidueField R) p := charP_quotient_of_le_maximalIdeal p m le_rfl
  haveI : CharP (R ⧸ m ^ 2) p := charP_quotient_of_le_maximalIdeal p (m ^ 2) (Ideal.pow_le_self two_ne_zero)
  let φ0 : R →+* (R ⧸ m ^ 2) ⧸ I := (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk (m ^ 2))
  have hφ0 : ∀ a ∈ m, φ0 a = 0 := fun a ha => by
    show Ideal.Quotient.mk I (Ideal.Quotient.mk (m ^ 2) a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mk_mem_cotangentIdeal.mpr ha)
  let g : ResidueField R →+* (R ⧸ m ^ 2) ⧸ I := Ideal.Quotient.lift m φ0 hφ0
  have hg : ∀ f, g (residue R f) = Ideal.Quotient.mk I (Ideal.Quotient.mk (m ^ 2) f) := fun f => rfl
  have hA : Nontrivial (R ⧸ m ^ 2) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self two_ne_zero))
  have hItop : I ≠ ⊤ := by
    intro h
    have h0 : (1 : R ⧸ m ^ 2) ∈ I := h ▸ Submodule.mem_top
    have h1 := Ideal.mul_mem_mul h0 h0
    rw [← pow_two, hI2, Ideal.mem_bot, mul_one] at h1
    exact one_ne_zero h1
  have : Nontrivial ((R ⧸ m ^ 2) ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hItop
  have hginj : Function.Injective g := g.injective
  obtain ⟨s, ⟨hs1, -⟩, -⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.pBasisLiftUniqueOfNilpotent p (ResidueField R) (R ⧸ m ^ 2)
    (fun i => residue R (w i)) hw I 2 hI2 g (fun i => Ideal.Quotient.mk (m ^ 2) (w i)) (fun i => (hg (w i)).symm)
  have hs : ∀ c, Ideal.Quotient.mk I (s c) = g c := fun c => RingHom.congr_fun hs1 c
  have key : ∀ f, Ideal.Quotient.mk (m ^ 2) f - s (residue R f) ∈ I := by
    intro f; rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hs, ← hg, sub_self]
  let e := m.cotangentEquivIdeal
  let ψ : R → CotangentSpace R := fun f => e.symm ⟨_, key f⟩
  have he : ∀ f, ((e (ψ f) : I) : R ⧸ m ^ 2) = Ideal.Quotient.mk (m ^ 2) f - s (residue R f) := fun f => by
    simp [ψ]
  have hprod : ∀ a b, (Ideal.Quotient.mk (m ^ 2) a - s (residue R a)) *
      (Ideal.Quotient.mk (m ^ 2) b - s (residue R b)) = 0 := by
    intro a b
    have := Ideal.mul_mem_mul (key a) (key b)
    rw [← pow_two, hI2, Ideal.mem_bot] at this
    exact this
  refine ⟨ψ, fun a b => ?_, fun a b => ?_, fun x => ?_, fun c => ?_⟩
  · apply e.injective; apply Subtype.ext
    rw [map_add, Submodule.coe_add, he, he, he, map_add, map_add, map_add]; ring
  · apply e.injective; apply Subtype.ext
    have hsm : ∀ (r : R) (y : CotangentSpace R), residue R r • y = r • y := fun r y =>
      algebraMap_smul (ResidueField R) r y
    rw [hsm, hsm, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
      Submodule.coe_smul_of_tower, he, he, he, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_mul]
    have h1 := hprod a b
    change Ideal.Quotient.mk (m ^ 2) a * Ideal.Quotient.mk (m ^ 2) b - s (residue R a) * s (residue R b) =
      Ideal.Quotient.mk (m ^ 2) a * (Ideal.Quotient.mk (m ^ 2) b - s (residue R b)) +
      Ideal.Quotient.mk (m ^ 2) b * (Ideal.Quotient.mk (m ^ 2) a - s (residue R a))
    linear_combination -h1
  · apply e.injective; apply Subtype.ext
    rw [he, Ideal.cotangentEquivIdeal_apply, Ideal.toCotangent_to_quotient_square]
    have h1 : residue R x = 0 := (residue_eq_zero_iff _).mpr x.2
    rw [h1, map_zero, sub_zero]; rfl
  · obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s c)
    have hra : residue R a = c := hginj (by rw [hg, ha, hs])
    refine ⟨a, hra, ?_⟩
    apply e.injective; apply Subtype.ext
    rw [he, map_zero, Submodule.coe_zero, hra, ha, sub_self]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
