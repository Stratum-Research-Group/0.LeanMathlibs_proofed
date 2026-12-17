import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisDerivationDeterminant
open Finset

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents.KaehlerDifferentialPBasis

namespace KaehlerDifferentialPBasis

section
variable {p : ℕ} [hp : Fact p.Prime]

lemma sum_pMonomial_reindex_equiv_fin {S : Type u} [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ} (e : ι ≃ Fin D)
    (t : ι → S) (a : (Fin D → Fin p) → S) :
    ∑ I' : Fin D → Fin p, (∏ i, t (e.symm i) ^ (I' i : ℕ)) * a I' ^ p =
      ∑ I : ι → Fin p, pMonomial p t I * a (I ∘ e.symm) ^ p := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin p))) _ _ fun I' => ?_
  have h1 : (Equiv.arrowCongr e.symm (Equiv.refl (Fin p)) I') ∘ e.symm = I' := by
    funext i; simp [Equiv.arrowCongr_apply]
  rw [h1]
  congr 1
  unfold pMonomial
  refine Fintype.prod_equiv e.symm _ _ fun i => ?_
  simp [Equiv.arrowCongr_apply]

lemma isPBasisPowUnique_of_isPBasis {S : Type u} [CommRing S] [CharP S p] {ι : Type} [Fintype ι] [DecidableEq ι] {D : ℕ}
    (e : ι ≃ Fin D) (t : ι → S) (hB : IsPBasis p t) : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p (fun i => t (e.symm i)) := by
  constructor
  · intro f
    refine ⟨fun I' => components hB f (I' ∘ e), ?_⟩
    rw [sum_pMonomial_reindex_equiv_fin e t]
    conv_lhs => rw [eq_sum_pMonomial_components hB f]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 3
    funext i; simp
  · intro a ha I'
    rw [sum_pMonomial_reindex_equiv_fin e t] at ha
    have h0 : (0 : S) = ∑ I : ι → Fin p, pMonomial p t I * (0 : (ι → Fin p) → S) I ^ p := by
      simp [zero_pow hp.out.ne_zero]
    have := (hB 0).unique h0 (by rw [ha])
    have h2 := congrFun this (I' ∘ e)
    simp only [Pi.zero_apply] at h2
    have h3 : I' ∘ e ∘ e.symm = I' := by funext i; simp
    rw [Function.comp_assoc, h3] at h2
    rw [← h2, zero_pow hp.out.ne_zero]

lemma isPBasis_of_isPBasisPowUnique {S : Type u} [CommRing S] [CharP S p] [IsReduced S] {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ℕ} (e : ι ≃ Fin D) (t : ι → S) (hW : Desingularization.LogResolution.PBasisDerivation.IsPBasisPowUnique p (fun i => t (e.symm i))) : IsPBasis p t := by
  intro f
  obtain ⟨a, ha⟩ := hW.1 f
  rw [sum_pMonomial_reindex_equiv_fin e t] at ha
  refine ⟨fun I => a (I ∘ e.symm), ha, fun b hb => ?_⟩
  funext I
  have hsub : ∑ I' : Fin D → Fin p, (∏ i, t (e.symm i) ^ (I' i : ℕ)) *
      ((fun J : ι → Fin p => b J - a (J ∘ e.symm)) (I' ∘ e)) ^ p = 0 := by
    rw [sum_pMonomial_reindex_equiv_fin e t]
    have h3 : ∀ I : ι → Fin p, I ∘ e.symm ∘ e = I := fun I => by funext i; simp
    simp only [Function.comp_assoc, h3, sub_pow_char, mul_sub, Finset.sum_sub_distrib]
    rw [← hb, ← ha, sub_self]
  have h4 := hW.2 _ hsub (I ∘ e.symm)
  have h3 : I ∘ e.symm ∘ e = I := by funext i; simp
  simp only [Function.comp_assoc, h3] at h4
  exact sub_eq_zero.mp (IsReduced.eq_zero _ ⟨p, h4⟩)

noncomputable def derivationZModOfInt {S : Type u} [CommRing S] [Algebra (ZMod p) S] (δ : Derivation ℤ S S) :
    Derivation (ZMod p) S S :=
  Derivation.mk'
    { toFun := δ
      map_add' := δ.map_add
      map_smul' := fun c x => by
        obtain ⟨m, rfl⟩ := ZMod.intCast_surjective c
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_intCast, ← zsmul_eq_mul,
          map_zsmul, zsmul_eq_mul] }
    (fun a b => δ.leibniz a b)

lemma derivationZModOfInt_apply {S : Type u} [CommRing S] [Algebra (ZMod p) S] (δ : Derivation ℤ S S) (x : S) :
    derivationZModOfInt (p := p) δ x = δ x := rfl

end

end KaehlerDifferentialPBasis

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
