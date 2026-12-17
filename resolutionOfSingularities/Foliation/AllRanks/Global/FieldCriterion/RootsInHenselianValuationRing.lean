import Mathlib
import Foliation.Curves.LocalToGlobal.ValuationSubringSimpleRoots

noncomputable section

open Polynomial IsLocalRing

namespace Foliation.AllRanks.Global.FieldCriterion

section Root

variable {E : Type*} [Field E] [IsAlgClosed E] (V : ValuationSubring E)

theorem exists_root_isUnit_eval_of_not_dvd_residue (F G : V[X]) (hF : F.Monic)
    (h : ∀ n : ℕ, ¬ (F.map (residue V) ∣ (G.map (residue V)) ^ n)) :
    ∃ a : V, F.eval a = 0 ∧ IsUnit (G.eval a) := by
  classical
  set Fe : E[X] := F.map V.subtype with hFe
  have hFem : Fe.Monic := hF.map _
  have hcoeff : ∀ i, Fe.coeff i ∈ V := by
    intro i; rw [hFe, coeff_map]; exact (F.coeff i).2
  have hroots : ∀ r ∈ Fe.roots, r ∈ V := by
    intro r hr
    exact Foliation.Curves.LocalToGlobal.mem_of_isRoot_of_monic_of_coeff_mem V Fe hFem hcoeff ((mem_roots hFem.ne_zero).1 hr)
  let sV : Multiset V := Fe.roots.pmap (fun r hr => (⟨r, hr⟩ : V)) hroots
  have hsV : sV.map V.subtype = Fe.roots := by
    simp only [sV, Multiset.map_pmap]
    exact Multiset.pmap_eq_map _ _ _ _ ▸ by simp
  have hsplit : Fe = (Fe.roots.map (fun r => X - C r)).prod :=
    (IsAlgClosed.splits Fe).eq_prod_roots_of_monic hFem
  have hFprod : F = (sV.map (fun a => X - C a)).prod := by
    apply Polynomial.map_injective V.subtype Subtype.val_injective
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have : ((Polynomial.map V.subtype) ∘ fun a : V => X - C a) = (fun r : E => X - C r) ∘ V.subtype := by
      funext a; simp
    rw [this, ← Multiset.map_map, hsV]
    exact hsplit
  by_contra hno
  push Not at hno
  have hall : ∀ a ∈ sV, ¬ IsUnit (G.eval a) := by
    intro a ha hu
    have hFa : F.eval a = 0 := by
      have hmem : (a : E) ∈ Fe.roots := by
        rw [← hsV]; exact Multiset.mem_map_of_mem _ ha
      have h0 := (mem_roots hFem.ne_zero).1 hmem
      have h1 : ((F.eval a : V) : E) = 0 := by
        have h2 := h0
        rw [IsRoot, hFe, eval_map] at h2
        have h3 := Polynomial.eval₂_at_apply (p := F) V.subtype a
        exact h3.symm.trans h2
      exact Subtype.ext h1
    exact hno a hFa hu
  apply h (Multiset.card sV)
  have hFbar : F.map (residue V) = (sV.map (fun a => X - C (residue V a))).prod := by
    rw [hFprod, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  rw [hFbar]
  have hdvd : ∀ a ∈ sV, X - C (residue V a) ∣ G.map (residue V) := by
    intro a ha
    rw [dvd_iff_isRoot, IsRoot, eval_map, eval₂_at_apply]
    exact (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 (hall a ha))
  calc (sV.map (fun a => X - C (residue V a))).prod ∣ (sV.map (fun _ => G.map (residue V))).prod :=
        Multiset.prod_dvd_prod_of_dvd _ _ hdvd
    _ = (G.map (residue V)) ^ Multiset.card sV := by
        rw [Multiset.map_const', Multiset.prod_replicate]

end Root

end Foliation.AllRanks.Global.FieldCriterion

namespace Foliation.AllRanks.Global.FieldCriterion

section Point

variable {E : Type*} [Field E] [IsAlgClosed E] (V : ValuationSubring E)

theorem exists_lift_to_valuationRing_of_etale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (φ : R →+* V) (q : Ideal S) [hq : q.IsPrime]
    (hφq : ∀ r : R, φ r ∈ maximalIdeal V → algebraMap R S r ∈ q) :
    ∃ ψ : S →+* V, ∀ r : R, ψ (algebraMap R S r) = φ r := by
  classical
  haveI : Algebra.FormallyEtale S (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  haveI : Algebra.FormallyEtale R (Localization.AtPrime q) :=
    Algebra.FormallyEtale.comp R S (Localization.AtPrime q)
  obtain ⟨f, hfq, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) q
  let P : StandardEtalePresentation R (Localization.Away f) := hstd.nonempty_standardEtalePresentation.some
  letI : Algebra R V := φ.toAlgebra
  haveI : Nontrivial R := φ.domain_nontrivial
  have hdisj : Disjoint (Submonoid.powers f : Set S) (q : Set S) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hmem
    exact hfq (hq.mem_of_pow_mem n hmem)
  have hqT : (q.map (algebraMap S (Localization.Away f))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (Localization.Away f) q hq hdisj
  have hres : ∀ n : ℕ, ¬ ((P.f.map φ).map (residue V) ∣ ((P.g.map φ).map (residue V)) ^ n) := by
    intro n hdvd
    set g0 : R →+* ResidueField V := (residue V).comp φ with hg0
    set rr := (P.g ^ n) %ₘ P.f with hrr
    have hdecomp : P.g ^ n = P.f * (P.g ^ n /ₘ P.f) + rr := by
      rw [hrr, add_comm]; exact (modByMonic_add_div (P.g ^ n) P.f).symm
    have hmapF : (P.f.map φ).map (residue V) = P.f.map g0 := Polynomial.map_map _ _ _
    have hmapG : ((P.g.map φ).map (residue V)) ^ n = (P.g ^ n).map g0 := by
      rw [Polynomial.map_map, Polynomial.map_pow]
    rw [hmapF, hmapG, hdecomp, Polynomial.map_add, Polynomial.map_mul] at hdvd
    have hdr : P.f.map g0 ∣ rr.map g0 := (dvd_add_right (dvd_mul_right _ _)).1 hdvd
    have hdeg : (rr.map g0).degree < (P.f.map g0).degree := by
      rw [P.monic_f.degree_map]
      exact lt_of_le_of_lt (degree_map_le) (degree_modByMonic_lt _ P.monic_f)
    have hr0 : rr.map g0 = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdr hdeg
    have hcq : ∀ i, algebraMap R S (rr.coeff i) ∈ q := by
      intro i
      have h1 : g0 (rr.coeff i) = 0 := by rw [← coeff_map, hr0, coeff_zero]
      exact hφq _ ((residue_eq_zero_iff _).1 h1)

    have hx := P.hasMap
    have hev : aeval P.x (P.g ^ n) = aeval P.x rr := by
      rw [hdecomp, _root_.map_add, _root_.map_mul, hx.1, zero_mul, zero_add]
    have hmem : aeval P.x rr ∈ q.map (algebraMap S (Localization.Away f)) := by
      rw [aeval_eq_sum_range]
      refine Ideal.sum_mem _ (fun i _ => ?_)
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R S (Localization.Away f)]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hcq i))
    rw [← hev, _root_.map_pow] at hmem
    exact hqT.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (hx.2.pow n))
  obtain ⟨a, ha0, hau⟩ := exists_root_isUnit_eval_of_not_dvd_residue V (P.f.map φ) (P.g.map φ) (P.monic_f.map φ) hres
  have h1 : aeval a P.f = 0 := by
    rw [aeval_def, ← eval_map]; exact ha0
  have h2 : IsUnit (aeval a P.g) := by
    rw [aeval_def, ← eval_map]; exact hau
  let ψ₀ : Localization.Away f →ₐ[R] V := (P.P.lift a ⟨h1, h2⟩).comp P.equivRing.toAlgHom
  refine ⟨ψ₀.toRingHom.comp (algebraMap S (Localization.Away f)), fun r => ?_⟩
  show ψ₀ (algebraMap S (Localization.Away f) (algebraMap R S r)) = φ r
  rw [← IsScalarTower.algebraMap_apply R S (Localization.Away f), ψ₀.commutes]
  rfl

end Point

end Foliation.AllRanks.Global.FieldCriterion
