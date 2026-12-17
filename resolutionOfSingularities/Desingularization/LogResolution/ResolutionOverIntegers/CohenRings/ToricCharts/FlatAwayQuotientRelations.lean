import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RegularLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.DimensionPDegreeFlatLocus
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LocalizedQuotientPresentation
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
theorem exists_relations_flat_away_quotient (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.KrullDimAssociatedGradedEq.{u}) (hFQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension.FlatQuotientOfWeaklyRegularClosedFiber.{u}) (hFO : FlatLocusIsOpen.{u})
    (κ : Type u) [Field κ] (O : Type u) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (χ : Multiplicative Q →* O) (α : Q)
    (ht : IsToric Q) (hs : IsSharp Q) (hα0 : α ≠ 0)
    (haa : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ ≤ maximalIdeal O) (hreg : IsRegularLocalRing (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ))
    (hdim : ringKrullDim O = (r : WithBot ℕ∞) + ringKrullDim (O ⧸ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.nonzeroMonomialIdeal χ))
    [IsLocalRing (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})]
    (ρ : AddMonoidAlgebra κ Q →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hρof : ∀ q, ρ (AddMonoidAlgebra.of κ Q q) = Ideal.Quotient.mk _ (χ q))
    {n : ℕ} (A1 : Type u) [CommRing A1] (ψ1 : MvPolynomial (Fin n) (AddMonoidAlgebra κ Q) →+* A1)
    (hψ1 : Function.Surjective ψ1) (ι : A1 →+* O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})
    (hψC : ∀ k, ι (ψ1 (algebraMap (AddMonoidAlgebra κ Q) _ k)) = ρ k)
    (hloc1 : ∀ a, ∃ x y, IsUnit (ι y) ∧ a * ι y = ι x)
    (hloc2 : ∀ x, ι x = 0 → ∃ w, IsUnit (ι w) ∧ w * x = 0) :
    ∃ (k : ℕ) (F : Fin k → MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)) (c W h0 : MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)),
      IsUnit (ι (ψ1 c)) ∧ IsUnit (ι (ψ1 W)) ∧ IsUnit (ι (ψ1 h0)) ∧
      (∀ x, ψ1 x = 0 → c * x ∈ Ideal.ofList (List.ofFn F) ⊔
        Ideal.span {algebraMap (AddMonoidAlgebra κ Q) _ (AddMonoidAlgebra.single α 1)}) ∧
      (∀ i, ψ1 W * ψ1 (F i) = 0) ∧
      Module.Flat (AddMonoidAlgebra κ Q) (Localization.Away (Ideal.Quotient.mk (Ideal.ofList (List.ofFn F)) h0)) := by
  classical
  have hunit0 : ∀ y : ((maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap (ι.comp ψ1)).primeCompl,
      IsUnit ((ι.comp ψ1) y) := by
    intro y; by_contra h; exact y.2 (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr h))
  have hpres : ∀ a, ∃ t u, IsUnit ((ι.comp ψ1) u) ∧ a * (ι.comp ψ1) u = (ι.comp ψ1) t := by
    intro a
    obtain ⟨x, y, hy, hxy⟩ := hloc1 a
    obtain ⟨t, rfl⟩ := hψ1 x
    obtain ⟨u, rfl⟩ := hψ1 y
    exact ⟨t, u, hy, hxy⟩
  obtain ⟨k, F, hF0, hkerz, hflat⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient.exists_relations_flat_localization_quotient hD hFQ κ O Q χ α ht hs hα0 haa hreg hdim _ rfl ρ hρof
    (ι.comp ψ1) (fun k => hψC k) hpres (IsLocalization.lift hunit0) (fun t => IsLocalization.lift_eq hunit0 t)
  set z0 := (maximalIdeal (O ⧸ Ideal.span {χ (Multiplicative.ofAdd α)})).comap (ι.comp ψ1) with hz0
  have hnz : ∀ t, t ∉ z0 → IsUnit (ι (ψ1 t)) := fun t ht => by
    by_contra h; exact ht (Ideal.mem_comap.mpr ((mem_maximalIdeal _).mpr h))
  have : AddMonoid.FG Q := (AddMonoid.fg_iff_addSubmonoid_fg Q).mpr ht.1
  have : IsNoetherianRing (AddMonoidAlgebra κ Q) := Algebra.FiniteType.isNoetherianRing κ _
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (RingHom.ker ψ1)
  set L : Ideal (MvPolynomial (Fin n) (AddMonoidAlgebra κ Q)) := Ideal.ofList (List.ofFn F) ⊔
    Ideal.span {algebraMap (AddMonoidAlgebra κ Q) _ (AddMonoidAlgebra.single α 1)} with hL
  obtain ⟨c, hc, hcG⟩ := exists_mem_submonoid_mul_span_mem_of_map_mem z0.primeCompl (S := Localization.AtPrime z0) L G (fun g hg => by
    apply hkerz
    rw [IsLocalization.lift_eq, RingHom.comp_apply]
    have : g ∈ RingHom.ker ψ1 := hG ▸ Submodule.subset_span hg
    rw [RingHom.mem_ker.mp this, map_zero])
  have hcL : ∀ x, ψ1 x = 0 → c * x ∈ L := fun x hx => hcG x (by
    show x ∈ Submodule.span _ _
    rw [hG]; exact hx)
  have hW : ∀ i, ∃ Wi, IsUnit (ι (ψ1 Wi)) ∧ ψ1 Wi * ψ1 (F i) = 0 := fun i => by
    obtain ⟨w, hw, hwF⟩ := hloc2 _ (hF0 i)
    obtain ⟨Wi, rfl⟩ := hψ1 w
    exact ⟨Wi, hw, hwF⟩
  choose Wf hWu hMulRelationEqZero using hW
  have hWunit : IsUnit (ι (ψ1 (∏ i, Wf i))) := by
    rw [map_prod, map_prod]
    exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i _ => hWu i
  have hMulRelationEqZero : ∀ i, ψ1 (∏ i, Wf i) * ψ1 (F i) = 0 := fun i => by
    rw [← Finset.mul_prod_erase Finset.univ Wf (Finset.mem_univ i), map_mul, mul_comm (ψ1 (Wf i)), mul_assoc,
      hMulRelationEqZero, mul_zero]
  have hFz : Ideal.ofList (List.ofFn F) ≤ z0 := by
    rw [Ideal.ofList, Ideal.span_le]
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    show (ι.comp ψ1) (F i) ∈ maximalIdeal _
    rw [hF0 i]; exact zero_mem _
  have hzb : (z0.map (Ideal.Quotient.mk (Ideal.ofList (List.ofFn F)))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hFz)
  have hflatzb := flat_localization_map_quotient_of_flat (K := AddMonoidAlgebra κ Q) z0 _ hFz hflat
  obtain ⟨hB, hhz, hflatB⟩ := hFO (AddMonoidAlgebra κ Q) _ _ hflatzb
  obtain ⟨h0, rfl⟩ := Ideal.Quotient.mk_surjective hB
  have hh0 : h0 ∉ z0 := fun h => hhz (Ideal.mem_map_of_mem _ h)
  exact ⟨k, F, c, ∏ i, Wf i, h0, hnz c hc, hWunit, hnz h0 hh0, hcL, hMulRelationEqZero, hflatB⟩

end LocalizedQuotientPresentation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
