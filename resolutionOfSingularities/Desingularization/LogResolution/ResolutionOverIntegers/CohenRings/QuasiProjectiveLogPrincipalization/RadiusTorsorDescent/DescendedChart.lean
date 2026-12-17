import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ComapBaseChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u w

namespace DescendedChart

noncomputable def chartIsoMapEquiv {p n : ℕ} {S : Type w} [CommRing S] {C : StrictLogChart p n S} {R R' : Type u} [CommRing R]
    [CommRing R'] {πI : Ideal R} (E : ChartOfAffine C R πI) (e : R ≃+* R') (πI' : Ideal R')
    (hπI : πI.map e.toRingHom = πI') : ChartOfAffine C R' πI' where
  ι := E.ι.comp e.symm.toRingHom
  hπ := by
    rw [← hπI, Ideal.map_map, ← E.hπ]
    congr 1
    ext x
    simp
  modπ m := by
    refine ⟨fun s => ?_, fun r' hr' => ?_⟩
    · obtain ⟨r, y, h⟩ := (E.modπ m).1 s
      exact ⟨e r, y, by simpa using h⟩
    · have h := (E.modπ m).2 (e.symm r') (by simpa using hr')
      rw [← hπI, ← Ideal.map_pow]
      simpa using Ideal.mem_map_of_mem e.toRingHom h

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

noncomputable def coordinateComapBase (hb : Function.Bijective (algebraMap K K')) {π' : IdealSheaf k K'} {U' : PointSpace k K'} (c : ZariskiChart p π' U') (i : Fin c.n) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A (c.xA i)

theorem map_span_monomial_eq_span_descended (hb : Function.Bijective (algebraMap K K')) {π' : IdealSheaf k K'} {U' : PointSpace k K'} (c : ZariskiChart p π' U') :
    (Ideal.span {∏ i, c.xA i ^ c.C.α i}).map (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).toRingEquiv.toRingHom =
      Ideal.span {∏ i, coordinateComapBase (K := K) hb c i ^ c.C.α i} := by
  rw [Ideal.map_span, Set.image_singleton]
  congr 2
  simp [coordinateComapBase, map_prod, map_pow]

noncomputable def chartComapBase (hb : Function.Bijective (algebraMap K K')) {π' : IdealSheaf k K'} {U' : PointSpace k K'} (c : ZariskiChart p π' U') (π : IdealSheaf k K) (U : PointSpace k K)
    (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A))
    (hsub : spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A) ⊆ U)
    (hpi : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A), π R =
      spanIn R {(((∏ i, coordinateComapBase (K := K) hb c i ^ c.C.α i : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A)) : K)}) :
    ZariskiChart p π U where
  n := c.n
  S := c.S
  instCommRing := c.instCommRing
  C := c.C
  A := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A
  chart := hch
  sub := hsub
  xA := coordinateComapBase hb c
  fch := chartIsoMapEquiv c.fch (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).toRingEquiv _ (map_span_monomial_eq_span_descended hb c)
  hx i := by
    show c.fch.ι ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).toRingEquiv.symm (coordinateComapBase hb c i)) = _
    simp only [coordinateComapBase, AlgEquiv.toRingEquiv_symm, AlgEquiv.coe_toRingEquiv,
      AlgEquiv.symm_apply_apply]
    exact c.hx i
  pi := hpi

theorem descendedChart_map_apply (hb : Function.Bijective (algebraMap K K')) {π' : IdealSheaf k K'} {U' : PointSpace k K'} (c : ZariskiChart p π' U') (π : IdealSheaf k K) (U : PointSpace k K)
    (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A))
    (hsub : spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A) ⊆ U)
    (hpi : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A), π R =
      spanIn R {(((∏ i, coordinateComapBase (K := K) hb c i ^ c.C.α i : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A)) : K)})
    (a : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A) :
    (chartComapBase hb c π U hch hsub hpi).fch.ι a = c.fch.ι ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).symm a) := rfl

theorem isChartLift_descendedChart (hb : Function.Bijective (algebraMap K K')) {π' : IdealSheaf k K'} {U' : PointSpace k K'} (c : ZariskiChart p π' U') (π : IdealSheaf k K) (U : PointSpace k K)
    (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A))
    (hsub : spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A) ⊆ U)
    (hpi : ∀ R ∈ spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A), π R =
      spanIn R {(((∏ i, coordinateComapBase (K := K) hb c i ^ c.C.α i : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) c.A)) : K)})
    (P : UntiltPoint V k K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (hP : IsChartLift c (AlgHom.id k K') P j τ) :
    IsChartLift (chartComapBase hb c π U hch hsub hpi) (IsScalarTower.toAlgHom k K K') P j τ := by
  refine ⟨fun a ha => ?_, hP.2.1, fun a s hs => ?_⟩
  · have ha' : algebraMap K K' a ∈ c.A := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.ReductionToBase.ExtensionFieldTransfer.mem_comapBase.1 ha
    have h := hP.1 _ ha'
    simpa using h
  · have hs' : Ideal.Quotient.mk (Ideal.span {c.C.definingEquation p}) s =
        c.fch.ι ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).symm a) := hs
    obtain ⟨h, hes⟩ := hP.2.2 _ s hs'
    have E : (IsScalarTower.toAlgHom k K K') (a : K) =
        (AlgHom.id k K') (((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).symm a : c.A) : K') := by
      have := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.algebraMap_equivComapBase hb c.A ((Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.ComapBaseChart.equivComapBase hb c.A).symm a)
      erw [AlgEquiv.apply_symm_apply] at this
      simpa using this
    refine ⟨by rw [E]; exact h, ?_⟩
    exact hes.trans (congrArg P.η (Subtype.ext E.symm))

end
end DescendedChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
