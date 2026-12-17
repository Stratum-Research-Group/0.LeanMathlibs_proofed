import Desingularization.KummerCovers.ClosedPointGerms.ClosedPointGerm

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

theorem germ_restrictSection_eq_germ_top {R : Type u} [CommRing R] {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of R)) (U : W.Opens)
    (w : W) (hw : w ∈ U) (r : R) :
    (W.presheaf.germ U w hw).hom (sectionOver g U r) = (W.presheaf.germ ⊤ w trivial).hom (globalSection g r) := by
  simp only [sectionOver, globalSection, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

theorem exists_regularParameters_prod_mem_radical {O : Type u} [CommRing O] [IsLocalRing O] {ϖ : O} (hϖ : maximalIdeal O = Ideal.span {ϖ})
    {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) (Z : TopologicalSpace.Closeds W)
    (hZ : (Z : Set W) = {w | g w = closedPoint O}) (w : W) (_hw : g w = closedPoint O)
    (hsnc : Desingularization.IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal Z) w) :
    ∃ (n : ℕ) (x : Fin n → W.presheaf.stalk w) (J : Finset (Fin n)),
      Desingularization.IsRegularSystemOfParameters (W.presheaf.stalk w) n x ∧
        ∏ j ∈ J, x j ∈ (Ideal.span {(W.presheaf.germ ⊤ w trivial).hom (globalSection g ϖ)}).radical := by
  obtain ⟨-, U, hwU, n, f, J, hrsp, hD⟩ := hsnc
  refine ⟨n, fun i => (W.presheaf.germ U.1 w hwU).hom (f i), J, hrsp, ?_⟩
  have hU : IsAffineOpen U.1 := U.2
  rw [← map_prod, Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro Q ⟨hQϖ, hQ⟩
  let q : PrimeSpectrum Γ(W, U.1) := ⟨Ideal.comap (W.presheaf.germ U.1 w hwU).hom Q, Ideal.comap_isPrime _ _⟩
  have hyU : hU.fromSpec q ∈ U.1 := hU.range_fromSpec.subset ⟨q, rfl⟩
  have hϖq : sectionOver g U.1 ϖ ∈ q.asIdeal := by
    show (W.presheaf.germ U.1 w hwU).hom (sectionOver g U.1 ϖ) ∈ Q
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.germ_restrictSection_eq_germ_top]
    exact hQϖ (Ideal.subset_span rfl)
  have hyZ : hU.fromSpec q ∈ (Z : Set W) := by
    rw [hZ]
    show g (hU.fromSpec q) = closedPoint O
    rw [closedPoint_iff_germ_mem hϖ, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.germ_restrictSection_eq_germ_top g U.1 _ hyU]
    exact (mem_prime_iff_germ_mem hU q hyU _).mp hϖq
  have hprod : ∏ j ∈ J, f j ∈ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    rw [hD]
    exact Ideal.mem_span_singleton_self _
  exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp hprod q hyZ

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
