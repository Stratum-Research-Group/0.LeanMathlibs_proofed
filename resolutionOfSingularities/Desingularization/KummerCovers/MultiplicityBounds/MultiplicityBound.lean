import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Desingularization.KummerCovers.ToricChart
import Desingularization.KummerCovers.ClosedPointGerms.StrictNormalCrossingsRadical

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

def ExistsRegularParametersProdMemRadical : Prop :=
  ∀ {O : Type u} [CommRing O] [IsLocalRing O] {ϖ : O}, maximalIdeal O = Ideal.span {ϖ} →
    ∀ {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) (Z : TopologicalSpace.Closeds W),
      (Z : Set W) = {w | g w = closedPoint O} → ∀ w : W, g w = closedPoint O →
      Desingularization.IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal Z) w →
      ∃ (n : ℕ) (x : Fin n → W.presheaf.stalk w) (J : Finset (Fin n)),
        Desingularization.IsRegularSystemOfParameters (W.presheaf.stalk w) n x ∧
        ∏ j ∈ J, x j ∈ (Ideal.span {(W.presheaf.germ ⊤ w trivial).hom (globalSection g ϖ)}).radical

noncomputable def orderAt {S : Type u} [CommRing S] (ϖ : S) (P : Ideal S) : ℕ := by
  classical
  exact if h : P.IsPrime then (letI := h; max 1 (adicOrder (Localization.AtPrime P) (algebraMap S _ ϖ))) else 1

theorem orderAt_pos {S : Type u} [CommRing S] (ϖ : S) (P : Ideal S) : 0 < orderAt ϖ P := by
  unfold orderAt; split_ifs <;> omega

theorem multiplicityBound_of_snc (H : ExistsRegularParametersProdMemRadical.{u}) : ExistsMultiplicityBoundOnSpecialFiber.{u} := by
  intro O _ _ _ _ X f hf B hB J W π hπ ϖ hϖ
  obtain ⟨hJB, -, hprop, hreg, hsnc, -, -⟩ := hπ
  have hmax : maximalIdeal O = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  set g := π ≫ f

  have : QuasiCompact f := hf.2.2.1
  have : LocallyOfFiniteType f := hf.2.1
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace W := QuasiCompact.compactSpace_of_compactSpace π
  have : IsLocallyNoetherian (Spec (CommRingCat.of O)) := inferInstance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian g

  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : W.affineOpens => (U.1 : Set W))
    (fun U => U.1.2) (fun w _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hwU⟩)
  classical
  let cU : W.affineOpens → ℕ := fun U =>
    haveI := IsLocallyNoetherian.component_noetherian U
    ∏ P ∈ (Ideal.finite_minimalPrimes_of_isNoetherianRing _ (Ideal.span {sectionOver g U.1 ϖ})).toFinset,
      orderAt (sectionOver g U.1 ϖ) P
  refine ⟨∏ U ∈ t, cU U, Finset.prod_pos fun U _ => Finset.prod_pos fun P _ => Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.orderAt_pos _ _, fun w hw => ?_⟩

  have hZ : ((⟨π.base ⁻¹' (B : Set X), IsClosed.preimage π.base.hom.continuous B.2⟩ : TopologicalSpace.Closeds W) :
      Set W) = {w | g w = closedPoint O} := by
    ext w'
    simp only [TopologicalSpace.Closeds.coe_mk, Set.mem_preimage, Set.mem_setOf_eq, hB, specialFiber, g,
      Scheme.Hom.comp_apply]
  have hregw := (hsnc w).1
  have : IsDomain (W.presheaf.stalk w) := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
  obtain ⟨n, x, J', hx, hrad⟩ := H hmax g _ hZ w hw (hsnc w)
  obtain ⟨a, e, hye, ha⟩ := exists_eq_unit_mul_prod_pow_adicOrder hx J' _ hrad
  refine ⟨n, x, a, e, hx, fun i => ?_, hye⟩
  by_cases hi : a i = 0
  · exact Or.inl hi
  right
  obtain ⟨hmin, hord⟩ := ha i hi
  obtain ⟨U, hUt, hwU⟩ : ∃ U ∈ t, w ∈ (U.1 : Set W) := by
    have := ht (Set.mem_univ w)
    simp only [Set.mem_iUnion] at this
    obtain ⟨U, hU, hwU⟩ := this
    exact ⟨U, hU, hwU⟩

  let _ : Algebra Γ(W, U.1) (W.presheaf.stalk w) := TopCat.Presheaf.algebra_section_stalk W.presheaf ⟨w, hwU⟩
  have hloc : IsLocalization.AtPrime (W.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨w, hwU⟩
  have hgerm : algebraMap Γ(W, U.1) (W.presheaf.stalk w) (sectionOver g U.1 ϖ) =
      (W.presheaf.germ ⊤ w trivial).hom (globalSection g ϖ) := by
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.germ_restrictSection_eq_germ_top g U.1 w hwU ϖ
  have hP := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isPrime_span_singleton_of_isRegularSystemOfParameters hx i
  rw [← hgerm] at hmin hord
  obtain ⟨hminU, hordU⟩ := minimalPrimes_comap_adicOrder_eq (U.2.primeIdealOf ⟨w, hwU⟩).asIdeal (sectionOver g U.1 ϖ)
    (Ideal.span {x i}) hmin
  have : IsNoetherianRing Γ(W, U.1) := IsLocallyNoetherian.component_noetherian U
  have h1 : orderAt (sectionOver g U.1 ϖ) ((Ideal.span {x i}).comap (algebraMap Γ(W, U.1) (W.presheaf.stalk w))) = a i := by
    have hPp : ((Ideal.span {x i}).comap (algebraMap Γ(W, U.1) (W.presheaf.stalk w))).IsPrime :=
      Ideal.comap_isPrime _ _
    rw [orderAt, dif_pos hPp]
    rw [← hordU, hord]
    exact Nat.max_eq_right (Nat.one_le_iff_ne_zero.2 hi)
  have hdvd : a i ∣ cU U := by
    rw [← h1]
    exact Finset.dvd_prod_of_mem _ ((Set.Finite.mem_toFinset _).2 hminU)
  exact hdvd.trans (Finset.dvd_prod_of_mem _ hUt)

theorem multiplicityBound : ExistsMultiplicityBoundOnSpecialFiber.{u} :=
  Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.multiplicityBound_of_snc (by intro O _ _ ϖ hmax W g Z hZ w hw hs; exact exists_regularParameters_prod_mem_radical hmax g Z hZ w hw hs)

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
