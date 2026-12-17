import Desingularization.FunctorialResolution.BlowupTowerSchemes.QuotientImmersion
import Desingularization.FunctorialResolution.BlowupTowerSchemes.GenericLift
import Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts
import Desingularization.FunctorialResolution.BlowupTowerSchemes.IdealCompatibility
import Desingularization.FunctorialResolution.IntegralClosurePowers.GluingNormalizationCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

private theorem isNoetherianRing_chart_sections [IsNoetherianRing A] {S : Scheme.{u}} {ι : Type u}
    (D : FractionFieldAffineCover A S ι) (i : ι) : IsNoetherianRing Γ(S, D.chartOpen i) := by
  let φ := genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i)
  let ψ : Γ(S, D.chartOpen i) →+* D.ring i :=
    { toFun := fun y => ⟨φ y, (D.mem_ring_iff i _).2 ⟨y, rfl⟩⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun x y => Subtype.ext (map_mul φ x y)
      map_zero' := Subtype.ext (map_zero φ)
      map_add' := fun x y => Subtype.ext (map_add φ x y) }
  have hψ : Function.Bijective ψ := by
    refine ⟨fun x y h => D.inj i (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨y, hy⟩ := (D.mem_ring_iff i z).1 z.2
    exact ⟨y, Subtype.ext hy⟩
  haveI : Algebra.FiniteType A (D.ring i) := (Subalgebra.fg_iff_finiteType _).1 (D.ring_fg i)
  haveI : IsNoetherianRing (D.ring i) := Algebra.FiniteType.isNoetherianRing A (D.ring i)
  exact isNoetherianRing_of_ringEquiv (D.ring i) (RingEquiv.ofBijective ψ hψ).symm

theorem isLocallyNoetherian_of_charts [IsNoetherianRing A] {S : Scheme.{u}} {ι : Type u} (D : FractionFieldAffineCover A S ι) : IsLocallyNoetherian S := by
  exact isLocallyNoetherian_of_affine_cover D.iSup_chartOpen (fun i => isNoetherianRing_chart_sections D i)

private theorem isProper_of_isBlowupAlongIdealSheaf_of_iso {X X' : Scheme.{u}} {R : CommRingCat.{u}}
    [IsNoetherianRing R] (e : X ≅ Spec R) {π : X' ⟶ X} {I : X.IdealSheafData}
    (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) : IsProper π := by
  obtain ⟨Y, p, hp, hprop⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf_isProper_spec R (I.comap e.inv)
  obtain ⟨f, hf⟩ := (hπ.comp_iso_hom e).exists_iso hp
  have h : π = f.hom ≫ p ≫ e.inv := by
    rw [← Category.assoc, hf, Category.assoc, e.hom_inv_id, Category.comp_id]
  rw [h]
  infer_instance

private theorem fg_adjoin_union_of_fg {T : Subalgebra A (FractionRing A)} (hT : T.FG)
    (s : Set (FractionRing A)) (hs : s.Finite) :
    (Algebra.adjoin A ((T : Set (FractionRing A)) ∪ s)).FG := by
  classical
  obtain ⟨t, rfl⟩ := hT
  refine ⟨t ∪ hs.toFinset, ?_⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset]
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)

theorem exists_normalizedBlowup_refining_charts (k : Type u) [Field k] [PerfectField k] [IsReduced A] [Algebra k A] [Algebra.FiniteType k A]
    {S : Scheme.{u}} [QuasiSeparatedSpace S] {ι : Type u} [Finite ι] (D : FractionFieldAffineCover A S ι)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i) (G : ∀ i, Fin (n i) → FractionRing A)
    (hG : ∀ i l, G i l ∈ D.ring i) (hGn : ∀ i l, G i l ∈ nonZeroDivisors (FractionRing A))
    (hc : ∀ i j, Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G i)) =
      Submodule.span (Algebra.adjoin A ((D.ring i : Set (FractionRing A)) ∪ D.ring j)) (Set.range (G j))) :
    ∃ I : S.IdealSheafData,
      (∀ i, I.ideal (D.chartOpen i) = Ideal.span (genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) ⁻¹' Set.range (G i))) ∧
    ∃ (S' : Scheme.{u}) (π : S' ⟶ S) (D' : FractionFieldAffineCover A S' (Σ i, Fin (n i))), QuasiSeparatedSpace S' ∧
      Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π I ∧ D'.genericPoint ≫ π = D.genericPoint ∧
      (∀ p, D'.ring p = Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (D.ring p.1) (Set.range (G p.1)) (G p.1 p.2)) ∧
      (∀ p, (D'.chartOpen p : S'.Opens) ≤ π ⁻¹ᵁ (D.chartOpen p.1 : S.Opens)) := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨I, hI⟩ := exists_idealSheaf_of_compatible (fun i => D.chartOpen i) D.iSup_chartOpen
    (fun i => Ideal.span (genericSection D.genericPoint (D.chartOpen i) (D.preimage_chartOpen i) ⁻¹' Set.range (G i)))
    (fun i j f g hfg hle => ideal_map_eq_of_span_eq D n G hG hc i j f g hfg hle)
  refine ⟨I, hI, ?_⟩
  obtain ⟨B, b, hb⟩ := Desingularization.Blowup.exists_isBlowupAlongIdealSheaf S I
  obtain ⟨ηB, hηB⟩ := exists_generic_lift_to_blowup hb D n G hGn hG hI hn
  have hch := fun i => blowup_charts_of_generic_lift hb D.genericPoint ηB hηB (D.chartOpen i)
    (D.preimage_chartOpen i) (D.ring i) (D.inj i) (D.mem_ring_iff i) (G i) (hG i) (hGn i) (hI i)
  choose V hVaff hVle hVcov hVpre hVch using hch
  let W : (Σ i, Fin (n i)) → B.Opens := fun p => V p.1 p.2
  have hWcov : ⨆ p, W p = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : b.base x ∈ (⨆ i, (D.chartOpen i : S.Opens)) := by rw [D.iSup_chartOpen]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp (hVcov i hi)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, l⟩, hl⟩
  have hTfg : ∀ p : Σ i, Fin (n i), (Algebra.adjoin A ((D.ring p.1 : Set (FractionRing A)) ∪
      (fun y => y * Ring.inverse (G p.1 p.2)) '' Set.range (G p.1))).FG := fun p =>
    fg_adjoin_union_of_fg (D.ring_fg p.1) _ ((Set.finite_range _).image _)
  obtain ⟨hnorm, haff, hchart⟩ := normalization_charts k ηB W (fun p => hVaff p.1 p.2) hWcov
    (fun p => hVpre p.1 p.2)
    (fun p => Algebra.adjoin A ((D.ring p.1 : Set (FractionRing A)) ∪
      (fun y => y * Ring.inverse (G p.1 p.2)) '' Set.range (G p.1)))
    (fun p => (hVch p.1 p.2 (hVpre p.1 p.2)).1) (fun p x => (hVch p.1 p.2 (hVpre p.1 p.2)).2 x) hTfg
  have hpre : ∀ p, ηB.toNormalization ⁻¹ᵁ (ηB.fromNormalization ⁻¹ᵁ W p) = ⊤ := fun p => by
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.toNormalization_fromNormalization]
    exact hVpre p.1 p.2
  let D' : FractionFieldAffineCover A ηB.normalization (Σ i, Fin (n i)) :=
    { genericPoint := ηB.toNormalization
      chartOpen := fun p => ⟨ηB.fromNormalization ⁻¹ᵁ W p, haff p⟩
      ring := fun p => Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (D.ring p.1)
        (Set.range (G p.1)) (G p.1 p.2)
      iSup_chartOpen := by
        show ⨆ p, ηB.fromNormalization ⁻¹ᵁ W p = ⊤
        rw [← Scheme.Hom.preimage_iSup, hWcov, Scheme.Hom.preimage_top]
      preimage_chartOpen := hpre
      inj := fun p => (hchart p (hpre p)).1
      mem_ring_iff := fun p x => (hchart p (hpre p)).2 x
      ring_fg := fun p => integralClosure_fg k _ (hTfg p) }
  haveI hbprop : IsProper b := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsProper)
      (S.openCoverOfIsOpenCover (fun i => (D.chartOpen i : S.Opens)) D.iSup_chartOpen) (fun i => ?_)
    haveI := isNoetherianRing_chart_sections D i
    exact isProper_of_isBlowupAlongIdealSheaf_of_iso (D.chartOpen i).2.isoSpec
      (hb.pullback_snd_of_isOpenImmersion (D.chartOpen i : S.Opens).ι)
  refine ⟨ηB.normalization, ηB.fromNormalization ≫ b, D',
    quasiSeparatedSpace_of_quasiSeparated (ηB.fromNormalization ≫ b), ?_, ?_, fun p => rfl, ?_⟩
  · exact Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_of_isNormalization
      ((Desingularization.FunctorialResolution.IntegralClosurePowers.isBlowup_definitions_agree b I).mpr hb) hnorm
  · show ηB.toNormalization ≫ ηB.fromNormalization ≫ b = D.genericPoint
    rw [← Category.assoc, Scheme.Hom.toNormalization_fromNormalization, hηB]
  · intro p x hx
    exact hVle p.1 p.2 hx

end Desingularization.FunctorialResolution.BlowupTowerSchemes
