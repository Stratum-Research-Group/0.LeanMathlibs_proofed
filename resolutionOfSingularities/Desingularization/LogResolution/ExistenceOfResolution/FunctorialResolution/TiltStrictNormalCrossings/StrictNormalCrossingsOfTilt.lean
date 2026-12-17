import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendToMaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowupsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularSystemOfParametersPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

variable {p : ℕ} [hp : Fact p.Prime] {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)}
  {γ : Fin χ.n → ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord_ne_zero (h : χ.IsStrictWithColours X L γ) (l : Fin χ.n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ≠ 0 := by
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S) := h.1
  intro h0
  have hx := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isPartOfRegularSystemOfParameters_localization χ.C (⊥ : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) (fun _ : Fin 1 => l) (fun a b _ => Subsingleton.elim a b)
    (fun _ => by rw [Ideal.mem_bot]; exact h0)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_iff] at hx
  have h1 := hx.2 (fun _ => 1) (by
    rw [Finset.univ_unique, Finset.sum_singleton, one_mul]
    change algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l) ∈ _
    rw [h0, map_zero]
    exact Ideal.zero_mem _) 0
  exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isClosed_tiltColumnLocus (m : Fin s) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) :=
  isClosed_biUnion_finset fun l _ => Scheme.zeroLocus_isClosed _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isNowhereDense_tiltColumnLocus (h : χ.IsStrictWithColours X L γ) (m : Fin s) : IsNowhereDense (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) := by
  haveI : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S) := h.1
  rw [(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isClosed_tiltColumnLocus m).isNowhereDense_iff, Set.eq_empty_iff_forall_notMem]
  intro y hy
  let ξ : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S) := ⟨⊥, Ideal.isPrime_bot⟩
  have hξ : (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from ξ) ∈ interior (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) :=
    Specializes.mem_open ((PrimeSpectrum.le_iff_specializes ξ y).1 (show ξ.asIdeal ≤ _ from bot_le))
      isOpen_interior hy
  obtain ⟨l, -, hl⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m ξ).1 (interior_subset hξ)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord_ne_zero h l ((Ideal.mem_bot).1 hl)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus_no_common_component (h : χ.IsStrictWithColours X L γ) (a b : Fin s) (hab : a ≠ b) (Z : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S))
    (ha : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L a)) (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsIrreducibleComponentOf Z (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L b)) : False := by
  obtain ⟨h1, h2, h3⟩ := ha
  have hcl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isClosed_tiltColumnLocus (X := X) (χ := χ) (L := L) a
  have hZc : IsClosed Z := by
    have := h3 (closure Z) h2.closure subset_closure (closure_minimal h1 hcl)
    rw [← this]; exact isClosed_closure
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober h2 hZc
  have hcz : closure ({ζ} : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) = Z := hζ
  have hζZ : ζ ∈ Z := hζ.mem
  obtain ⟨x', hx'le, hx'a, hx'b⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_generization_separating_columns h ζ (Ne.symm hab) (h1 hζZ)
  have hsp : (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x') ⤳ ζ := (PrimeSpectrum.le_iff_specializes x' ζ).1 hx'le
  have hsub : Z ⊆ closure {(show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x')} := by
    rw [← hcz]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp)) isClosed_closure
  have e := h3 _ isIrreducible_singleton.closure hsub
    (closure_minimal (Set.singleton_subset_iff.2 hx'a) hcl)
  exact hx'b (hb.1 (e ▸ subset_closure (Set.mem_singleton _)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isNormalCrossingsAt_tiltColumnLocus (h : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L) ⊤ x := by
  classical
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_stalk χ.C tb x
  have hsel : ∀ m : {m // @Membership.mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) x}, ∃ l, l ∈ L m.1 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ x.asIdeal :=
    fun m => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m.1 x).1 m.2
  choose lsel hlsel hxsel using hsel
  let e : Fin (Fintype.card {m // @Membership.mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) x}) ≃
      {m // @Membership.mem (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) (Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S)) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) x} := (Fintype.equivFin _).symm
  let ι := fun i => lsel (e i)
  have hι : Function.Injective ι := by
    intro i j hij
    apply e.injective
    by_contra hne
    have hne' : (e i).1 ≠ (e j).1 := fun h' => hne (Subtype.ext h')
    have hl' : lsel (e i) ∈ L (e j).1 := by
      rw [show lsel (e i) = lsel (e j) from hij]; exact hlsel (e j)
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.column_disjoint_at_point h tb x hne' (hlsel (e i)) hl' (hxsel (e i))
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isPartOfRegularSystemOfParameters_localization χ.C x.asIdeal ι hι (fun i => hxsel (e i))
  let E := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
    ((Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S))).presheaf.stalk x)
  have hP' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.RegularParametersOfPolynomialRing.isPartOfRegularSystemOfParameters_map_ringEquiv E.toRingEquiv _ hP
  obtain ⟨c, yv, -, hspan, hdim⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousRegularity.exists_append_span_eq_maximalIdeal _ hP' _ subset_rfl (Ideal.span_eq (maximalIdeal _))
  have hz : ∀ m, Fin.append (fun i => E.toRingEquiv (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S) (Localization.AtPrime x.asIdeal)
      (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (χ.C.coord (ι i))))) yv (Fin.castAdd c (e.symm m)) =
      (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S))).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m))) := by
    intro m
    rw [Fin.append_left, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.germ_globalSection]
    change E (algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel (e (e.symm m))))) = _
    rw [Equiv.apply_symm_apply, E.commutes]
  refine ⟨inferInstance, _, _, hspan, hdim, ⟨fun m => Fin.castAdd c (e.symm m),
    fun a b hab => e.symm.injective (Fin.castAdd_injective _ _ hab), fun m x' hx' => ?_⟩,
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S), 1, trivial, one_mem _, ?_⟩, fun x' _ hx' => ?_⟩
  · have hle : x'.asIdeal ≤ x.asIdeal := (PrimeSpectrum.le_iff_specializes x' x).2 hx'
    rw [hz m]
    have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m) ∈ x'.asIdeal ↔ ¬ IsUnit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.stalkSpecializes hx'
        ((Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S))).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m))))) := by
      have key : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.stalkSpecializes hx'
          ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.germ ⊤ x trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m)))) =
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).presheaf.germ ⊤ x' trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.globalSection (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m))) :=
        TopCat.Presheaf.germ_stalkSpecializes_apply _ _ hx' _
      exact ((not_congr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isUnit_germ_globalSection_iff x' _)).trans not_not).symm.trans
        (Iff.of_eq (congrArg (fun t => ¬ IsUnit t) key.symm))
    have h1 : (∃ l ∈ L m.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ x'.asIdeal) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ (lsel m) ∈ x'.asIdeal := by
      refine ⟨fun ⟨l, hl, hlx⟩ => ?_, fun hm => ⟨lsel m, hlsel m, hm⟩⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.eq_of_mem_column_of_mem h tb x m.1 hl (hlsel m) (hle hlx) (hxsel m)] at hlx
      exact hlx
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m.1 x').trans (h1.trans h2)
  · rw [Ideal.span_singleton_one]; rfl
  · rw [Scheme.IdealSheafData.support_top] at hx'
    simp at hx'

end

section

open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.tilt_strict_normal_crossings (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.TiltColorsAreSnc.{u} p := by
  intro s X χ L γ h tb
  have hY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L) (⊤ : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S).IdealSheafData) := by
    refine ⟨⟨fun m => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isClosed_tiltColumnLocus m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isNowhereDense_tiltColumnLocus h m⟩, Set.toFinite _,
      fun a b hab Z ha hb => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus_no_common_component h a b hab Z ha hb).elim, ?_⟩, fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isNormalCrossingsAt_tiltColumnLocus h tb x, ?_⟩
    · rw [Scheme.IdealSheafData.support_top]; simp
    · rw [Scheme.IdealSheafData.support_top]; simp
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.sncInput_preimage_of_iso tb.e (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L) hY

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StrictNormalCrossingsOfTilt
