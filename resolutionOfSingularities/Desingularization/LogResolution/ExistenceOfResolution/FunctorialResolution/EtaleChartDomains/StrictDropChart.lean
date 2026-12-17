import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.DropChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.StrictDropChart
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.not_mem_zeroLocus_of_isUnit {R : Type u} [CommRing R] (r : R) (hr : IsUnit r) (x : Spec (CommRingCat.of R)) :
    x ∉ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} := by
  intro hx
  rw [Scheme.mem_zeroLocus_iff] at hx
  refine hx _ rfl ?_
  rw [Scheme.basicOpen_of_isUnit _ (hr.map _)]
  trivial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart_isStrict {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
    (γ : Fin χ.n → ℕ) (h : χ.IsStrictWithColours X L γ) (T : Type u) [CommRing T] [Algebra χ.S T] [Algebra.Etale χ.S T]
    (K : Finset (Fin χ.n)) (hU : ∀ i ∈ K, IsUnit (algebraMap χ.S T (χ.C.coord i)))
    (hd1 : IsDomain (T ⧸ Ideal.span {((p : ℕ) : T)}))
    (hd2 : IsDomain (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}))
    (hft : ∃ f : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* T, f.FiniteType) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropSemistableChart χ T K).IsStrictWithColours X (fun n => L n \ K) (fun i : Fin χ.n => if i ∈ K then 0 else γ i) := by
  obtain ⟨-, -, -, hαγ, hπ, hT, hγ, hcol⟩ := h
  refine ⟨hd1, hd2, hft, fun i : Fin χ.n => ?_, ?_, ?_, fun (l : Fin χ.n) (hl : l ∈ χ.C.xs \ K) => ?_, fun n => ⟨?_, ?_⟩⟩
  · show (if i ∈ K then 0 else χ.C.α i) = X.r0 * (if i ∈ K then 0 else γ i)
    split_ifs
    · simp
    · exact hαγ i
  · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K)) ≫ χ.c)) =
      (Ideal.span {(Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p})
        (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i ^ (if i ∈ K then 0 else χ.C.α i)))} : Set (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}))
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split χ T K, map_mul,
      Ideal.span_singleton_mul_right_unit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor_isUnit χ T K hU _).map _)]
  · change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.Tm.comap (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K)) ≫ χ.c)) =
      (Ideal.span {(Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p})
        (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i ^ (if i ∈ K then 0 else γ i)))} : Set (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}))
    rw [Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.affine_ideal_comap_span_eq _ _ _ hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split χ T K, map_mul,
      Ideal.span_singleton_mul_right_unit ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor_isUnit χ T K hU _).map _)]
  · rw [Finset.mem_sdiff] at hl
    show 1 ≤ (if l ∈ K then 0 else γ l)
    rw [if_neg hl.2]
    exact hγ l hl.1
  · exact Finset.sdiff_subset_sdiff (hcol n).1 le_rfl
  · change (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K)) ≫ χ.c).base ⁻¹' X.B n = ⋃ l ∈ L n \ K,
      (Spec (CommRingCat.of (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (T ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).equation p}))).inv
          (Ideal.Quotient.mk _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord l))}
    show (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap χ T K))).base ⁻¹' (χ.c.base ⁻¹' X.B n) = _
    rw [(hcol n).2, Set.preimage_iUnion₂]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨l, hl, hx⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk] at hx
      by_cases hK : l ∈ K
      · exact absurd hx (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.not_mem_zeroLocus_of_isUnit _ ((hU l hK).map _) x)
      · exact ⟨l, ⟨hl, hK⟩, hx⟩
    · rintro ⟨l, ⟨hl, -⟩, hx⟩
      refine ⟨l, hl, ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.quotientMap_mk]
      exact hx

section

variable {n' : ℕ} {S' : Type u} [CommRing S'] {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (T : Type u)
  [CommRing T] [Algebra χ.S T] [Algebra.Etale χ.S T] (K : Finset (Fin χ.n))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropLogLift (hU : ∀ i ∈ K, IsUnit (algebraMap χ.S T (χ.C.coord i))) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' χ.C) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K) where
  Φ := (algebraMap χ.S T).comp Ψ.Φ
  a := fun i l => if l ∈ K then 0 else Ψ.a i l
  a_zero := by
    intro i l hl
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_boundary, Finset.mem_sdiff, not_and_or, not_not] at hl
    by_cases hK : l ∈ K
    · simp [hK]
    · rw [if_neg hK]
      exact Ψ.a_zero i l (hl.resolve_right hK)
  u := fun i => algebraMap χ.S T (Ψ.u i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K (Ψ.a i)
  u_unit := fun i => ((Ψ.u_unit i).map _).mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor_isUnit χ T K hU _)
  hx := by
    intro i hi
    rw [RingHom.comp_apply, Ψ.hx i hi, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split χ T K (Ψ.a i)]
    ring
  v := algebraMap χ.S T Ψ.v
  v_unit := Ψ.v_unit.map _
  map_relation := by rw [RingHom.comp_apply, Ψ.map_relation, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart_definingElement]
  wπ := algebraMap χ.S T Ψ.wπ * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor χ T K χ.C.α
  wπ_unit := (Ψ.wπ_unit.map _).mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.unitFactor_isUnit χ T K hU _)
  hπ := by
    rw [RingHom.comp_apply, Ψ.hπ, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.algebraMap_monomial_split χ T K χ.C.α]
    show _ = (∏ i, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropChart χ T K).coord i ^ (if i ∈ K then 0 else χ.C.α i)) * _
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropLogLift_ringHom (hU : ∀ i ∈ K, IsUnit (algebraMap χ.S T (χ.C.coord i))) (Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' χ.C) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.dropLogLift χ T K hU Ψ).Φ = (algebraMap χ.S T).comp Ψ.Φ := rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartDomains.StrictDropChart
