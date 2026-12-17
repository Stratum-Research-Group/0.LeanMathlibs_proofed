import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.LocalizationDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.QuotientRegularity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.mem_zeroLocus_spec_iff {R : Type u} [CommRing R] (r : R) (x : Spec (CommRingCat.of R)) :
    x ∈ (Spec (CommRingCat.of R)).zeroLocus (U := ⊤) {(Scheme.ΓSpecIso (CommRingCat.of R)).inv r} ↔
      r ∈ (x : PrimeSpectrum R).asIdeal := by
  rw [← Set.image_singleton, Spec_zeroLocus_eq_zeroLocus]
  exact (PrimeSpectrum.mem_zeroLocus (x : PrimeSpectrum R) {r}).trans Set.singleton_subset_iff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.exists_coordinate_mem_of_mem_support {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (hχ : χ.IsStrictWithColours X L γ) (S'' : Type u) [CommRing S''] [Algebra χ.S S''] [Algebra.Etale χ.S S'']
    (w : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').Domain) (hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChart χ S'').c.base w ∈ (X.π.support : Set X.V)) :
    ∃ l ∈ χ.C.xs, Ideal.Quotient.mk (Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p}) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').coord l) ∈
      (w : PrimeSpectrum (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p})).asIdeal := by
  obtain ⟨-, -, -, -, -, -, -, hcol⟩ := hχ
  rw [← X.crs.2.2.2.2.2.2.2.2.2.1, Set.mem_iUnion] at hz
  obtain ⟨m, hm⟩ := hz
  let w' : Spec (CommRingCat.of (S'' ⧸ Ideal.span {(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleExtensionChartData χ S'').equation p})) := w
  have hm' : w' ∈ (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S''))).base ⁻¹' (χ.c.base ⁻¹' X.B m) := hm
  rw [(hcol m).2, Set.preimage_iUnion₂, Set.mem_iUnion₂] at hm'
  obtain ⟨l, hl, hwl⟩ := hm'
  have h2 := (Set.ext_iff.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.preimage_zeroLocus_spec_map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ S'') (Ideal.Quotient.mk _ (χ.C.coord l))) w').1 hwl
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.mem_zeroLocus_spec_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk] at h2
  exact ⟨l, (hcol m).1 hl, h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.prime_mem_of_coordinate_mem {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (Q : Ideal S) (hF : C.equation p ∈ Q) {k : Fin n}
    (hk : k ∈ C.xs) (hx : C.coord k ∈ Q) : ((p : ℕ) : S) ∈ Q := by
  have h1 : C.coord k ^ C.α k ∈ Q := Ideal.pow_mem_of_mem Q hx _ (C.α_pos k hk)
  have h2 : (∏ i, C.coord i ^ C.α i) ∈ Q :=
    Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ k)) h1
  have he : ((p : ℕ) : S) = C.equation p + (∏ i, C.coord i ^ C.α i) * C.g := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]; ring
  rw [he]
  exact Q.add_mem hF (Q.mul_mem_right _ h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.isRegularLocalRing_atPrime_of_stalk {R : Type u} [CommRing R] (P : Ideal R) [P.IsPrime]
    (h : IsRegularLocalRing ((Spec (CommRingCat.of R)).presheaf.stalk (⟨P, inferInstance⟩ : PrimeSpectrum R))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  let x : Spec (CommRingCat.of R) := ⟨P, inferInstance⟩
  have : IsLocalization.AtPrime ((Spec.structureSheaf R).presheaf.stalk x) P :=
    StructureSheaf.IsLocalization.to_stalk R x
  let e := IsLocalization.algEquiv P.primeCompl ((Spec.structureSheaf R).presheaf.stalk x) (Localization.AtPrime P)
  exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.toRingEquiv

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedChartDomains.Coordinates
