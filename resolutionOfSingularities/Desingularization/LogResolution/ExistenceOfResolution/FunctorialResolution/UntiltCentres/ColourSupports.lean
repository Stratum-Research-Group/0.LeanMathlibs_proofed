import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ValuationCentres
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.TiltPointCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_support_spec_iff {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData)
    (z : Spec (CommRingCat.of R)) : z ∈ I.support ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I ⊆ ((show PrimeSpectrum R from z).asIdeal : Set R) := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) (show z ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1 from trivial)]
  erw [Spec_zeroLocus, PrimeSpectrum.mem_zeroLocus]
  apply Iff.of_eq
  congr 1
  ext r
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec
  constructor
  · intro h
    exact ⟨(Scheme.ΓSpecIso (CommRingCat.of R)).inv r, h, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    have e2 : (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) = x :=
      congrArg (fun f => CommRingCat.Hom.hom f x) (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id
    show (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom x) ∈
      (I.ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R) : Set Γ(Spec (CommRingCat.of R), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.topAffineOpen R).1))
    rw [e2]
    exact hx

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_colour_of_mem {s : ℕ} {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ}
    (hL : χ.IsStrictWithColours X L γ) (𝔭 : PrimeSpectrum (χ.S ⧸ Ideal.span {((p : ℕ) : χ.S)})) (i : Fin χ.n)
    (hi : i ∈ χ.C.xs) (ht : Ideal.Quotient.mk _ (χ.C.coord i) ∈ 𝔭.asIdeal) :
    ∃ n, ∃ l ∈ L n, Ideal.Quotient.mk _ (χ.C.coord l) ∈ 𝔭.asIdeal := by
  let Q : Ideal χ.S := 𝔭.asIdeal.comap (Ideal.Quotient.mk _)
  have hQ : Q.IsPrime := Ideal.IsPrime.comap _
  have hpQ : ((p : ℕ) : χ.S) ∈ Q := by
    have h0 : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) ((p : ℕ) : χ.S) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_singleton _))
    show Ideal.Quotient.mk _ _ ∈ 𝔭.asIdeal
    rw [h0]
    exact Ideal.zero_mem _
  have hxQ : (∏ j, χ.C.coord j ^ χ.C.α j) ∈ Q := by
    have h1 : χ.C.coord i ∣ χ.C.coord i ^ χ.C.α i := dvd_pow_self _ (by have := χ.C.α_pos i hi; omega)
    exact Ideal.mem_of_dvd _ (h1.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) ht
  have hFQ : χ.C.equation p ∈ Q := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation
    exact Q.sub_mem hpQ (Q.mul_mem_right _ hxQ)
  have hle : Ideal.span {χ.C.equation p} ≤ Q := (Ideal.span_singleton_le_iff_mem _).2 hFQ
  have hQ' : (Q.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p}))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hle)
  let z : Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) :=
    (⟨Q.map (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})), hQ'⟩ : PrimeSpectrum _)
  have hz : χ.c.base z ∈ (X.π.support : Set X.V) := by
    have : z ∈ (X.π.comap χ.c).support := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.mem_support_spec_iff, hL.2.2.2.2.1]
      intro r hr
      refine (Ideal.span_le.2 ?_) hr
      rintro _ rfl
      exact Ideal.mem_map_of_mem _ hxQ
    rwa [Scheme.IdealSheafData.support_comap] at this
  rw [← X.crs.2.2.2.2.2.2.2.2.2.1, Set.mem_iUnion] at hz
  obtain ⟨n, hn⟩ := hz
  have hz' : z ∈ χ.c ⁻¹' X.B n := hn
  rw [(hL.2.2.2.2.2.2.2 n).2] at hz'
  obtain ⟨l, hl, hzl⟩ := Set.mem_iUnion₂.1 hz'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.mem_zeroLocus_spec_iff] at hzl
  refine ⟨n, l, hl, ?_⟩
  exact (Ideal.mem_quotient_iff_mem hle).1 hzl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.ColourSupports
