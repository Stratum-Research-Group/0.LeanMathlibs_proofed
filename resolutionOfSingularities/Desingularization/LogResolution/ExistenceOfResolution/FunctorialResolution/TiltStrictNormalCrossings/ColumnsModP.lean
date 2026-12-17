import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.NormalCrossingsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.PrimeSpanHeight.CoordinateImageSpan
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnsModP
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

variable {p : ℕ} [hp : Fact p.Prime]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP {n s : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (L : Fin s → Finset (Fin n)) (m : Fin s)
    (P : Ideal S) : Prop :=
  ∃ l ∈ L m, ((p : ℕ) : S) ∈ P ∧ C.coord l ∈ P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_mono {n s : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {L : Fin s → Finset (Fin n)} {m : Fin s}
    {P P' : Ideal S} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) C L m P) (hle : P ≤ P') : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) C L m P' := by
  rcases h with ⟨l, hl, h1, h2⟩
  exact ⟨l, hl, hle h1, hle h2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.prod_pow_mem_of_coord_mem {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (P : Ideal S) (l : Fin n) (hl : l ∈ C.xs)
    (ht : C.coord l ∈ P) : (∏ i, C.coord i ^ C.α i) ∈ P := by
  have hpow : C.coord l ^ C.α l ∈ P := Ideal.pow_mem_of_mem _ ht _ (C.α_pos l hl)
  exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem (fun i => C.coord i ^ C.α i) (Finset.mem_univ l)) hpow

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.boundaryProduct_mem_of_meetsColumnModP {n s : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (L : Fin s → Finset (Fin n)) (m : Fin s)
    (hL : L m ⊆ C.xs) (P : Ideal S) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) C L m P) : C.equation p ∈ P := by
  rcases h with ⟨l, hl, h1, h2⟩
  exact Ideal.sub_mem _ h1 (Ideal.mul_mem_right _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.prod_pow_mem_of_coord_mem C P l (hL hl) h2))

end

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {S : Type u} [CommRing S]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.quotientPoint (I P : Ideal S) [P.IsPrime] (h : I ≤ P) : PrimeSpectrum (S ⧸ I) :=
  ⟨P.map (Ideal.Quotient.mk I), Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_quotientPoint (I P : Ideal S) [P.IsPrime] (h : I ≤ P) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.quotientPoint I P h).asIdeal.comap (Ideal.Quotient.mk I) = P := by
  change (P.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = P
  rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.2 h]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (h : χ.IsStrictWithColours X L γ) (m : Fin s) (y : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p})) :
    (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y) ∈ χ.c ⁻¹' X.B m ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m (y.asIdeal.comap (Ideal.Quotient.mk _)) := by
  rw [(h.2.2.2.2.2.2.2 m).2, Set.mem_iUnion₂]
  simp only [exists_prop]
  constructor
  · rintro ⟨l, hl, hy⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_zeroLocus_globalSection_iff] at hy
    refine ⟨l, hl, ?_, hy⟩
    have hprod : (∏ i, χ.C.coord i ^ χ.C.α i) ∈ y.asIdeal.comap (Ideal.Quotient.mk _) :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.prod_pow_mem_of_coord_mem χ.C _ l ((h.2.2.2.2.2.2.2 m).1 hl) hy
    have hFF : χ.C.equation p ∈ y.asIdeal.comap (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})) := by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
      exact Ideal.zero_mem _
    have e : ((p : ℕ) : χ.S) = χ.C.equation p + (∏ i, χ.C.coord i ^ χ.C.α i) * χ.C.g := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.equation]; ring
    rw [e]
    exact Ideal.add_mem _ hFF (Ideal.mul_mem_right _ _ hprod)
  · rintro ⟨l, hl, -, ht⟩
    exact ⟨l, hl, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_zeroLocus_globalSection_iff _ _).2 ht⟩

end

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

variable {p : ℕ} [hp : Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_minimal_prime_meeting_one_column {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ)
    (h : χ.IsStrictWithColours X L γ) (P : Ideal χ.S) [P.IsPrime] (m : Fin s) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m P) :
    ∃ H : Ideal χ.S, H.IsPrime ∧ H ≤ P ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m H ∧
      (∀ P' : Ideal χ.S, P'.IsPrime → P' ≤ P → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m P' → H ≤ P') ∧
      ∀ m', m' ≠ m → ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m' H := by
  classical
  haveI := χ.et
  have hL := fun m => (h.2.2.2.2.2.2.2 m).1
  have hI : ∀ m (P' : Ideal χ.S), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m P' → Ideal.span {χ.C.equation p} ≤ P' := fun m P' h' =>
    (Ideal.span_singleton_le_iff_mem _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.boundaryProduct_mem_of_meetsColumnModP χ.C L m (hL m) P' h')
  let y := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.quotientPoint _ P (hI m P hP)
  have hyc : y.asIdeal.comap (Ideal.Quotient.mk _) = P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_quotientPoint _ P _
  have hym : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y) ∈ χ.c ⁻¹' X.B m :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP X χ L γ h m y).2 (hyc ▸ hP)
  have hsupp : χ.c y ∈ (X.π.support : Set X.V) := by
    rw [← X.crs.2.2.2.2.2.2.2.2.2.1]; exact Set.mem_iUnion.2 ⟨m, hym⟩
  obtain ⟨hreg, k, z, hz, hdim, ⟨σ, hσ, hcol⟩, -, -⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataEtalePullback.isNormalCrossingsAt_comap χ.c X.B X.π y (X.crs.2.2.2.2.2.2.2.2.2.2 _ hsupp)
  haveI := hreg
  set a := σ ⟨m, hym⟩ with ha
  have hQ : (Ideal.span {z a}).IsPrime := by
    have := _root_.Desingularization.NormalCrossings.CoordinateIdeals.isPrime_span_image (z := z) hz hdim {a}
    rwa [Finset.coe_singleton, Set.image_singleton] at this
  let η : PrimeSpectrum (χ.S ⧸ Ideal.span {χ.C.equation p}) :=
    ⟨(Ideal.span {z a}).comap (algebraMap _ _), Ideal.comap_isPrime _ _⟩
  have hηy : η.asIdeal ≤ y.asIdeal := by
    intro r hr
    have hle := _root_.Desingularization.NormalCrossings.CoordinateIdeals.span_image_le_maximalIdeal (z := z) hz {a}
    rw [Finset.coe_singleton, Set.image_singleton] at hle
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ y.asIdeal r).1 (hle hr)
  have hspec : η ⤳ y := (PrimeSpectrum.le_iff_specializes η y).1 hηy
  have hmapη : η.asIdeal.map (algebraMap _ ((Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).presheaf.stalk y)) =
      Ideal.span {z a} := IsLocalization.map_under y.asIdeal.primeCompl _ _
  have hηcol : ∀ m' (hm' : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y) ∈ χ.c ⁻¹' X.B m'),
      (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from η) ∈ χ.c ⁻¹' X.B m' ↔
        z (σ ⟨m', hm'⟩) ∈ Ideal.span {z a} := fun m' hm' => by
    rw [← hmapη, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.not_isUnit_stalkSpecializes_iff hspec]
    exact hcol ⟨m', hm'⟩ η hspec
  refine ⟨η.asIdeal.comap (Ideal.Quotient.mk _), Ideal.comap_isPrime _ _, ?_, ?_, ?_, ?_⟩
  · rw [← hyc]; exact Ideal.comap_mono hηy
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP X χ L γ h m η).1 ((hηcol m hym).2 (Ideal.mem_span_singleton_self _))
  · intro P' hP' hle hcP'
    let y' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.quotientPoint _ P' (hI m P' hcP')
    have hy'c : y'.asIdeal.comap (Ideal.Quotient.mk _) = P' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_quotientPoint _ P' _
    have hy'y : y'.asIdeal ≤ y.asIdeal := Ideal.map_mono hle
    have hsp : y' ⤳ y := (PrimeSpectrum.le_iff_specializes y' y).1 hy'y
    have hy'm : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y') ∈ χ.c ⁻¹' X.B m :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP X χ L γ h m y').2 (hy'c ▸ hcP')
    have h1 := (hcol ⟨m, hym⟩ y' hsp).1 hy'm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.not_isUnit_stalkSpecializes_iff hsp] at h1
    have h2 : η.asIdeal ≤ y'.asIdeal :=
      (Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 h1)).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_map_algebraMap_stalk hy'y).le
    rw [← hy'c]; exact Ideal.comap_mono h2
  · intro m' hm' hc
    have hym' : (show Spec (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p})) from y) ∈ χ.c ⁻¹' X.B m' :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP X χ L γ h m' y).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_mono hc (Ideal.comap_mono hηy))
    have hη' := (hηcol m' hym').1 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_preimage_boundary_iff_meetsColumnModP X χ L γ h m' η).2 hc)
    have hne : σ ⟨m', hym'⟩ ≠ a := fun e => hm' (congrArg Subtype.val (hσ e))
    have hnm := _root_.Desingularization.NormalCrossings.CoordinateIdeals.apply_notMem_span_image_of_notMem (z := z) hz hdim {a} (σ ⟨m', hym'⟩) (by simpa using hne)
    rw [Finset.coe_singleton, Set.image_singleton] at hnm
    exact hnm hη'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnsModP
