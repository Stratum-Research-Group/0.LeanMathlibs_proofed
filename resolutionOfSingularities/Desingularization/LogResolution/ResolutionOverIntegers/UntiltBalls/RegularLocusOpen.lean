import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependenceCriteria
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.Ideal.Colon
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusOpenOverInt
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLocusBasicOpen

open IsLocalRing

universe u

theorem nonempty_quotient_map_ker_ringEquiv_localization {S R : Type u} [CommRing S] [CommRing R] (f : S →+* R) (hf : Function.Surjective f)
    (q : Ideal R) [q.IsPrime] :
    Nonempty (Localization.AtPrime (q.comap f) ⧸
        (RingHom.ker f).map (algebraMap S (Localization.AtPrime (q.comap f))) ≃+*
      Localization.AtPrime q) := by
  let φ := Localization.localRingHom (q.comap f) q f rfl
  have hφ : Function.Surjective φ := RingHom.surjective_localRingHom_of_surjective f hf q
  have hT : Submonoid.map f (q.comap f).primeCompl = q.primeCompl :=
    Submonoid.map_comap_eq_of_surjective (f := f) hf q.primeCompl
  have hker : RingHom.ker φ = (RingHom.ker f).map (algebraMap S (Localization.AtPrime (q.comap f))) :=
    IsLocalization.ker_map (M := (q.comap f).primeCompl) (S := Localization.AtPrime (q.comap f))
      (Localization.AtPrime q) f hT
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hφ)⟩

theorem linearIndependent_toCotangent_of_mul_isUnit {B : Type*} [CommRing B] [IsLocalRing B] {c : ℕ} (G H u : Fin c → B)
    (hu : ∀ j, IsUnit (u j)) (hGH : ∀ j, H j = G j * u j)
    (hG : ∀ j, G j ∈ maximalIdeal B) (hH : ∀ j, H j ∈ maximalIdeal B)
    (hli : LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨G j, hG j⟩)) :
    LinearIndependent (ResidueField B) (fun j => (maximalIdeal B).toCotangent ⟨H j, hH j⟩) := by
  have hu' : ∀ j, IsUnit (residue B (u j)) := fun j => (hu j).map _
  convert hli.units_smul (fun j => (hu' j).unit) using 1
  funext j
  rw [Pi.smul_apply', Units.smul_def, IsUnit.unit_spec]
  change _ = algebraMap B (ResidueField B) (u j) • _
  rw [algebraMap_smul, ← map_smul]
  congr 1
  ext
  simp [hGH, mul_comm]

theorem exists_basicOpen_isRegularLocalRing_quotient (hQ : RegularQuotientIffCotangentIndependent) (hO : CotangentIndependentLocusOpen) {N : ℕ} (I z : Ideal (IntMvPolynomial N)) [z.IsPrime]
    (hIz : I ≤ z)
    (hreg : IsRegularLocalRing (Localization.AtPrime z ⧸ I.map (algebraMap (IntMvPolynomial N) (Localization.AtPrime z)))) :
    ∃ s ∉ z, ∀ (z' : Ideal (IntMvPolynomial N)) [z'.IsPrime], I ≤ z' → s ∉ z' →
      IsRegularLocalRing (Localization.AtPrime z' ⧸ I.map (algebraMap (IntMvPolynomial N) (Localization.AtPrime z'))) := by
  classical
  have hIm : I.map (algebraMap (IntMvPolynomial N) (Localization.AtPrime z)) ≤ maximalIdeal (Localization.AtPrime z) := by
    rw [Ideal.map_le_iff_le_comap]; intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z x).mpr (hIz hx)
  obtain ⟨c, G, hG, hspan, hli⟩ := (hQ (Localization.AtPrime z) _ hIm).mp hreg
  have hmem : ∀ j, ∃ a : IntMvPolynomial N, a ∈ I ∧ ∃ m ∈ z.primeCompl,
      G j * algebraMap _ (Localization.AtPrime z) m = algebraMap _ (Localization.AtPrime z) a := by
    intro j
    have : G j ∈ I.map (algebraMap _ (Localization.AtPrime z)) := hspan ▸ Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨⟨a, m⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl _).mp this
    exact ⟨a, a.2, m, m.2, h⟩
  choose a haI m hm hGa using hmem
  have hunit : ∀ j, IsUnit (algebraMap _ (Localization.AtPrime z) (m j)) :=
    fun j => IsLocalization.map_units (Localization.AtPrime z) (⟨m j, hm j⟩ : z.primeCompl)
  have haz : ∀ j, a j ∈ z := fun j => hIz (haI j)
  have hInd : IsCotangentLinearIndependent a z :=
    ⟨fun j => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z _).mpr (haz j),
      linearIndependent_toCotangent_of_mul_isUnit G _ _ hunit (fun j => (hGa j).symm) hG _ hli⟩
  obtain ⟨s1, hs1z, hs1⟩ := hO N c a z haz hInd
  set J : Ideal (IntMvPolynomial N) := Ideal.span (Set.range a)
  have hle : I.map (algebraMap _ (Localization.AtPrime z)) ≤ J.map (algebraMap _ (Localization.AtPrime z)) := by
    rw [hspan, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 : algebraMap _ (Localization.AtPrime z) (a j) ∈ J.map (algebraMap _ (Localization.AtPrime z)) :=
      Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨j, rfl⟩)
    rw [← hGa j] at h1
    exact (Ideal.mul_unit_mem_iff_mem _ (hunit j)).mp h1
  have ht : ∀ g ∈ I, ∃ t ∉ z, t * g ∈ J := by
    intro g hg
    obtain ⟨⟨x, m'⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff z.primeCompl _).mp
      (hle (Ideal.mem_map_of_mem _ hg))
    rw [← map_mul] at h
    obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists z.primeCompl (Localization.AtPrime z)).mp h
    refine ⟨c'.1 * m'.1, fun hc => (Ideal.IsPrime.mem_or_mem ‹_› hc).elim c'.2 m'.2, ?_⟩
    have : (c' : IntMvPolynomial N) * x.1 ∈ J := J.mul_mem_left _ x.2
    rw [← hc'] at this
    convert this using 1; ring
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian I : I.FG)
  have ht' : ∀ g : T, ∃ t ∉ z, t * (g : IntMvPolynomial N) ∈ J := fun g =>
    ht g (hT ▸ Ideal.subset_span g.2)
  choose t ht1 ht2 using ht'
  set s2 : IntMvPolynomial N := ∏ g : T, t g
  have hs2z : s2 ∉ z := by
    have : s2 ∈ z.primeCompl := prod_mem (fun g _ => ht1 g)
    exact this
  have hs2 : ∀ x ∈ I, s2 * x ∈ J := by
    have : I ≤ J.colon (Ideal.span {s2}) := by
      rw [← hT, Ideal.span_le]
      intro g hg
      refine Submodule.mem_colon_span_singleton.mpr ?_
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem t (Finset.mem_univ (⟨g, hg⟩ : T))
      have := J.mul_mem_left k (ht2 ⟨g, hg⟩)
      rw [smul_eq_mul]
      rw [show s2 = t ⟨g, hg⟩ * k from hk]
      convert this using 1; ring
    intro x hx
    have := Submodule.mem_colon_span_singleton.mp (this hx)
    rw [smul_eq_mul] at this
    rw [mul_comm]; exact this
  refine ⟨s1 * s2, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs1z hs2z, ?_⟩
  intro z' _ hIz' hs
  have hs1' : s1 ∉ z' := fun h => hs (z'.mul_mem_right s2 h)
  have hs2' : s2 ∉ z' := fun h => hs (z'.mul_mem_left s1 h)
  obtain ⟨h', hli'⟩ := hs1 z' (fun j => hIz' (haI j)) hs1'
  have hIm' : I.map (algebraMap (IntMvPolynomial N) (Localization.AtPrime z')) ≤ maximalIdeal (Localization.AtPrime z') := by
    rw [Ideal.map_le_iff_le_comap]; intro x hx
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff _ z' x).mpr (hIz' hx)
  refine (hQ (Localization.AtPrime z') _ hIm').mpr ⟨c, fun j => algebraMap _ _ (a j), h', ?_, hli'⟩
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have h2 : algebraMap _ (Localization.AtPrime z') (s2 * x) ∈ J.map (algebraMap _ (Localization.AtPrime z')) :=
      Ideal.mem_map_of_mem _ (hs2 x hx)
    rw [Ideal.map_span, ← Set.range_comp, map_mul, mul_comm] at h2
    have hu2 : IsUnit (algebraMap _ (Localization.AtPrime z') s2) :=
      IsLocalization.map_units (Localization.AtPrime z') (⟨s2, hs2'⟩ : z'.primeCompl)
    exact (Ideal.mul_unit_mem_iff_mem _ hu2).mp h2
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_map_of_mem _ (haI j)

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLocusBasicOpen

namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

theorem regularLocus_isOpen_of_regularQuotient (hQ : RegularQuotientIffCotangentIndependent) (hO : CotangentIndependentLocusOpen) : RegularLocusOpenOfFiniteTypeInt := by
  intro R _ hft
  obtain ⟨N, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let f : IntMvPolynomial N →+* R := φ.toRingHom
  have hf : Function.Surjective f := hφ
  rw [isOpen_iff_forall_mem_open]
  intro P hP
  obtain ⟨e⟩ := RegularLocusBasicOpen.nonempty_quotient_map_ker_ringEquiv_localization f hf P.asIdeal
  have hreg : IsRegularLocalRing (Localization.AtPrime (P.asIdeal.comap f) ⧸
      (RingHom.ker f).map (algebraMap _ (Localization.AtPrime (P.asIdeal.comap f)))) := by
    have : IsRegularLocalRing (Localization.AtPrime P.asIdeal) := hP
    exact IsRegularLocalRing.of_ringEquiv e.symm
  obtain ⟨s, hsz, hs⟩ := RegularLocusBasicOpen.exists_basicOpen_isRegularLocalRing_quotient hQ hO (RingHom.ker f) (P.asIdeal.comap f)
    (fun x hx => by simp [Ideal.mem_comap, RingHom.mem_ker.mp hx]) hreg
  refine ⟨PrimeSpectrum.basicOpen (f s), ?_, PrimeSpectrum.isOpen_basicOpen, hsz⟩
  intro P' hP'
  obtain ⟨e'⟩ := RegularLocusBasicOpen.nonempty_quotient_map_ker_ringEquiv_localization f hf P'.asIdeal
  have := hs (P'.asIdeal.comap f) (fun x hx => by simp [Ideal.mem_comap, RingHom.mem_ker.mp hx]) hP'
  exact IsRegularLocalRing.of_ringEquiv e'

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
