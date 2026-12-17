import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ReducedDivisorIdealPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncDivisorTail
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.AuslanderBuchsbaum
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem le_localizationAt (S : Subalgebra k K) (P : Ideal S) : S ≤ localizationAt S P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_mul_mem_of_mem_localizationAt {S : Subalgebra k K} (P : Ideal S) (hP : P.IsPrime) {y : K} (hy : y ∈ localizationAt S P) :
    ∃ c : S, c ∉ P ∧ (c : K) * y ∈ S := by
  have h1 : (1 : S) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h)
  unfold localizationAt at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨1, h1, by simpa using hx⟩
    · refine ⟨b, hb, ?_⟩
      have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
      rw [mul_inv_cancel₀ hb0]
      exact S.one_mem
  | algebraMap r => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, fun h => (hP.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : S) : K) * (x + y) = (d : K) * ((c : K) * x) + (c : K) * ((d : K) * y) := by
      push_cast; ring
    rw [e]
    exact S.add_mem (S.mul_mem d.2 hcx) (S.mul_mem c.2 hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, fun h => (hP.mem_or_mem h).elim hc hd, ?_⟩
    have e : ((c * d : S) : K) * (x * y) = ((c : K) * x) * ((d : K) * y) := by push_cast; ring
    rw [e]
    exact S.mul_mem hcx hdy

theorem isUnitIn_localizationAt_iff_notMem {S : Subalgebra k K} (P : Ideal S) (hP : P.IsPrime) (s : S) :
    IsUnitIn (localizationAt S P) s ↔ s ∉ P := by
  constructor
  · intro hu hs
    obtain ⟨c, hc, hcs⟩ := exists_mul_mem_of_mem_localizationAt P hP hu.2.2
    apply hc
    have e : c = ⟨(c : K) * (s : K)⁻¹, hcs⟩ * s :=
      Subtype.ext (by show (c : K) = (c : K) * (s : K)⁻¹ * s; rw [inv_mul_cancel_right₀ hu.2.1])
    rw [e]
    exact P.mul_mem_left _ hs
  · intro hs
    have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact P.zero_mem)
    exact ⟨le_localizationAt S P s.2, hs0, Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)⟩

theorem le_and_nonUnitsIn_subset_of_mem_prime (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W W' : PointSpace k K} {π' : IdealSheaf k K}
    (hWv : IsNormalVariety W) (hW'v : IsNormalVariety W') (hπ' : IsCoherentIdeal W' π')
    (hoff : ∀ T ∈ W', (1 : K) ∈ π' T → T ∈ W)
    {R S O : Subalgebra k K} (hR : R ∈ W) (hS : S ∈ W') (hRS : R ≤ S) (hRO : R ≤ O)
    {x : K} (hxR : x ∈ R) (hx : ∀ z ∈ R, z ∈ nonUnitsIn O → z ∈ spanIn R {x})
    (P : Ideal S) (hP : P.IsPrime) (hxP : (⟨x, hRS hxR⟩ : S) ∈ P)
    {a : K} (ha : a ∈ π' S) (haS : a ∈ S) (haP : (⟨a, haS⟩ : S) ∉ P) :
    S ≤ O ∧ ∀ b : S, (b : K) ∈ nonUnitsIn O → b ∈ P := by
  have hTspec : localizationAt S P ∈ spec S := ⟨P, hP, rfl⟩
  obtain ⟨hTW', hST⟩ := (hV.gen hW'v hS).1 hTspec
  have h1 : (1 : K) ∈ π' (localizationAt S P) := by
    rw [hI.gen hW'v hπ' hS hTW' hST]
    have hu := (isUnitIn_localizationAt_iff_notMem P hP ⟨a, haS⟩).2 haP
    have e : (1 : K) = (⟨a⁻¹, hu.2.2⟩ : localizationAt S P) • a := by
      rw [Subalgebra.smul_def]
      exact (inv_mul_cancel₀ hu.2.1).symm
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
  have hTW := hoff _ hTW' h1
  have hTR : localizationAt S P ∈ spec R := (hV.gen hWv hR).2 ⟨hTW, hRS.trans hST⟩
  obtain ⟨-, -, hfr⟩ := (chartAxioms_of_isNoetherianRing k).spec_iff.1 hTR
  have hdU : ∀ d ∈ R, IsUnitIn (localizationAt S P) d → IsUnitIn O d := by
    intro d hd hdT
    by_contra hn
    obtain ⟨r, hr, e⟩ := mem_spanIn_singleton_iff.1 (hx d hd ⟨hRO hd, hn⟩)
    have hdP : (⟨d, hRS hd⟩ : S) ∈ P := by
      have e' : (⟨d, hRS hd⟩ : S) = ⟨r, hRS hr⟩ * ⟨x, hRS hxR⟩ := Subtype.ext e
      rw [e']
      exact P.mul_mem_left _ hxP
    exact ((isUnitIn_localizationAt_iff_notMem P hP ⟨d, hRS hd⟩).1 hdT) hdP
  have hTO : localizationAt S P ≤ O := by
    intro y hy
    obtain ⟨c, hc, d, hd, hdT, rfl⟩ := hfr y hy
    rw [div_eq_mul_inv]
    exact O.mul_mem (hRO hc) (hdU d hd hdT).2.2
  refine ⟨hST.trans hTO, fun b hb => ?_⟩
  by_contra hbP
  have hu := (isUnitIn_localizationAt_iff_notMem P hP b).2 hbP
  exact hb.2 ⟨hb.1, hu.2.1, hTO hu.2.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.PrimeElementLocalization
