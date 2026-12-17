import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.SpecMapOpenImmersion
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ElementOneInOpen
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.exists_element_one_in_open {Q R : Type u} [CommRing Q] [CommRing R] (e : Q →+* R) (W : Set (PrimeSpectrum Q)) (hW : IsOpen W)
    (hV : ∀ P : PrimeSpectrum Q, RingHom.ker e ≤ P.asIdeal → P ∈ W) :
    ∃ c : Q, e c = 1 ∧ ∀ P : PrimeSpectrum Q, c ∉ P.asIdeal → P ∈ W := by
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal Wᶜ).1 hW.isClosed_compl
  have htop : I ⊔ RingHom.ker e = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hin : (⟨M, hM.isPrime⟩ : PrimeSpectrum Q) ∈ W := hV _ (le_trans le_sup_right hle)
    have hout : (⟨M, hM.isPrime⟩ : PrimeSpectrum Q) ∈ Wᶜ := by
      rw [hI]
      exact fun x hx => le_trans le_sup_left hle hx
    exact hout hin
  have hone : (1 : Q) ∈ I ⊔ RingHom.ker e := htop ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hone
  refine ⟨a, ?_, fun P hP => ?_⟩
  · have hsum : e (a + b) = 1 := by rw [hab, map_one]
    rwa [map_add, RingHom.mem_ker.mp hb, add_zero] at hsum
  · by_contra hPW
    have hc : P ∈ Wᶜ := hPW
    rw [hI] at hc
    exact hP (hc ha)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.ElementOneInOpen
