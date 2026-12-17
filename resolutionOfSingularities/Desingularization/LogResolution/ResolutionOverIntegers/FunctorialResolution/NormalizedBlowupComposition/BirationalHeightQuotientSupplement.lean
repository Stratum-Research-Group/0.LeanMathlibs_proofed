import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeight
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotient
namespace Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotientSupplement
section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BirationalHeight.mem_of_isOpen_of_dense_of_mem_minimalPrimes {S : Type*} [CommRing S] [IsNoetherianRing S]
    (Z : Set (PrimeSpectrum S)) (hZo : IsOpen Z) (hZd : Dense Z) (q0 : PrimeSpectrum S)
    (hmin : q0.asIdeal ∈ minimalPrimes S) : q0 ∈ Z := by
  classical
  by_contra hq0
  have hfin := minimalPrimes.finite_of_isNoetherianRing S
  set others := (hfin.toFinset.erase q0.asIdeal)
  have hne : ¬ (others.inf id ≤ q0.asIdeal) := by
    intro h
    obtain ⟨m, hm, hmle⟩ := (Ideal.IsPrime.inf_le' q0.2).mp h
    have hm' := Finset.mem_erase.mp hm
    have hmmin : m ∈ minimalPrimes S := hfin.mem_toFinset.mp hm'.2
    exact hm'.1 (le_antisymm hmle (hmin.2 hmmin.1 hmle))
  obtain ⟨f, hfI, hfq⟩ := Set.not_subset.mp hne
  obtain ⟨r, hr⟩ := hZd.inter_open_nonempty _ (PrimeSpectrum.basicOpen f).isOpen ⟨q0, hfq⟩
  obtain ⟨m, hm, hmr⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal S)) (J := r.asIdeal) bot_le
  have hmq : m = q0.asIdeal := by
    by_contra hmq
    have : m ∈ others := Finset.mem_erase.mpr ⟨hmq, hfin.mem_toFinset.mpr hm⟩
    exact hr.1 (hmr ((Finset.inf_le (f := id) this) hfI))
  have hclosed : IsClosed Zᶜ := hZo.isClosed_compl
  have hle' : q0 ≤ r := by
    show q0.asIdeal ≤ r.asIdeal
    rw [← hmq]; exact hmr
  have hspec : q0 ⤳ r := (PrimeSpectrum.le_iff_specializes q0 r).mp hle'
  exact hspec.mem_closed hclosed hq0 hr.2

end

end Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.BirationalHeightQuotientSupplement
