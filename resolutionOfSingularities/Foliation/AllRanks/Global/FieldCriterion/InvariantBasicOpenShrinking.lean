import Foliation.AllRanks.Global.FieldCriterion.SemilocalFreenessSpread

namespace Foliation.AllRanks.Global.FieldCriterion

open Pointwise

theorem exists_away_subset_translates {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (U : Set (PrimeSpectrum B)) (hU : IsOpen U) (p : PrimeSpectrum A)
    (Q₀ : PrimeSpectrum B) (hQ₀U : Q₀ ∈ U) (hQ₀p : PrimeSpectrum.comap (algebraMap A B) Q₀ = p) :
    ∃ f : A, f ∉ p.asIdeal ∧ ∀ P : PrimeSpectrum B, algebraMap A B f ∉ P.asIdeal →
      ∃ σ : G, ∃ P' ∈ U, P'.asIdeal = σ • P.asIdeal := by
  let T : G → PrimeSpectrum B → PrimeSpectrum B := fun σ =>
    PrimeSpectrum.comap (MulSemiringAction.toRingHom G B σ⁻¹)
  have hT : ∀ σ (P : PrimeSpectrum B), (T σ P).asIdeal = σ • P.asIdeal := by
    intro σ P
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  let Z : Set (PrimeSpectrum B) := ⋂ σ : G, (T σ) ⁻¹' Uᶜ
  have hZ : IsClosed Z := isClosed_iInter fun σ => hU.isClosed_compl.preimage (PrimeSpectrum.continuous_comap _)
  have hZp : ∀ z ∈ Z, PrimeSpectrum.comap (algebraMap A B) z ≠ p := by
    intro z hz hzp
    have hund : z.asIdeal.under A = Q₀.asIdeal.under A := by
      have h1 := congrArg PrimeSpectrum.asIdeal (hzp.trans hQ₀p.symm)
      exact h1
    obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G z.asIdeal Q₀.asIdeal hund
    have hzQ : T g z = Q₀ := PrimeSpectrum.ext ((hT g z).trans hg.symm)
    exact (Set.mem_iInter.1 hz g) (hzQ ▸ hQ₀U)
  obtain ⟨f, hfp, hfZ⟩ := exists_notMem_forall_mem_of_isClosed Z hZ p hZp
  refine ⟨f, hfp, fun P hP => ?_⟩
  have hPZ : P ∉ Z := fun hPZ => hP (hfZ P hPZ)
  simp only [Z, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff, not_forall, not_not] at hPZ
  obtain ⟨σ, hσ⟩ := hPZ
  exact ⟨σ, T σ P, hσ, hT σ P⟩

end Foliation.AllRanks.Global.FieldCriterion
