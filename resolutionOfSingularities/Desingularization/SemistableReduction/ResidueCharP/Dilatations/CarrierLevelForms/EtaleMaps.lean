import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleAnnihilators
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Etale.Basic

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem etale_of_formallyUnramified_of_injective (P A : Type u) [CommRing P] [CommRing A] [IsDomain P] [IsDomain A] [IsIntegrallyClosed P] [Algebra P A]
    [Algebra.FiniteType P A] (hinj : Function.Injective (algebraMap P A)) [Algebra.FormallyUnramified P A] : Algebra.Etale P A := by
  have loc : ∀ q : PrimeSpectrum A, ∃ s ∉ q.asIdeal, Algebra.IsStandardEtale P (Localization.Away s) := by
    intro q
    obtain ⟨s, hs, Q, φ, hφ⟩ :=
      Algebra.IsUnramifiedAt.exists_hasStandardEtaleSurjectionOn (R := P) q.asIdeal
    have hs0 : s ≠ 0 := fun h => hs (h ▸ q.asIdeal.zero_mem)
    have hle : Submonoid.powers s ≤ nonZeroDivisors A := powers_le_nonZeroDivisors_of_noZeroDivisors hs0
    have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization hle
    have hinj' : Function.Injective (algebraMap P (Localization.Away s)) := by
      rw [IsScalarTower.algebraMap_eq P A]
      exact (IsLocalization.injective _ hle).comp hinj
    exact ⟨s, hs, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.StandardEtaleness.isStandardEtale_of_surjective hinj' Q φ hφ⟩
  choose s hs hst using loc
  have hspan : Ideal.span (Set.range s) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hs ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨_, rfl⟩))
  have : Algebra.FinitePresentation P A := Algebra.FinitePresentation.of_span_eq_top_target _ hspan
    (by rintro _ ⟨q, rfl⟩; have := hst q; infer_instance)
  rw [← Algebra.etaleLocus_eq_univ_iff_etale]
  refine Set.eq_univ_of_forall fun q => ?_
  have := hst q
  exact (Algebra.basicOpen_subset_etaleLocus_iff_etale.2 inferInstance)
    (show q ∈ PrimeSpectrum.basicOpen (s q) from hs q)

theorem exists_not_mem_mul_eq_zero_of_etale (P B : Type u) [CommRing P] [CommRing B] [IsDomain P] [IsIntegrallyClosed P]
    [Algebra P B] [Algebra.Etale P B] (𝔭 : Ideal B) [h𝔭 : 𝔭.IsPrime]
    (a b s : B) (hs : s ∉ 𝔭) (h : s * (a * b) = 0) : ∃ t, t ∉ 𝔭 ∧ (t * a = 0 ∨ t * b = 0) := by
  obtain ⟨q, hq, hq𝔭⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal B) ≤ 𝔭)
  have : q.IsPrime := hq.1.1
  have hinj : Function.Injective (algebraMap P (B ⧸ q)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hxq : algebraMap P B x ∈ q := Ideal.Quotient.eq_zero_iff_mem.1 hx
    have hnz : algebraMap P B x ∈ nonZeroDivisors B := by
      have : Module.IsTorsionFree P B := inferInstance
      rw [mem_nonZeroDivisors_iff_right]
      intro z hz
      rw [mul_comm, ← Algebra.smul_def] at hz
      exact (smul_eq_zero.1 hz).resolve_left hx0
    exact Set.disjoint_left.1 (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hq) hxq hnz
  have : Algebra.FiniteType P (B ⧸ q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
  have : Algebra.FormallyUnramified P (B ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
  have : Algebra.Etale P (B ⧸ q) := etale_of_formallyUnramified_of_injective P (B ⧸ q) hinj
  have hidem : IsIdempotentElem q := by
    refine le_antisymm Ideal.mul_le_right ?_
    rw [← pow_two]; exact Desingularization.SemistableReduction.LevelSubrings.LogMonomials.le_sq_of_formallySmooth_quotient (P := P) q
  have hfg : q.FG := by
    have := Algebra.FinitePresentation.ker_fG_of_surjective (Ideal.Quotient.mkₐ P q) Ideal.Quotient.mk_surjective
    simpa using this
  obtain ⟨e, he, hqe⟩ := (Ideal.isIdempotentElem_iff_of_fg q hfg).1 hidem
  have heq : e ∈ q := by rw [hqe]; exact Ideal.mem_span_singleton_self e
  have hkill : ∀ z ∈ q, (1 - e) * z = 0 := by
    intro z hz
    rw [hqe, Ideal.mem_span_singleton'] at hz
    obtain ⟨c, rfl⟩ := hz
    have : e * e = e := he
    linear_combination (-c) * this
  have h1e : (1 - e) ∉ 𝔭 := fun h1 => h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔭.add_mem h1 (hq𝔭 heq)))
  have hmem : s * (a * b) ∈ q := h ▸ q.zero_mem
  have hsq : s ∉ q := fun h' => hs (hq𝔭 h')
  rcases (Ideal.IsPrime.mem_or_mem inferInstance ((Ideal.IsPrime.mem_or_mem inferInstance hmem).resolve_left hsq)) with ha | hb
  · exact ⟨1 - e, h1e, Or.inl (hkill a ha)⟩
  · exact ⟨1 - e, h1e, Or.inr (hkill b hb)⟩

theorem exists_not_mem_mul_mem_map_of_etale (P A : Type u) [CommRing P] [CommRing A] [Algebra P A] [Algebra.Etale P A]
    (I : Ideal P) [IsDomain (P ⧸ I)] [IsIntegrallyClosed (P ⧸ I)] (𝔭 : Ideal A) [h𝔭 : 𝔭.IsPrime]
    (hI : I.map (algebraMap P A) ≤ 𝔭) (a b s : A) (hs : s ∉ 𝔭) (h : s * (a * b) ∈ I.map (algebraMap P A)) :
    ∃ t, t ∉ 𝔭 ∧ (t * a ∈ I.map (algebraMap P A) ∨ t * b ∈ I.map (algebraMap P A)) := by
  set J := I.map (algebraMap P A) with hJ
  have : Algebra.Etale (P ⧸ I) (A ⧸ J) := Algebra.Etale.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I).symm
  have hpr : (𝔭.map (Ideal.Quotient.mk J)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hmem : ∀ x : A, Ideal.Quotient.mk J x ∈ 𝔭.map (Ideal.Quotient.mk J) ↔ x ∈ 𝔭 := fun x => Ideal.mem_quotient_iff_mem hI
  obtain ⟨t, ht, h2⟩ := exists_not_mem_mul_eq_zero_of_etale (P ⧸ I) (A ⧸ J) (𝔭.map (Ideal.Quotient.mk J))
    (Ideal.Quotient.mk J a) (Ideal.Quotient.mk J b) (Ideal.Quotient.mk J s) (fun h' => hs ((hmem s).1 h'))
    (by rw [← map_mul, ← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨t, fun h' => ht ((hmem t).2 h'), ?_⟩
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem] at h2
  exact h2

end Desingularization.SemistableReduction.LevelIdeals
