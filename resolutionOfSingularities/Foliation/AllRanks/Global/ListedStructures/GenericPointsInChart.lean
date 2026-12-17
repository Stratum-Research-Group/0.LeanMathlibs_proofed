import Foliation.AllRanks.Global.ListedStructures.OffBPartsOfFirstStage
import Foliation.Compat.Algebra.AwayLocalization
import Foliation.Compat.Algebra.HeightOneLocalization

namespace Foliation.AllRanks.Global.ListedStructures
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Classical Topology TopologicalSpace

universe u

theorem exists_generic_of_locallyClosed {α : Type*} [TopologicalSpace α] [NoetherianSpace α] [QuasiSober α] {U G : Set α}
    (hU : _root_.IsOpen U) (hG : _root_.IsOpen G) {x : α} (hx : x ∈ closure (U ∩ Gᶜ)) : ∃ ξ ∈ U ∩ Gᶜ, ξ ⤳ x := by
  set S := U ∩ Gᶜ with hSdef
  obtain ⟨C, hC, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Closeds α))
    {C : Closeds α | x ∈ closure (S ∩ (C : Set α))} ⟨⊤, by simpa using hx⟩
  have hC' : x ∈ closure (S ∩ (C : Set α)) := hC
  have hsubC : closure (S ∩ (C : Set α)) ⊆ C := closure_minimal Set.inter_subset_right C.isClosed

  have hmin' : ∀ C' : Closeds α, C' ≤ C → x ∈ closure (S ∩ (C' : Set α)) → C' = C := by
    intro C' hle hx'
    by_contra hne
    exact hmin C' hx' (lt_of_le_of_ne hle hne)
  have hCeq : (C : Set α) = closure (S ∩ (C : Set α)) := by
    let D : Closeds α := ⟨closure (S ∩ (C : Set α)), isClosed_closure⟩
    have hD : D ≤ C := hsubC
    have hxD : x ∈ closure (S ∩ (D : Set α)) := by
      refine closure_mono ?_ hC'
      intro z hz
      exact ⟨hz.1, subset_closure hz⟩
    have := hmin' D hD hxD
    exact (congrArg (fun E : Closeds α => (E : Set α)) this).symm
  have hSCne : (S ∩ (C : Set α)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hC'
    exact hC'
  have hirr : IsIrreducible (C : Set α) := by
    refine ⟨hSCne.mono Set.inter_subset_right, ?_⟩
    rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro z₁ z₂ hz₁ hz₂ hcov
    have hsplit : S ∩ (C : Set α) = (S ∩ ((C : Set α) ∩ z₁)) ∪ (S ∩ ((C : Set α) ∩ z₂)) := by
      ext z
      constructor
      · rintro ⟨hzS, hzC⟩
        rcases hcov hzC with h | h
        · exact Or.inl ⟨hzS, hzC, h⟩
        · exact Or.inr ⟨hzS, hzC, h⟩
      · rintro (⟨hzS, hzC, -⟩ | ⟨hzS, hzC, -⟩) <;> exact ⟨hzS, hzC⟩
    rw [hsplit, closure_union] at hC'
    rcases hC' with h | h
    · left
      have := hmin' ⟨(C : Set α) ∩ z₁, C.isClosed.inter hz₁⟩ (fun z hz => hz.1) h
      intro z hz
      have hz' : z ∈ ((⟨(C : Set α) ∩ z₁, C.isClosed.inter hz₁⟩ : Closeds α) : Set α) := by rw [this]; exact hz
      exact hz'.2
    · right
      have := hmin' ⟨(C : Set α) ∩ z₂, C.isClosed.inter hz₂⟩ (fun z hz => hz.1) h
      intro z hz
      have hz' : z ∈ ((⟨(C : Set α) ∩ z₂, C.isClosed.inter hz₂⟩ : Closeds α) : Set α) := by rw [this]; exact hz
      exact hz'.2
  have hgen : IsGenericPoint hirr.genericPoint (C : Set α) := by
    have := hirr.isGenericPoint_genericPoint_closure
    rwa [C.isClosed.closure_eq] at this
  refine ⟨hirr.genericPoint, ⟨?_, ?_⟩, ?_⟩
  · rw [hgen.mem_open_set_iff hU]
    obtain ⟨z, hzS, hzC⟩ := hSCne
    exact ⟨z, hzC, hzS.1⟩
  · intro hξG
    have hne : ((C : Set α) ∩ G).Nonempty := (hgen.mem_open_set_iff hG).1 hξG
    rw [hCeq, closure_inter_open_nonempty_iff hG] at hne
    obtain ⟨z, ⟨⟨-, hzG'⟩, -⟩, hzG⟩ := hne
    exact hzG' hzG
  · rw [specializes_iff_mem_closure, hgen.def]
    exact hsubC hC'

variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem exists_generalization_in_chart {A : Subalgebra k K} (hA : IsAffineChart A) {U G : Model k K}
    (hU : ∀ R ∈ spec A, R ∈ U → ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ U)
    (hG : ∀ R ∈ spec A, R ∈ G → ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ G)
    {y : Subalgebra k K} (hy : y ∈ spec A)
    (hcl : ∀ f ∈ A, IsUnitIn y f → ∃ R ∈ spec (away A f), R ∈ U ∧ R ∉ G) :
    ∃ η ∈ spec A, η ∈ U ∧ η ∉ G ∧ y ≤ η := by
  have : IsNoetherianRing A := ((ChartProperties.subalgebraSpectrumProperties k).chart hA).1
  let φ : PrimeSpectrum A → Subalgebra k K := fun p => localizationAt A p.asIdeal
  have hφ : ∀ p, φ p ∈ spec A := fun p => ⟨p.asIdeal, p.isPrime, rfl⟩
  have hopen : ∀ {N : Model k K}, (∀ R ∈ spec A, R ∈ N → ∃ f ∈ A, IsUnitIn R f ∧ spec (away A f) ⊆ N) →
      _root_.IsOpen {p : PrimeSpectrum A | φ p ∈ N} := by
    intro N hN
    rw [isOpen_iff_forall_mem_open]
    intro p hp
    obtain ⟨f, hf, hu, hsub⟩ := hN _ (hφ p) hp
    refine ⟨(PrimeSpectrum.basicOpen (⟨f, hf⟩ : A) : Set (PrimeSpectrum A)), ?_,
      PrimeSpectrum.isOpen_basicOpen, ?_⟩
    · intro q hq
      have hq' : (⟨f, hf⟩ : A) ∉ q.asIdeal := (PrimeSpectrum.mem_basicOpen _ _).1 hq
      have hqu := (AwaySubalgebras.isUnitIn_localizationAt_iff q.isPrime ⟨f, hf⟩).2 hq'
      apply hsub
      rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hA hf hu.2.1).2]
      exact ⟨hφ q, hqu⟩
    · exact (PrimeSpectrum.mem_basicOpen _ _).2 ((AwaySubalgebras.isUnitIn_localizationAt_iff p.isPrime ⟨f, hf⟩).1 hu)
  obtain ⟨p₀, hp₀, rfl⟩ := hy
  let x : PrimeSpectrum A := ⟨p₀, hp₀⟩
  have hx : x ∈ closure ({p | φ p ∈ U} ∩ {p | φ p ∈ G}ᶜ) := by
    rw [PrimeSpectrum.isTopologicalBasis_basic_opens.mem_closure_iff]
    rintro o ⟨r, rfl⟩ hxo
    have hr : r ∉ p₀ := (PrimeSpectrum.mem_basicOpen _ _).1 hxo
    have hu : IsUnitIn (localizationAt A p₀) (r : K) := (AwaySubalgebras.isUnitIn_localizationAt_iff hp₀ r).2 hr
    obtain ⟨R, hR, hRU, hRG⟩ := hcl r r.2 hu
    rw [((ChartProperties.subalgebraSpectrumProperties k).away_chart hA r.2 hu.2.1).2] at hR
    obtain ⟨⟨q, hq, rfl⟩, hRu⟩ := hR
    exact ⟨⟨q, hq⟩, (PrimeSpectrum.mem_basicOpen _ _).2 ((AwaySubalgebras.isUnitIn_localizationAt_iff hq r).1 hRu), hRU, hRG⟩
  obtain ⟨ξ, ⟨hξU, hξG⟩, hsp⟩ := exists_generic_of_locallyClosed (hopen hU) (hopen hG) hx
  exact ⟨φ ξ, hφ ξ, hξU, hξG, ValuativeCriterion.localization_le_localization_of_le ξ.isPrime ((PrimeSpectrum.le_iff_specializes ξ x).2 hsp)⟩

end Foliation.AllRanks.Global.ListedStructures
