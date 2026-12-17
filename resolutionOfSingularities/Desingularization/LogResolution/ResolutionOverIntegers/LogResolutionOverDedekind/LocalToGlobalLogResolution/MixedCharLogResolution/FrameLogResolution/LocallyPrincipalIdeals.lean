import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FiniteFreeResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum

universe u

open Module

theorem isUnit_map_of_locallyPrincipal {A : Type u} [CommRing A] [IsDomain A] (I : Ideal A)
    (hI : I ≠ ⊥)
    (hloc : ∀ N : Ideal A, N.IsMaximal → ∃ p ∈ I, ∃ s ∉ N, ∀ y ∈ I, s * y ∈ Ideal.span {p}) :
    IsUnit (Submodule.map (Algebra.linearMap A (FractionRing A)) I) := by
  set K := FractionRing A
  set I' : Submodule A K := Submodule.map (Algebra.linearMap A K) I with hI'
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  have key : I' * (1 / I') = 1 := by
    refine le_antisymm (Submodule.mul_one_div_le_one) ?_
    by_contra hne
    set T : Ideal A := Submodule.comap (Algebra.linearMap A K) (I' * (1 / I')) with hT
    have hT1 : T ≠ ⊤ := by
      intro h
      apply hne
      rw [Submodule.one_le]
      have : (1 : A) ∈ T := h ▸ Submodule.mem_top
      simpa [hT] using this
    obtain ⟨N, hN, hTN⟩ := Ideal.exists_le_maximal T hT1
    obtain ⟨p, hpI, s, hsN, hs⟩ := hloc N hN
    have hs0 : s ≠ 0 := by
      rintro rfl; exact hsN N.zero_mem
    have hp0 : p ≠ 0 := by
      rintro rfl
      apply hI
      rw [eq_bot_iff]
      intro z hz
      have h := hs z hz
      rw [Set.singleton_zero, Ideal.span_zero, Ideal.mem_bot, mul_eq_zero] at h
      rcases h with h | h
      · exact absurd h hs0
      · simp [h]
    have hpK : algebraMap A K p ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ hinj]
    set y : K := algebraMap A K s / algebraMap A K p
    have hy : y ∈ 1 / I' := by
      rw [Submodule.mem_div_iff_forall_mul_mem]
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hw
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hs z hz)
      rw [Submodule.mem_one]
      refine ⟨c, ?_⟩
      rw [Algebra.linearMap_apply, div_mul_eq_mul_div, eq_div_iff hpK, ← map_mul, ← map_mul, hc]
    have hmem : algebraMap A K p * y ∈ I' * (1 / I') :=
      Submodule.mul_mem_mul (Submodule.mem_map_of_mem hpI) hy
    have : s ∈ T := by
      simp only [hT, Submodule.mem_comap, Algebra.linearMap_apply]
      convert hmem using 1
      simp only [y]
      rw [mul_div_assoc', mul_div_cancel_left₀ _ hpK]
    exact hsN (hTN this)
  exact ⟨⟨_, _, key, by rw [mul_comm]; exact key⟩, rfl⟩

theorem exists_eq_span_of_locallyPrincipal {A : Type u} [CommRing A] [IsDomain A] (I : Ideal A)
    (hI : I ≠ ⊥) (n : ℕ) (hF : HasFiniteFreeResolution A n I)
    (hloc : ∀ N : Ideal A, N.IsMaximal → ∃ p ∈ I, ∃ s ∉ N, ∀ y ∈ I, s * y ∈ Ideal.span {p}) :
    ∃ p : A, I = Ideal.span {p} := by
  set K := FractionRing A
  have hinj : Function.Injective (Algebra.linearMap A K) := IsFractionRing.injective A K
  have hu := isUnit_map_of_locallyPrincipal I hI hloc
  have hinv' : Module.Invertible A (hu.unit : Submodule A K) := inferInstance
  let e : I ≃ₗ[A] (Submodule.map (Algebra.linearMap A K) I) :=
    Submodule.equivMapOfInjective _ hinj I
  have hinvI' : Module.Invertible A (Submodule.map (Algebra.linearMap A K) I) :=
    Module.Invertible.congr (LinearEquiv.ofEq _ _ hu.unit_spec)
  have hinv : Module.Invertible A I := Module.Invertible.congr e.symm
  have hsf : IsStablyFree A I := HasFiniteFreeResolution.isStablyFree hF
  have hfree : Module.Free A I := Module.free_of_isStablyFree_of_invertible A I
  have hr : Module.finrank A I = 1 := Module.Invertible.finrank_eq_one A I
  let b : Module.Basis (Fin 1) A I := Module.finBasisOfFinrankEq A I hr
  refine ⟨(b 0 : A), le_antisymm ?_ ?_⟩
  · intro y hy
    have h := b.sum_repr ⟨y, hy⟩
    rw [Fin.sum_univ_one] at h
    rw [Ideal.mem_span_singleton']
    refine ⟨b.repr ⟨y, hy⟩ 0, ?_⟩
    have := congrArg Subtype.val h
    simpa [smul_eq_mul] using this
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (b 0).2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UniqueFactorizationRegularLocal.AuslanderBuchsbaum
