import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.MonomialPowerIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.RegularQuotientOfLinearIndependent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal

variable {B : Type*} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] {ι : Type*} [Fintype ι]

theorem isRegularLocalRing_of_span_eq_maximalIdeal (f : ι → B) (hspan : Ideal.span (Set.range f) = maximalIdeal B)
    (hdim : ringKrullDim B = ((Fintype.card ι : ℕ) : WithBot ℕ∞)) : IsRegularLocalRing B := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have h1 : (maximalIdeal B).spanFinrank ≤ Fintype.card ι := by
    rw [← hspan]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range f)).trans ?_
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans ?_
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hdim]
  exact_mod_cast h1

theorem linearIndependent_toCotangent_of_span_eq_maximalIdeal (f : ι → B) (hf : ∀ i, f i ∈ maximalIdeal B)
    (hspan : Ideal.span (Set.range f) = maximalIdeal B)
    (hdim : ringKrullDim B = ((Fintype.card ι : ℕ) : WithBot ℕ∞)) :
    LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨f i, hf i⟩) := by
  have hreg := isRegularLocalRing_of_span_eq_maximalIdeal f hspan hdim
  have hfin := (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp hreg
  rw [hdim] at hfin
  have hcard : Fintype.card ι = Module.finrank (ResidueField B) (CotangentSpace B) := by
    exact_mod_cast hfin.symm
  refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ hcard
  set g : ι → maximalIdeal B := fun i => ⟨f i, hf i⟩
  have hs : Submodule.span B (Set.range g) = ⊤ := by
    apply Submodule.map_injective_of_injective (Submodule.injective_subtype (maximalIdeal B))
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hspan
  have := (CotangentSpace.span_image_eq_top_iff (R := B) (s := Set.range g)).mpr hs
  rw [← Set.range_comp] at this
  exact this.ge

variable (f : ι → B) (hf : ∀ i, f i ∈ maximalIdeal B)
  (hli : LinearIndependent (ResidueField B) (fun i => (maximalIdeal B).toCotangent ⟨f i, hf i⟩))
include hli

theorem isPrime_span_image (hreg0 : IsRegularLocalRing B) (S : Set ι) : (Ideal.span (f '' S)).IsPrime := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hli' : LinearIndependent (ResidueField B)
      (fun j : S => (maximalIdeal B).toCotangent ⟨f j, hf j⟩) :=
    hli.comp (fun j : S => (j : ι)) Subtype.val_injective
  obtain ⟨_, hreg⟩ := Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.exists_isRegularLocalRing_quotient_span_of_linearIndependent (fun j : S => f j) (fun j => hf j) hli'
  have hdom := IsRegularLocalRing.isDomain (B ⧸ Ideal.span (Set.range (fun j : S => f j)))
  rw [Ideal.Quotient.isDomain_iff_prime] at hdom
  rwa [Set.image_eq_range]

theorem notMem_span_image_of_notMem {S : Set ι} {i : ι} (hi : i ∉ S) : f i ∉ Ideal.span (f '' S) := by
  intro hmem
  set s' : Set (maximalIdeal B) := (fun j => (⟨f j, hf j⟩ : maximalIdeal B)) '' S
  have h1 : Submodule.map (maximalIdeal B).subtype (Submodule.span B s') =
      Ideal.span (f '' S) := by
    rw [Submodule.map_span, ← Set.image_comp]
    rfl
  rw [← h1] at hmem
  obtain ⟨y, hy, hyf⟩ := Submodule.mem_map.mp hmem
  have hy' : y = ⟨f i, hf i⟩ := Subtype.ext hyf
  subst hy'
  have h2 : (maximalIdeal B).toCotangent ⟨f i, hf i⟩ ∈
      Submodule.span B ((maximalIdeal B).toCotangent '' s') := by
    rw [← Submodule.map_span]
    exact Submodule.mem_map_of_mem hy
  rw [← Submodule.restrictScalars_span B (ResidueField B) Ideal.Quotient.mk_surjective,
    Submodule.restrictScalars_mem, ← Set.image_comp] at h2
  exact hli.notMem_span_image hi h2

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.MonomialPowerIdeal
