import Foliation.AllRanks.Local.Slicing.LogDerivationLiftDescent
import Foliation.AllRanks.Local.Slicing.DerivationRestrictSlice
import Foliation.AllRanks.Local.Slicing.SliceDerivationsGenerate
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem exists_regular_system_of_parameters (S : Type u) [CommRing S] [IsRegularLocalRing S] :
    ∃ (m : ℕ) (y : Fin m → S), Ideal.span (Set.range y) = maximalIdeal S ∧
      ringKrullDim S = ((Fintype.card (Fin m) : ℕ∞) : WithBot ℕ∞) := by
  classical
  obtain ⟨s, hcard, hspan⟩ :=
    Submodule.FG.exists_span_finset_card_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal S))
  refine ⟨s.card, fun j => (s.equivFin.symm j : S), ?_, ?_⟩
  · have hr : Set.range (fun j : Fin s.card => (s.equivFin.symm j : S)) = (s : Set S) := by
      ext z
      constructor
      · rintro ⟨j, rfl⟩; exact (s.equivFin.symm j).2
      · intro hz; exact ⟨s.equivFin ⟨z, hz⟩, by simp⟩
    rw [hr]; exact hspan
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal (R := S), Fintype.card_fin, hcard]
    rfl

theorem exists_dual_derivations_of_indEtale (K : IntermediateField k E) [Algebra.IsAlgebraic K E] {S T : Subalgebra k E} (hST : IsLocalIndEtaleOver S T)
    [IsRegularLocalRing S] [Algebra.EssFiniteType k S] [IsLocalRing T]
    (hfr : ∀ x ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) :
    ∃ (m : ℕ) (y : Fin m → S) (θ : Fin m → Derivation k E E),
      Ideal.span (Set.range y) = maximalIdeal S ∧
      Ideal.span (Set.range fun j => (⟨(y j : E), hST.1 (y j).2⟩ : T)) = maximalIdeal T ∧
      (∀ i, ∀ t ∈ T, θ i t ∈ T) ∧ ∀ i j, θ i (y j : E) = if i = j then 1 else 0 := by
  classical
  obtain ⟨m, y, hspan, hdim⟩ := exists_regular_system_of_parameters S
  obtain ⟨d, hd⟩ := exists_dual_derivations (k := k) (O := S) y hspan hdim
  choose θ hθ using fun i => exists_derivation_extend_of_subalgebra_algebraic S K hfr (d i)
  have hTT : ∀ i, ∀ t ∈ T, θ i t ∈ T := fun i =>
    derivation_mapsTo_of_isLocalIndEtaleOver_of_mapsTo_into hST fun s hs => hST.1 (by rw [hθ i ⟨s, hs⟩]; exact (d i ⟨s, hs⟩).2)
  refine ⟨m, y, θ, hspan, ?_, hTT, fun i j => ?_⟩
  · obtain ⟨h, hie⟩ := hST
    let _ : Algebra S T := (Subalgebra.inclusion h).toRingHom.toAlgebra
    have e := map_maximalIdeal_of_localIndEtale hie
    rw [← e, ← hspan, Ideal.map_span, ← Set.range_comp]
    rfl
  · rw [hθ i (y j), hd i j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]

end Foliation.AllRanks.Local.Slicing
