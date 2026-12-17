import Mathlib
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularQuotient
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
universe u

open IsLocalRing

noncomputable def spanImage {L : Type u} [CommRing L] {r : ℕ} (z : Fin r → L) (T : Finset (Fin r)) : Ideal L :=
  by classical exact Ideal.span ((T.image z : Finset L) : Set L)

theorem spanImage_eq {L : Type u} [CommRing L] {r : ℕ} (z : Fin r → L) (T : Finset (Fin r)) :
    spanImage z T = Ideal.span (z '' (T : Set (Fin r))) := by
  classical
  unfold spanImage; rw [Finset.coe_image]

theorem spanImage_insert {L : Type u} [CommRing L] {r : ℕ} (z : Fin r → L) (T : Finset (Fin r)) (j : Fin r) :
    spanImage z (insert j T) = spanImage z T ⊔ Ideal.span {z j} := by
  classical
  rw [spanImage_eq, spanImage_eq, Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, sup_comm]

theorem spanImage_le {L : Type u} [CommRing L] {r : ℕ} (z : Fin r → L) (T : Finset (Fin r)) (I : Ideal L)
    (h : ∀ i ∈ T, z i ∈ I) : spanImage z T ≤ I := by
  rw [spanImage_eq, Ideal.span_le]; rintro _ ⟨i, hi, rfl⟩; exact h i hi

theorem mem_spanImage {L : Type u} [CommRing L] {r : ℕ} (z : Fin r → L) {T : Finset (Fin r)} {i : Fin r} (h : i ∈ T) :
    z i ∈ spanImage z T := by
  rw [spanImage_eq]; exact Ideal.subset_span ⟨i, h, rfl⟩

theorem exists_ringKrullDim_eq_le_spanFinrank (Q : Type u) [CommRing Q] [IsLocalRing Q] [IsNoetherianRing Q] :
    ∃ n : ℕ, ringKrullDim Q = n ∧ n ≤ (maximalIdeal Q).spanFinrank := by
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal Q
  have h2 : (0 : WithBot ℕ∞) ≤ ringKrullDim Q := ringKrullDim_nonneg_of_nontrivial
  generalize ringKrullDim Q = d at h1 h2 ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h2 (by simp)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      have h3 : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((maximalIdeal Q).spanFinrank : ℕ∞) : WithBot ℕ∞) := h1
      have h4 := WithBot.coe_le_coe.1 h3
      simp at h4
    | coe n => exact ⟨n, rfl, by exact_mod_cast h1⟩

theorem isLocalRing_quotient_of_le_maximalIdeal {L : Type u} [CommRing L] [IsLocalRing L] (I : Ideal L) (h : I ≤ maximalIdeal L) :
    IsLocalRing (L ⧸ I) := by
  have : Nontrivial (L ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (fun e => by
    have := h (e ▸ Submodule.mem_top : (1 : L) ∈ I)
    exact (maximalIdeal.isMaximal L).ne_top ((Ideal.eq_top_iff_one _).2 this))
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RegularLocusOpen
