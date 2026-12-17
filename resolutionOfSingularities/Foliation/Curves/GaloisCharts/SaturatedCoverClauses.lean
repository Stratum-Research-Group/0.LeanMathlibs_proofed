import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

def SmoothLocalizationRegular : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (E : Subalgebra k L), Algebra.Smooth k E →
  ∀ P : Ideal E, P.IsPrime → ∀ O : Subalgebra k L, (O : Set L) = localizationSet k E P → IsRegularLocalRing O

def AwayMaximalContractsMaximal : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (E : Subalgebra k L), E.FG →
  ∀ h : L, h ∈ E → h ≠ 0 → ∀ (hle : E ≤ awaySubalgebra k E h) (p : Ideal (awaySubalgebra k E h)), p.IsMaximal →
    (p.comap (Subalgebra.inclusion hle)).IsMaximal

def LogCanonicalDescendsFromLocalization : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (B O : Subalgebra k L) (hBO : B ≤ O) [IsLocalRing O]
    (p : Ideal B), p.IsPrime → (∀ b : B, IsNonunitIn (O : Set L) (b : L) ↔ b ∈ p) →
    (∀ z ∈ O, ∃ b s : B, s ∉ p ∧ z = (b : L) / (s : L)) →
  ∀ (θB : Derivation k B B) (θO : Derivation k O O) (u : L), u ∈ O → ¬ IsNonunitIn (O : Set L) u →
    (∀ b : B, ((θB b : B) : L) = u * ((θO (Subalgebra.inclusion hBO b) : O) : L)) →
    LogCanonicalAt θO (maximalIdealOf k O) → LogCanonicalAt θB p

def SaturationLocallyPrincipal : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (E : Subalgebra k L),
    HasFractionField k E → Algebra.Smooth k E →
  ∀ δ : Derivation k L L, δ ≠ 0 → (∀ a ∈ E, δ a ∈ E) →
    (∀ O : Subalgebra k L, (∃ P : Ideal E, P.IsMaximal ∧ (O : Set L) = localizationSet k E P) → IsLogCanonicalAt k O ⇑δ) →
  ∀ P : Ideal E, P.IsMaximal → ∃ cP : L, cP ≠ 0 ∧ (∀ a ∈ localizationSet k E P, cP * δ a ∈ localizationSet k E P) ∧
    ∀ c' : L, (∀ a ∈ localizationSet k E P, c' * δ a ∈ localizationSet k E P) → c' / cP ∈ localizationSet k E P

def SaturationGeneratorOnOrbit : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (E : Subalgebra k L), E.FG → HasFractionField k E →
  ∀ H : Subgroup (L ≃ₐ[k] L), Finite H → (∀ σ ∈ H, E.map σ.toAlgHom = E) →
  ∀ δ : Derivation k L L, δ ≠ 0 → (∀ a ∈ E, δ a ∈ E) →
    (∀ P : Ideal E, P.IsMaximal → ∃ cP : L, cP ≠ 0 ∧ (∀ a ∈ localizationSet k E P, cP * δ a ∈ localizationSet k E P) ∧
      ∀ c' : L, (∀ a ∈ localizationSet k E P, c' * δ a ∈ localizationSet k E P) → c' / cP ∈ localizationSet k E P) →
  ∀ P : Ideal E, P.IsMaximal → ∃ h : E, h ∉ P ∧ (∀ σ ∈ H, σ (h : L) = h) ∧ ∃ c : L, c ≠ 0 ∧
    (∀ a ∈ E, c * δ a ∈ E) ∧ ∀ c' : L, (∀ a ∈ E, c' * δ a ∈ E) → (h : L) * c' / c ∈ E

def SaturationGeneratorOnBasicOpen : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (E : Subalgebra k L),
    E.FG → HasFractionField k E → Algebra.Smooth k E →
  ∀ δ : Derivation k L L, δ ≠ 0 → (∀ a ∈ E, δ a ∈ E) →
    (∀ O : Subalgebra k L, (∃ P : Ideal E, P.IsMaximal ∧ (O : Set L) = localizationSet k E P) → IsLogCanonicalAt k O ⇑δ) →
  ∀ h : E, h ≠ 0 → ∀ c : L, c ≠ 0 → (∀ a ∈ E, c * δ a ∈ E) →
    (∀ c' : L, (∀ a ∈ E, c' * δ a ∈ E) → (h : L) * c' / c ∈ E) →
    ∃ θ : Derivation k (awaySubalgebra k E (h : L)) (awaySubalgebra k E (h : L)),
      GeneratesSaturation δ θ ∧ ∀ p : Ideal (awaySubalgebra k E (h : L)), p.IsMaximal → LogCanonicalAt θ p

theorem existsLogCanonicalSaturationCover_of_local_generators (hG : SaturationLocallyPrincipal.{u}) (hC : SaturationGeneratorOnOrbit.{u}) (hA : SaturationGeneratorOnBasicOpen.{u}) : ExistsLogCanonicalSaturationCover.{u} := by
  intro k L _ _ _ _ E hfg hfr hsm H hH hHE δ hδ hδE hgood
  have hloc := hG k L E hfr hsm δ hδ hδE hgood
  let T : Set E := {h | h ≠ 0 ∧ (∀ σ ∈ H, σ (h : L) = h) ∧
    ∃ θ : Derivation k (awaySubalgebra k E (h : L)) (awaySubalgebra k E (h : L)),
      GeneratesSaturation δ θ ∧ ∀ p : Ideal (awaySubalgebra k E (h : L)), p.IsMaximal → LogCanonicalAt θ p}
  have hT : Ideal.span T = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨h, hhP, hinv, c, hc0, hcJ, hcgen⟩ := hC k L E hfg hfr H hH hHE δ hδ hδE hloc P hP
    have h0 : h ≠ 0 := fun e => hhP (e ▸ P.zero_mem)
    obtain ⟨θ, hθ⟩ := hA k L E hfg hfr hsm δ hδ hδE hgood h h0 c hc0 hcJ hcgen
    exact hhP (hle (Ideal.subset_span ⟨h0, hinv, θ, hθ⟩))
  have h1 : (1 : E) ∈ Submodule.span E T := by
    rw [← Ideal.span, hT]; exact Submodule.mem_top
  obtain ⟨s, hsT, hs1⟩ := Submodule.mem_span_finite_of_mem_span h1
  refine ⟨s.card, fun i => (s.equivFin.symm i : E), ?_, fun r => (hsT (s.equivFin.symm r).2).1,
    fun r => (hsT (s.equivFin.symm r).2).2.1, fun r => (hsT (s.equivFin.symm r).2).2.2⟩
  have hr : Set.range (fun i => (s.equivFin.symm i : E)) = (s : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (s.equivFin.symm i).2
    · intro hx; exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
  rw [hr, Ideal.eq_top_iff_one]
  exact hs1

end Foliation.Curves.GaloisCharts
