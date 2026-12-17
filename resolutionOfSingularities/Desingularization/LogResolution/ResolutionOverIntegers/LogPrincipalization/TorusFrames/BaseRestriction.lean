import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.WittVectorRepresentatives
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

namespace BaseRestriction
variable {Λ K K₂ : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] [Algebra K K₂]
  [IsScalarTower Λ K K₂]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] [Algebra Λ (WittVector p O)]
variable {Vp : PerfectCompleteValuation p O}

lemma mem_comapBase {R' : Subalgebra Λ K₂} {x : K} : x ∈ comapBase (K := K) R' ↔ algebraMap K K₂ x ∈ R' := Iff.rfl

lemma isUnitIn_comapBase_iff {R' : Subalgebra Λ K₂} {x : K} : IsUnitIn (comapBase (K := K) R') x ↔ IsUnitIn R' (algebraMap K K₂ x) := by
  unfold IsUnitIn
  rw [mem_comapBase, mem_comapBase, map_inv₀]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero _).2 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero _).1 h2, h3⟩

noncomputable def restrictToBase (X : UntiltPoint Vp Λ K₂) : UntiltPoint Vp Λ K where
  ξ := X.ξ
  dist := X.dist
  R := comapBase (K := K) X.R
  η := X.η.comp (((IsScalarTower.toAlgHom Λ K K₂).comp (comapBase (K := K) X.R).val).codRestrict X.R (fun x => x.2))
  ker x := by
    rw [isUnitIn_comapBase_iff]
    exact X.ker _

lemma restrict_eta (X : UntiltPoint Vp Λ K₂) {f : K} (h : f ∈ (restrictToBase (K := K) X).R) :
    (restrictToBase (K := K) X).η ⟨f, h⟩ = X.η ⟨algebraMap K K₂ f, h⟩ := rfl

lemma dominates_comapBase {A B : Subalgebra Λ K₂} (h : Dominates A B) : Dominates (comapBase (K := K) A) (comapBase (K := K) B) := by
  refine ⟨fun x hx => h.1 hx, fun f ⟨hf, hn⟩ => ⟨h.1 hf, fun hU => ?_⟩⟩
  rw [isUnitIn_comapBase_iff] at hU hn
  exact (h.2 ⟨hf, hn⟩).2 hU

lemma le_normalize {K' : Type u} [Field K'] [Algebra Λ K'] (B : Subalgebra Λ K') : B ≤ normalization B := by
  intro x hx
  refine Algebra.subset_adjoin ?_
  have := @isIntegral_algebraMap B K' _ _ _ ⟨x, hx⟩
  simpa using this

lemma le_locAt {K' : Type u} [Field K'] [Algebra Λ K'] (B : Subalgebra Λ K') (q : Ideal B) : B ≤ localizationAt B q :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

lemma le_comapBase_of_mem_spec_torsorChart {A : Subalgebra Λ K} {m₁ m₂ : K} {r : ℕ} {T : K₂} {R' : Subalgebra Λ K₂}
    (hR' : R' ∈ spec (radiusTorsorChart A m₁ m₂ r T)) : A ≤ comapBase (K := K) R' := by
  obtain ⟨q, -, rfl⟩ := hR'
  intro a ha
  rw [mem_comapBase]
  refine le_locAt _ q (le_normalize _ (Algebra.subset_adjoin (Or.inl ?_)))
  exact ⟨a, ha, rfl⟩

end BaseRestriction
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
