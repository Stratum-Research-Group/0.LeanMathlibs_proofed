import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CenterValuationRank
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_ringKrullDim_le_of_fg [IsNoetherianRing k] {e : ℕ} (hk : ringKrullDim k ≤ e) {A : Subalgebra k K} (hA : A.FG) :
    ∃ n : ℕ, ringKrullDim A ≤ n := by
  have hft : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  refine ⟨e + n, (ringKrullDim_le_of_surjective f.toRingHom hf).trans ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  push_cast
  gcongr

theorem exists_ringKrullDim_chart_le_of_isNormalVariety [IsNoetherianRing k] {e : ℕ} (hk : ringKrullDim k ≤ e) {X : PointSpace k K} (hX : IsNormalVariety X) :
    ∃ d : ℕ, ∀ R ∈ X, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ ∃ p : Ideal A, p.IsPrime ∧ R = localizationAt A p ∧
      ringKrullDim A ≤ d := by
  obtain ⟨⟨s, hs, -, hch, hXs⟩, -⟩ := hX
  have hb : ∀ A ∈ s, ∃ n : ℕ, ringKrullDim A ≤ n := fun A hA => exists_ringKrullDim_le_of_fg hk (hch A hA).1
  choose! f hf using hb
  obtain ⟨d, hd⟩ := (hs.image f).bddAbove
  refine ⟨d, fun R hR => ?_⟩
  rw [hXs] at hR
  obtain ⟨A, hA, p, hp, rfl⟩ := Set.mem_iUnion₂.1 hR
  exact ⟨A, hch A hA, p, hp, rfl, (hf A hA).trans (by exact_mod_cast hd ⟨A, hA, rfl⟩)⟩

theorem localizationAt_isLocalRing_isNoetherianRing {A : Subalgebra k K} [IsNoetherianRing A] {p : Ideal A} (hp : p.IsPrime) :
    ∃ (_ : IsLocalRing (localizationAt A p)) (_ : IsNoetherianRing (localizationAt A p)), ringKrullDim (localizationAt A p) ≤ ringKrullDim A := by
  let _ : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  have hL : IsLocalization.AtPrime (localizationAt A p) p := isLocalization_atPrime_localizationAt hp (le_localizationAt A p)
  refine ⟨IsLocalization.AtPrime.isLocalRing (localizationAt A p) p,
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (localizationAt A p)]
  exact Ideal.height_le_ringKrullDim_of_isPrime

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension
