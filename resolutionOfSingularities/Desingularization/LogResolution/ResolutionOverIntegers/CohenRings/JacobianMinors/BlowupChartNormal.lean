import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.ChartGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing MvPolynomial
universe u

section
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

theorem affineBlowupTower_fg (A : Subalgebra Λ KY) (hA : A.FG) (x : KY) (g : ℕ → KY) : ∀ n, (BlowupRegularSequence.affineBlowupTower A x g n).FG
  | 0 => hA
  | n + 1 => by
    show (BlowupRegularSequence.adjoinSingleton _ _).FG
    rw [BlowupRegularSequence.adjoinSingleton, Algebra.adjoin_union, Algebra.adjoin_eq]
    have h1 : (Algebra.adjoin Λ ({g n / x} : Set KY)).FG := by
      simpa using Subalgebra.fg_adjoin_finset ({g n / x} : Finset KY)
    exact (affineBlowupTower_fg A hA x g n).sup h1

theorem blowupChart_insert_image_eq_affineBlowupTower (A : Subalgebra Λ KY) {x : KY} (hx0 : x ≠ 0) (g : ℕ → KY) (r : ℕ) :
    blowupChart A (insert x (g '' Set.Iio r)) x = BlowupRegularSequence.affineBlowupTower A x g r := by
  rw [BlowupRegularSequence.affineBlowupTower_eq_adjoin, blowupChart, Set.image_insert_eq, div_self hx0, Set.image_image, Set.union_insert,
    Set.insert_eq_of_mem (Set.mem_union_left _ A.one_mem)]
end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {KY : Type u} [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] {N : ℕ}

theorem isNormalAffineChart_blowupChart_of_isRegularSequence [IsDomain Λ] [IsNoetherianRing Λ] (hΛ : IsRegularRing Λ) (A : Subalgebra Λ KY)
    (E : MvPolynomial (Fin N) Λ ≃ₐ[Λ] A) (hA : IsFractionField A) (x' : MvPolynomial (Fin N) Λ)
    (g : ℕ → MvPolynomial (Fin N) Λ) (r : ℕ)
    (hrs : BlowupRegularSequence.IsRegularSequence A (E.toRingEquiv x') (fun n => E.toRingEquiv (g n)) r)
    (hq : IsRegularRing (A ⧸ BlowupRegularSequence.prefixIdeal A (E.toRingEquiv x') (fun n => E.toRingEquiv (g n)) r)) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (blowupChart A (insert (E x' : KY) ((fun n => (E (g n) : KY)) '' Set.Iio r)) (E x' : KY)) ∧
      ∀ R ∈ spec (blowupChart A (insert (E x' : KY) ((fun n => (E (g n) : KY)) '' Set.Iio r)) (E x' : KY)),
        Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IsRegularWithParameter R (E x' : KY) := by
  have hB0 := chartAxioms_of_isNoetherianRing Λ
  have hx0 : (E x' : KY) ≠ 0 := hrs.1
  have heq := blowupChart_insert_image_eq_affineBlowupTower A hx0 (fun n => (E (g n) : KY)) r
  rw [heq]
  have hAr : IsRegularRing A := IsRegularRing.of_ringEquiv E.toRingEquiv
  have : IsNoetherianRing A := inferInstance
  have hreg : ∀ R ∈ spec (BlowupRegularSequence.affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IsRegularWithParameter R (E x' : KY) := by
    intro R hR
    obtain ⟨h1, h2⟩ := BlowupRegularSequence.exists_isRegularLocalRing_of_mem_spec_affineBlowupTower A hAr (E.toRingEquiv x') (fun n => E.toRingEquiv (g n)) r hrs hq hR
    have hle : BlowupRegularSequence.affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r ≤ R := ((hB0.spec_iff).1 hR).2.1
    exact ⟨h1, hle (BlowupRegularSequence.le_affineBlowupTower A _ _ r (E x').2), fun h => by obtain ⟨_, hp⟩ := h2 h.2; exact hp⟩
  have hAle := BlowupRegularSequence.le_affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r
  refine ⟨⟨?_, ?_, ?_⟩, hreg⟩
  · exact affineBlowupTower_fg A ((Subalgebra.fg_iff_finiteType _).2 (Algebra.FiniteType.equiv inferInstance E)) _ _ r
  · intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
    exact ⟨a, hAle ha, b, hAle hb, hb0, rfl⟩
  · intro z hz
    refine hB0.mem_local.2 (fun R hR => ?_)
    obtain ⟨hRr, -, -⟩ := hreg R hR
    have hle : BlowupRegularSequence.affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r ≤ R := ((hB0.spec_iff).1 hR).2.1
    have : IsIntegrallyClosed R := (Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain R).2
    have : IsFractionRing R KY := IsFractionRing.of_field _ _ (fun z => by
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA z
      exact ⟨⟨a, hle (hAle ha)⟩, ⟨b, hle (hAle hb)⟩, rfl⟩)
    let _ : Algebra (BlowupRegularSequence.affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r) R :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower (BlowupRegularSequence.affineBlowupTower A (E x' : KY) (fun n => (E (g n) : KY)) r) R KY :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hz' : IsIntegral R z := hz.tower_top
    obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).1 hz'
    exact y.2
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
