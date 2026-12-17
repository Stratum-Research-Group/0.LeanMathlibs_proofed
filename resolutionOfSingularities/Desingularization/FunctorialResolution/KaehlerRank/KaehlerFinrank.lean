import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.DimensionDecomposition
namespace Desingularization.FunctorialResolution.KaehlerRank.KaehlerFinrank
open Polynomial TensorProduct

universe u

section

private lemma finrank_kaehler_congr_of_algEquiv {k L F : Type u} [Field k] [CommRing L] [Nontrivial L] [Field F] [Algebra k L]
    [Algebra k F] (σ : L ≃ₐ[k] F) : Module.finrank L Ω[L⁄k] = Module.finrank F Ω[F⁄k] := by
  letI : Algebra F L := (σ.symm : F →+* L).toAlgebra
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq (fun c => (σ.symm.commutes c).symm)
  let θ : F ≃ₐ[F] L := AlgEquiv.ofRingEquiv (f := σ.symm.toRingEquiv) (fun _ => rfl)
  haveI : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_equiv θ
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k F L).finrank_eq, Module.finrank_baseChange]

private lemma rankAtStalk_bot_eq_finrank {k R S : Type u} [Field k] [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] [Algebra k R]
    [Algebra R S] [Algebra k S] [IsScalarTower k R S] (a : R) [IsLocalization.Away a S] :
    Module.rankAtStalk (Ω[S⁄k]) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum S) =
      Module.finrank (FractionRing R) Ω[FractionRing R⁄k] := by
  have ha : a ≠ 0 := fun h => by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := S) a
    rw [h, map_zero, isUnit_zero_iff] at hu
    exact zero_ne_one hu
  have hF : IsUnit (algebraMap R (FractionRing R) a) :=
    IsUnit.mk0 _ ((IsFractionRing.injective R (FractionRing R)).ne_iff' (map_zero _) |>.2 ha)
  letI : Algebra S (FractionRing R) := (IsLocalization.Away.lift a hF).toAlgebra
  haveI : IsScalarTower R S (FractionRing R) := IsScalarTower.of_algebraMap_eq (fun r =>
    (IsLocalization.Away.lift_eq (S := S) a hF r).symm)
  haveI : IsFractionRing S (FractionRing R) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers a) S (FractionRing R)
  haveI : IsScalarTower k S (FractionRing R) := IsScalarTower.of_algebraMap_eq (fun c => by
    rw [IsScalarTower.algebraMap_apply k R (FractionRing R), IsScalarTower.algebraMap_apply R S (FractionRing R),
      ← IsScalarTower.algebraMap_apply k R S])
  let L := Localization.AtPrime (⊥ : Ideal S)
  haveI : IsFractionRing S L := by
    have key : ∀ N : Submonoid S, N = nonZeroDivisors S → IsLocalization N L → IsFractionRing S L :=
      fun N h hl => by subst h; exact hl
    exact key _ Ideal.primeCompl_bot Localization.isLocalization
  haveI : Algebra.FormallyEtale S L := Algebra.FormallyEtale.of_isLocalization (⊥ : Ideal S).primeCompl
  let σ : L ≃ₐ[S] FractionRing R := IsLocalization.algEquiv (nonZeroDivisors S) L (FractionRing R)
  let σk : L ≃ₐ[k] FractionRing R := σ.restrictScalars k
  rw [Module.rankAtStalk_eq_finrank_tensorProduct]
  show Module.finrank L (L ⊗[S] Ω[S⁄k]) = _
  rw [(KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k S L).finrank_eq]
  exact finrank_kaehler_congr_of_algEquiv σk

lemma _root_.Desingularization.FunctorialResolution.KaehlerRank.finrank_fiber_kaehler_add_one {k R S : Type u} [Field k] [CommRing R] [IsDomain R] [CommRing S] [Algebra k R]
    [Algebra R S] [Algebra k S] [IsScalarTower k R S] [Algebra k[X] S] [IsScalarTower k k[X] S]
    [Algebra.Smooth k[X] S] (a : R) [IsLocalization.Away a S] (P : PrimeSpectrum S) :
    Module.finrank P.asIdeal.ResidueField (P.asIdeal.ResidueField ⊗[S] Ω[S⁄k[X]]) + 1 =
      Module.finrank (FractionRing R) Ω[FractionRing R⁄k] := by
  have hnt : Nontrivial S := ⟨⟨0, 1, fun h => P.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ P.asIdeal.zero_mem))⟩⟩
  have ha : a ≠ 0 := fun h => by
    have hu := IsLocalization.Away.algebraMap_isUnit (S := S) a
    rw [h, map_zero, isUnit_zero_iff] at hu
    exact zero_ne_one hu
  haveI : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers a) S
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : Algebra.FinitePresentation k[X] S := Algebra.Smooth.finitePresentation
  haveI : Module.Finite S Ω[S⁄k[X]] := KaehlerDifferential.finite _ _
  haveI : Module.Flat S Ω[S⁄k[X]] := inferInstance
  rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.finrank_fibre_eq_rankAtStalk,
    ← Module.rankAtStalk_eq_of_le_of_finite_of_flat (Ω[S⁄k[X]]) (p := ⟨⊥, Ideal.isPrime_bot⟩) (q := P)
      (show (⊥ : Ideal S) ≤ P.asIdeal from bot_le),
    ← _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.DimensionDecomposition.rankAtStalk_kaehler_eq_add_one (k := k)]
  exact rankAtStalk_bot_eq_finrank a

end

end Desingularization.FunctorialResolution.KaehlerRank.KaehlerFinrank
