import Foliation.AllRanks.Local.GradedData.NormalisationRegular
import Foliation.AllRanks.Local.GradedData.KummerGradingLocal
import Foliation.Curves.LocalToGlobal.GradedNormalizationAssembly
import Foliation.Curves.LocalToGlobal.HomogeneousBlockBases
import Foliation.Curves.LocalToGlobal.KummerTransport

universe u

namespace Foliation.AllRanks.Local.GradedData

set_option linter.style.haveILetI false

open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels Curves.GlobalStep Curves.LocalToGlobal IsLocalRing

section main

variable {k K L : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L]
  [Algebra k L] [IsScalarTower k K L]

theorem localizationAt_otv_eq_localization (y : Subalgebra k K) (M : Ideal (normalizationInExtension (L := L) y)) (hM : M.IsMaximal) :
    ∃ M' : Ideal (integralClosure (y.map (IsScalarTower.toAlgHom k K L)) L), M'.IsMaximal ∧
      ((Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M : Subalgebra k L) : Set L) =
        {x | ∃ a b : integralClosure (y.map (IsScalarTower.toAlgHom k K L)) L, b ∉ M' ∧ x = (a : L) / (b : L)} := by
  haveI := hM.isPrime
  refine ⟨M.comap (normalizationEquivIntegralClosure (L := L) y).toRingHom, Ideal.comap_isMaximal_of_surjective _
    (normalizationEquivIntegralClosure (L := L) y).surjective, ?_⟩
  rw [coe_localizationAt_eq_fractions]
  ext x
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨(normalizationEquivIntegralClosure (L := L) y).symm a, (normalizationEquivIntegralClosure (L := L) y).symm b,
      by rw [Ideal.mem_comap]; simpa using hb, rfl⟩
  · rintro ⟨a, b, hb, rfl⟩
    exact ⟨normalizationEquivIntegralClosure (L := L) y a, normalizationEquivIntegralClosure (L := L) y b, hb, rfl⟩

theorem finite_inertiaSubgroup {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (M : Ideal (normalizationInExtension (L := L) y)) : Finite (inertiaSubgroup y M) := by
  obtain ⟨-, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hFin
  infer_instance

noncomputable def kummerGradedStateOfNormalized {y : Subalgebra k K} {r m : ℕ} {G : Fin r → K} {n : Fin r → L} {ζ : L}
    {M : Ideal (normalizationInExtension (L := L) y)} (hS : KummerRootData y m G n ζ (normalizationInExtension (L := L) y)) (hW : PartOfRegularParametersAt n (normalizationInExtension (L := L) y) M)
    (hnorm : ∀ a : Fin r → ℤ, IsInBaseField (K := K) (laurentMonomial n a) ↔ a ∈ inertiaInvariantExponents (K := K) n (normalizationInExtension (L := L) y) M) :
    KummerGradedState k K y L where
  r := r
  m := m
  one_le_m := hS.2.2.2.2.1
  n := n
  pow_eq_base i := ⟨G i, hS.2.2.2.2.2.1 i, hS.2.2.2.2.2.2.1 i⟩
  root_ne_zero := root_ne_zero_of_partOfRegularParametersAt hW
  ζ := ζ
  hζ := hS.2.2.2.2.2.2.2.1
  adjoin_eq_top := hS.2.2.2.2.2.2.2.2.1
  normalLocalRing := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M
  normalLocalRing_eq_localization := localizationAt_otv_eq_localization y M hW.1
  isRegularLocalRing := hW.2.1
  root_mem_nonunit := hW.2.2.1
  roots_independent_mod_sq := hW.2.2.2
  inertia := inertiaSubgroup y M
  finite_inertia := finite_inertiaSubgroup hS M
  inertia_sub_nonunit := (isInertiaOverring_of_partOfRegularParametersAt hS hW).inertia_sub_hasNoInverseIn
  monomial_mem_base_iff a := hnorm a

theorem kummerNormalisationRegularEssEtale : KummerNormalisationRegularEssEtale.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hH
  obtain ⟨hS, hW, hnorm⟩ := hH
  obtain rfl := eq_otv_of_kummerRootData hS
  haveI : IsLocalRing y := hS.1
  haveI : IsNoetherianRing y := hS.2.1
  haveI : IsIntegrallyClosed y := hS.2.2.1
  obtain ⟨hreg, hdim, -, hle, -, hess, -, hnOs, hnm, hcrit⟩ :=
    kummerGradedState_osh_regular_essentiallyEtale y hS.2.2.2.1 (kummerGradedStateOfNormalized hS hW hnorm)
  haveI : IsLocalRing (normalisationInKummerField y n) := hreg.toIsLocalRing
  refine ⟨⟨hle, hess⟩, hreg, hdim, fun i => ⟨hnOs i, ?_⟩, fun c hc hsq i => ?_⟩
  · exact (isNonunitIn_iff_not_isUnit _ (⟨n i, hnOs i⟩ : normalisationInKummerField y n)).2 ((IsLocalRing.mem_maximalIdeal _).1 (hnm i))
  · obtain ⟨z, hz, hzeq⟩ := hsq
    have hz' : z ∈ maximalIdeal (normalisationInKummerField y n) ^ 2 := by
      have := hz
      rw [SetLike.mem_coe, maximalIdealOf_eq_maximalIdeal] at this
      exact this
    have hsum : (∑ i, (⟨c i, hc i⟩ : normalisationInKummerField y n) * ⟨n i, hnOs i⟩) = z := by
      apply Subtype.ext
      rw [hzeq]
      simp
    have h1 := hcrit (fun i => ⟨c i, hc i⟩) (hsum ▸ hz') i
    exact (isNonunitIn_iff_not_isUnit _ (⟨c i, hc i⟩ : normalisationInKummerField y n)).2 ((IsLocalRing.mem_maximalIdeal _).1 h1)

theorem kummerNormalisationRegularParameters : KummerNormalisationRegularParameters.{u} := by
  intro k K L _ _ _ _ _ _ _ _ y r m G n ζ Ot M hH e he
  obtain ⟨hS, hW, hnorm⟩ := hH
  obtain rfl := eq_otv_of_kummerRootData hS
  haveI : IsLocalRing y := hS.1
  haveI : IsNoetherianRing y := hS.2.1
  haveI : IsIntegrallyClosed y := hS.2.2.1
  obtain ⟨hreg, hdim, -, -, -, -, -, hnOs, hnm, hcrit⟩ :=
    kummerGradedState_osh_regular_essentiallyEtale y hS.2.2.2.1 (kummerGradedStateOfNormalized hS hW hnorm)
  have hn0 := root_ne_zero_of_partOfRegularParametersAt hW
  have H : IsKummerGradingDatum m n (inertiaSubgroup y M) (baseRingInExtension (L := L) y) := hyp_of_normalised_partOfRegularParametersAt hS hW (fun a ha => (hnorm a).2 ha)
  have HT := isInertiaOverring_of_partOfRegularParametersAt hS hW
  have hOn := baseRingInExtension_integrallyClosed_of_kummerRootData hS
  obtain ⟨-, hFin⟩ := isGalois_of_kummerRootData hS
  haveI := hFin
  haveI : Fintype (inertiaSubgroup y M) := Fintype.ofFinite _
  haveI : IsLocalRing (baseRingInExtension (L := L) y) := (subalgebraInExtensionEquiv (L := L) y).toRingEquiv.isLocalRing
  classical
  let R := kummerIntegralClosure K (baseRingInExtension (L := L) y) n
  haveI : IsRegularLocalRing R := hreg
  haveI : IsLocalRing R := hreg.toIsLocalRing
  haveI : IsNoetherianRing R := inferInstance
  let rep : KummerGradingGroup H.ne_zero (inertiaSubgroup y M) → (Fin r → ℤ) := fun χ => χ.down.out
  have hrep : ∀ χ, (QuotientAddGroup.mk (rep χ) : KummerLatticeQuotient H.ne_zero (inertiaSubgroup y M)) = χ.down :=
    fun χ => QuotientAddGroup.out_eq' χ.down
  letI := kummerGradedRing H hrep
  letI := instFintypeKummerGradingGroup H
  haveI := isLocalRing_kummerGradingPiece_zero H hrep hOn
  have hm := homogeneous_mem_maximalIdeal_kummerIntegralClosure H hrep hOn HT
  have hGO : ∀ i, n i ^ m ∈ baseRingInExtension (L := L) y := fun i => by
    rw [hS.2.2.2.2.2.2.1 i]; exact mem_baseRingInExtension.2 ⟨G i, hS.2.2.2.2.2.1 i, rfl⟩
  let u : Fin r → R := fun i => ⟨n i, hnOs i⟩
  have hu : ∀ i, u i ∈ maximalIdeal R := hnm
  have hu𝒜 : ∀ i, ∃ χ, u i ∈ kummerGradingPiece K (baseRingInExtension (L := L) y) n rep χ := fun i => ⟨_, root_mem_piece H hrep hGO i⟩
  have hli := linearIndependent_cotangent_of_coeff_mem_maximalIdeal u hu hcrit
  obtain ⟨t, χ, yv, hy𝒜, hcard, hspan, -⟩ := exists_homogeneous_regular_completion (kummerGradingPiece K (baseRingInExtension (L := L) y) n rep) hm u hu hu𝒜 hli
  have hfin : Module.finrank (ResidueField R) (CotangentSpace R) = e := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace (R := R)).mp hreg
    have h2 : ringKrullDim R = ringKrullDim y := hdim
    rw [h2, he] at h1
    exact_mod_cast h1
  have hcard' : r + t = e := hcard.trans hfin
  have hr : r ≤ e := by omega
  let N : Fin e → L := fun l =>
    if h : (l : ℕ) < r then n ⟨l, h⟩ else ((yv ⟨(l : ℕ) - r, by have := l.2; omega⟩ : maximalIdeal R) : L)
  have hNlt : ∀ (l : Fin e) (h : (l : ℕ) < r), N l = n ⟨l, h⟩ := fun l h => by simp only [N, dif_pos h]
  have hNge : ∀ (l : Fin e) (h : ¬ (l : ℕ) < r),
      N l = ((yv ⟨(l : ℕ) - r, by have := l.2; omega⟩ : maximalIdeal R) : L) := fun l h => by
    simp only [N, dif_neg h]
  have key : ∀ x : R, x ∈ Ideal.span {z : R | ∃ l, (z : L) = N l} ↔ IsNonunitIn (R : Set L) (x : L) := by
    intro x
    have hset : {z : R | ∃ l, (z : L) = N l} =
        Set.range u ∪ Set.range fun j => ((yv j : maximalIdeal R) : R) := by
      ext z
      constructor
      · rintro ⟨l, hl⟩
        by_cases h : (l : ℕ) < r
        · left
          exact ⟨⟨l, h⟩, Subtype.ext (by rw [hl, hNlt l h])⟩
        · right
          exact ⟨⟨(l : ℕ) - r, by have := l.2; omega⟩, Subtype.ext (by rw [hl, hNge l h])⟩
      · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
        · exact ⟨Fin.castLE hr i, by rw [hNlt _ i.2]; rfl⟩
        · refine ⟨⟨(j : ℕ) + r, by omega⟩, ?_⟩
          have h : ¬ ((j : ℕ) + r < r) := by omega
          rw [hNge _ h]
          congr 3
          ext; simp
    rw [hset, hspan]
    exact ((isNonunitIn_iff_not_isUnit _ x).trans (IsLocalRing.mem_maximalIdeal _).symm).symm
  refine ⟨hr, N, fun i => ?_, fun l => ?_, fun x => key x⟩
  · rw [hNlt _ i.2]; rfl
  · by_cases h : (l : ℕ) < r
    · rw [hNlt l h]
      refine ⟨hnOs _, 1, Pi.single ⟨l, h⟩ 1, ?_⟩
      simp [laurentMonomial, Pi.single_apply, Finset.prod_ite_eq']
    · rw [hNge l h]
      obtain ⟨c, hc⟩ := hy𝒜 ⟨(l : ℕ) - r, by have := l.2; omega⟩
      exact ⟨((yv _ : maximalIdeal R) : R).2, c, rep (χ _), hc⟩

end main

end Foliation.AllRanks.Local.GradedData
