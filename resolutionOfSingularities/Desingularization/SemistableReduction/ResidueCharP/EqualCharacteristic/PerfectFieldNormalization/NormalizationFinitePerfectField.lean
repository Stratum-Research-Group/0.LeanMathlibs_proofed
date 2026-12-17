import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.PerfectFieldFoundations
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.FiniteNormalization.IntegralClosureFG
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

open Algebra

theorem isNoetherian_integralClosure_of_finiteType_of_perfectField (C R K : Type u) [Field C] [PerfectField C] [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Algebra C R] [Algebra.FiniteType C R]
    [Field K] [Algebra R K] [FaithfulSMul R K] [Algebra.IsAlgebraic R K] [Algebra.EssFiniteType R K] :
    IsNoetherian R (integralClosure R K) := by
  classical
  obtain ⟨p, hpC⟩ := ExpChar.exists C
  have : ExpChar R p := expChar_of_injective_algebraMap (algebraMap C R).injective p
  let L := FractionRing R
  let := FractionRing.liftAlgebra R K
  have := FractionRing.isScalarTower_liftAlgebra R K
  have : ExpChar L p := expChar_of_injective_algebraMap (IsFractionRing.injective R L) p
  have : ExpChar K p := expChar_of_injective_algebraMap (algebraMap L K).injective p
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.extendScalars (R := R) (IsFractionRing.injective R L)
  have : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp R L K
  have : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let E := separableClosure L K
  have : ExpChar E p := expChar_of_injective_algebraMap (algebraMap L E).injective p
  have : FiniteDimensional E K := Module.Finite.of_restrictScalars_finite L E K
  obtain ⟨e, he⟩ := (IsPurelyInseparable.hasExponent_iff' E K p).1 inferInstance
  have : FiniteDimensional L E := inferInstance
  have : IsScalarTower R E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hNE : IsNoetherian R (integralClosure R E) := IsIntegralClosure.isNoetherian R L E (integralClosure R E)
  let V : Submodule R K := (Subalgebra.toSubmodule (integralClosure R E)).map (IsScalarTower.toAlgHom R E K).toLinearMap
  have hV : IsNoetherian R V := by
    have hfgNE : (Subalgebra.toSubmodule (integralClosure R E)).FG := by
      rw [← Submodule.fg_top]; exact IsNoetherian.noetherian ⊤
    exact isNoetherian_of_fg_of_noetherian _ (hfgNE.map _)
  let φ := iterateFrobenius R p e
  let S : Subring R := φ.range
  letI : Algebra S R := S.subtype.toAlgebra
  letI : Algebra S K := ((algebraMap R K).comp S.subtype).toAlgebra
  have : IsScalarTower S R K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφinj : Function.Injective φ := iterateFrobenius_inj R p e
  have : IsNoetherianRing S :=
    isNoetherianRing_of_ringEquiv R (RingEquiv.ofBijective φ.rangeRestrict
      ⟨fun a b h => hφinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)
  have hCS : ∀ c : C, algebraMap C R c ∈ S := by
    intro c
    obtain ⟨c', hc'⟩ := (iterateFrobeniusEquiv C p e).surjective c
    refine ⟨algebraMap C R c', ?_⟩
    rw [← hc', coe_iterateFrobeniusEquiv]
    change (algebraMap C R c') ^ p ^ e = algebraMap C R (c' ^ p ^ e)
    rw [map_pow]
  have : Algebra.FiniteType S R := by
    obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra C R).FG)
    refine ⟨⟨s, _root_.eq_top_iff.2 fun x hxt => ?_⟩⟩
    clear hxt
    have hx : x ∈ Algebra.adjoin C (s : Set R) := hs ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap c => exact Subalgebra.algebraMap_mem _ (⟨_, hCS c⟩ : S)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have : Algebra.IsIntegral S R := by
    refine ⟨fun x => ⟨Polynomial.X ^ p ^ e - Polynomial.C (⟨φ x, x, rfl⟩ : S), ?_, ?_⟩⟩
    · exact Polynomial.monic_X_pow_sub_C _ (pow_ne_zero _ (expChar_pos R p).ne')
    · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
      change x ^ p ^ e - φ x = 0
      rw [iterateFrobenius_def, sub_self]
  have : Module.Finite S R := Algebra.IsIntegral.finite
  have : Module.Finite S V := Module.Finite.trans R V
  have hVS : IsNoetherian S V := isNoetherian_of_isNoetherianRing_of_finite S V
  let F := iterateFrobenius K p e
  have hFinj : Function.Injective F := iterateFrobenius_inj K p e
  have hFal : ∀ a : R, F (algebraMap R K a) = algebraMap R K (φ a) := fun a => by
    change (algebraMap R K a) ^ p ^ e = algebraMap R K (a ^ p ^ e); rw [map_pow]
  let Ψ : Submodule S K :=
    { carrier := {y | ∃ x ∈ integralClosure R K, F x = y}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨x', hx', rfl⟩
        exact ⟨x + x', add_mem hx hx', map_add F x x'⟩
      zero_mem' := ⟨0, zero_mem _, map_zero F⟩
      smul_mem' := by
        rintro ⟨_, a, rfl⟩ _ ⟨x, hx, rfl⟩
        refine ⟨algebraMap R K a * x, mul_mem (Subalgebra.algebraMap_mem _ a) hx, ?_⟩
        rw [map_mul, hFal, Algebra.smul_def]
        rfl }
  have hΨV : Ψ ≤ V.restrictScalars S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy⟩ := he x
    have hyK : algebraMap E K y = F x := by rw [hy]; rfl
    refine ⟨y, ?_, hyK⟩
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R E K) (algebraMap E K).injective).1 (by
        change IsIntegral R (algebraMap E K y); rw [hyK, iterateFrobenius_def]; exact hx.pow _)
  have : IsNoetherian S (V.restrictScalars S) := hVS
  obtain ⟨T, hT⟩ := Submodule.FG.of_le_of_isNoetherian hΨV
  have hTΨ : ∀ t ∈ T, ∃ x ∈ integralClosure R K, F x = t := fun t ht => by
    have : t ∈ Ψ := hT ▸ Submodule.subset_span ht
    exact this
  choose! r hr hrF using hTΨ
  have hfg : (Subalgebra.toSubmodule (integralClosure R K)).FG := by
    refine ⟨T.image r, le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_⟩
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 (by exact_mod_cast hy)
      exact hr t ht
    · have h1 : F x ∈ Ψ := ⟨x, hx, rfl⟩
      rw [← hT] at h1
      obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 h1
      have hf' : ∀ t, ∃ a : R, φ a = (f t : R) := fun t => (f t).2
      choose a ha using hf'
      have hx' : F x = F (∑ t ∈ T, algebraMap R K (a t) * r t) := by
        rw [← hf, map_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [map_mul, hFal, ha, hrF t ht, Algebra.smul_def]
        rfl
      rw [hFinj hx']
      refine Submodule.sum_mem _ fun t ht => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem r ht))
  have : IsNoetherian R (Subalgebra.toSubmodule (integralClosure R K)) := isNoetherian_of_fg_of_noetherian _ hfg
  exact this

theorem fg_integralClosure_of_uniqueFactorizationMonoid (C P K : Type u) [Field C] [PerfectField C] [CommRing P] [IsDomain P] [UniqueFactorizationMonoid P] [IsNoetherianRing P]
    [Algebra C P] [Algebra.FiniteType C P]
    [Field K] [Algebra C K] [Algebra P K] [IsScalarTower C P K] [FaithfulSMul P K] [Algebra.EssFiniteType C K] :
    (Subalgebra.toSubmodule (integralClosure P K)).FG := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis P K
  have hfin : Finite s := by
    rw [← Cardinal.mk_lt_aleph0_iff, hs.cardinalMk_eq_trdeg]
    refine lt_of_le_of_lt ?_ (trdeg_lt_aleph0 C K)
    rw [← trdeg_add_eq C P (A := K)]
    exact self_le_add_left _ _
  have : IsIntegrallyClosed (adjoin P (Set.range ((↑) : s → K))) := IsIntegrallyClosed.of_equiv hs.1.aevalEquiv.toRingEquiv
  have : IsNoetherianRing (adjoin P (Set.range ((↑) : s → K))) := isNoetherianRing_of_ringEquiv _ hs.1.aevalEquiv.toRingEquiv
  have : Algebra.IsAlgebraic (adjoin P (Set.range ((↑) : s → K))) K := hs.isAlgebraic
  have : Algebra.EssFiniteType (adjoin P (Set.range ((↑) : s → K))) K := Algebra.EssFiniteType.of_comp C _ K
  have h1 : Algebra.FiniteType P (adjoin P (Set.range ((↑) : s → K))) := by
    rw [← Subalgebra.fg_iff_finiteType]; exact ⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : Algebra.FiniteType C (adjoin P (Set.range ((↑) : s → K))) := Algebra.FiniteType.trans (S := P) inferInstance h1
  exact Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.fg_integralClosure_of_algebraicIndependent P K _ hs.1 (isNoetherian_integralClosure_of_finiteType_of_perfectField C _ K)

theorem normalization_finite_of_perfectField : NormalizationFiniteOfPerfectField.{u} := by
  intro C _ _ K _ _ A hK hA
  have : Algebra.FiniteType C A := (Subalgebra.fg_iff_finiteType A).1 hA
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg C A
  let _ : Algebra (MvPolynomial (Fin s) C) A := g.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) C) K := (A.val.comp g).toRingHom.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin s) C) A K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower C (MvPolynomial (Fin s) C) K := IsScalarTower.of_algebraMap_eq fun c => ((A.val.comp g).commutes c).symm
  have : FaithfulSMul (MvPolynomial (Fin s) C) K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp hinj)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) C) A := ⟨hint⟩
  obtain ⟨T, hT⟩ := fg_integralClosure_of_uniqueFactorizationMonoid C (MvPolynomial (Fin s) C) K
  refine ⟨T, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have h1 : x ∈ Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin s) C) K) :=
      isIntegral_trans (R := MvPolynomial (Fin s) C) x hx
    rw [← hT] at h1
    exact Submodule.span_subset_span (MvPolynomial (Fin s) C) A _ h1
  · have h2 : Submodule.span A (T : Set K) ≤ Subalgebra.toSubmodule (integralClosure A K) := by
      refine Submodule.span_le.2 fun t ht => ?_
      have h3 : t ∈ Subalgebra.toSubmodule (integralClosure (MvPolynomial (Fin s) C) K) := hT ▸ Submodule.subset_span ht
      exact IsIntegral.tower_top (R := MvPolynomial (Fin s) C) h3
    exact h2 hx

end Desingularization.SemistableReduction.LevelIdeals
