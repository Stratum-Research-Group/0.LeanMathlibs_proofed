import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparableFieldExtensions
import Desingularization.FunctorialResolution.GroupoidSmoothness.SeparabilityOfProducts
import Desingularization.FunctorialResolution.GroupoidSmoothness.GroupoidPoints
import Desingularization.FunctorialResolution.GroupoidSmoothness.FramePoints
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

section

variable (R : Type u) [CommRing R] [IsDomain R]

private theorem isSeparableHom_iff_of_eq' {A : Type u} [CommRing A] [inst : Algebra R A]
    (f : R →+* A) (hf : algebraMap R A = f) : IsSeparableHom f ↔ IsSeparableOver R A := by
  subst hf
  have e : (algebraMap R A).toAlgebra = inst := Algebra.algebra_ext _ _ fun _ => rfl
  unfold IsSeparableHom
  rw [e]

theorem isSeparableOver_of_isSeparableHom {D : Type u} [CommRing D] [Algebra R D]
    (h : IsSeparableHom (algebraMap R D)) : IsSeparableOver R D := by
  exact (isSeparableHom_iff_of_eq' R _ rfl).1 h

private theorem quotient_sInf_eq_zero_of_forall {D : Type u} [CommRing D] (S : Set (Ideal D))
    (x : D ⧸ sInf S) (hx : ∀ P (hP : P ∈ S), Ideal.Quotient.factor (sInf_le hP) x = 0) : x = 0 := by
  obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sInf]
  intro P hP
  have h := hx P hP
  rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h

theorem isReduced_quotient_sInf_of_isSeparableOver {D : Type u} [CommRing D] [Algebra R D] (S : Set (Ideal D)) (hne : S.Nonempty)
    (hS : ∀ P ∈ S, P.IsPrime ∧ IsSeparableOver R (D ⧸ P)) :
    IsReduced (D ⧸ sInf S) ∧ IsSeparableOver R (D ⧸ sInf S) ∧
      ∀ a : R, a ≠ 0 → algebraMap R (D ⧸ sInf S) a ∈ nonZeroDivisors (D ⧸ sInf S) := by
  have hP : ∀ P ∈ S, P.IsPrime := fun P h => (hS P h).1
  have hinjP : ∀ P ∈ S, Function.Injective (algebraMap R (D ⧸ P)) := fun P h => (hS P h).2.1
  obtain ⟨P0, hP0⟩ := hne
  have hfac : ∀ P (h : P ∈ S) (a : R),
      Ideal.Quotient.factor (sInf_le h) (algebraMap R (D ⧸ sInf S) a) = algebraMap R (D ⧸ P) a :=
    fun _ _ _ => rfl
  refine ⟨⟨fun x ⟨n, hn⟩ => quotient_sInf_eq_zero_of_forall S x fun P h => ?_⟩, ?_, fun a ha => ?_⟩
  · haveI := hP P h
    have hpow : (Ideal.Quotient.factor (sInf_le h) x) ^ n = 0 := by rw [← map_pow, hn, map_zero]
    exact IsReduced.eq_zero _ ⟨n, hpow⟩
  · haveI : Nonempty S := ⟨⟨P0, hP0⟩⟩
    letI hF : ∀ i : S, Field (FractionRing (D ⧸ i.1)) := fun i => by
      haveI := hP i.1 i.2
      infer_instance
    have hsepF : ∀ i : S, IsSeparableOver R (FractionRing (D ⧸ i.1)) := by
      intro i
      haveI := hP i.1 i.2
      refine isSeparableOver_localization R (D := D ⧸ i.1) (nonZeroDivisors _) ?_ (hS i.1 i.2).2
      rw [IsScalarTower.algebraMap_eq R (D ⧸ i.1) (Localization (nonZeroDivisors (D ⧸ i.1)))]
      exact (IsFractionRing.injective (D ⧸ i.1) (FractionRing (D ⧸ i.1))).comp (hinjP i.1 i.2)
    have hpi := isSeparableOver_pi R (ι := S) (fun i => FractionRing (D ⧸ i.1)) hsepF
    let g : (D ⧸ sInf S) →ₐ[R] ((i : S) → FractionRing (D ⧸ i.1)) :=
      AlgHom.pi fun i => (IsScalarTower.toAlgHom R (D ⧸ i.1) (FractionRing (D ⧸ i.1))).comp
        (Ideal.Quotient.factorₐ R (sInf_le i.2))
    refine isSeparableOver_of_injective R g ?_ ?_ hpi
    · rw [injective_iff_map_eq_zero]
      intro x hx
      refine quotient_sInf_eq_zero_of_forall S x fun P h => ?_
      haveI := hP P h
      have hx' := congr_fun hx ⟨P, h⟩
      exact IsFractionRing.injective (D ⧸ P) (FractionRing (D ⧸ P)) (by simpa [g] using hx')
    · rw [injective_iff_map_eq_zero]
      intro a ha
      apply hinjP P0 hP0
      rw [map_zero, ← hfac P0 hP0 a, ha, map_zero]
  · refine mem_nonZeroDivisors_iff_right.2 fun x hx => quotient_sInf_eq_zero_of_forall S x fun P h => ?_
    haveI := hP P h
    have hx' := congrArg (Ideal.Quotient.factor (sInf_le h)) hx
    rw [map_mul, map_zero, hfac P h] at hx'
    refine (mul_eq_zero.1 hx').resolve_right fun e => ha (hinjP P h ?_)
    rw [e, map_zero]

theorem isSeparableOver_minimalPrimes_sInf {D : Type u} [CommRing D] [IsNoetherianRing D] [Algebra R D] (S : Set (Ideal D))
    (hne : S.Nonempty) (hS : ∀ P ∈ S, P.IsPrime ∧ IsSeparableOver R (D ⧸ P)) :
    ∀ Q ∈ minimalPrimes (D ⧸ sInf S), IsSeparableOver R ((D ⧸ sInf S) ⧸ Q) := by
  obtain ⟨hred, hsep, hnz⟩ := isReduced_quotient_sInf_of_isSeparableOver R S hne hS
  haveI := hred
  exact isSeparableOver_quotient_minimalPrimes R hnz hsep

theorem isSeparableOver_minimalPrimes_sInf' {D : Type u} [CommRing D] [IsNoetherianRing D] [Algebra R D] (S : Set (Ideal D))
    (hne : S.Nonempty) (hS : ∀ P ∈ S, P.IsPrime ∧ IsSeparableOver R (D ⧸ P)) :
    ∀ Q ∈ (sInf S).minimalPrimes, IsSeparableOver R (D ⧸ Q) := by
  intro Q hQ
  rw [Ideal.minimalPrimes_eq_comap] at hQ
  obtain ⟨Q', hQ', rfl⟩ := hQ
  have h3 := isSeparableOver_minimalPrimes_sInf R S hne hS Q' hQ'
  haveI : Q'.IsPrime := hQ'.1.1
  let g : (D ⧸ Q'.comap (Ideal.Quotient.mk (sInf S))) →ₐ[R] ((D ⧸ sInf S) ⧸ Q') :=
    Ideal.quotientMapₐ Q' (Ideal.Quotient.mkₐ R (sInf S)) fun _ hx => hx
  have hg : Function.Injective g := Ideal.quotientMap_injective' (H := fun _ hx => hx) fun _ hx => hx
  refine isSeparableOver_of_injective R g hg ?_ h3
  intro a b hab
  apply h3.1
  rw [← g.commutes, ← g.commutes, hab]

theorem isSeparableOver_fractionRing {L : Type u} [CommRing L] [Algebra R L] [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L] (h : IsSeparableOver R L) : IsSeparableOver (FractionRing R) L := by
  obtain ⟨hinj, hred⟩ := h
  haveI : Nontrivial L := ⟨⟨algebraMap R L 0, algebraMap R L 1, fun e => zero_ne_one (hinj e)⟩⟩
  refine ⟨(algebraMap (FractionRing R) L).injective, fun K' _ _ _ => ?_⟩
  letI iF : Algebra (FractionRing R) K' :=
    ((algebraMap (FractionRing (FractionRing R)) K').comp
      (algebraMap (FractionRing R) (FractionRing (FractionRing R)))).toAlgebra
  haveI : IsScalarTower (FractionRing R) (FractionRing (FractionRing R)) K' :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Module.Finite (FractionRing R) (FractionRing (FractionRing R)) := by
    refine Module.Finite.of_surjective (Algebra.linearMap (FractionRing R) (FractionRing (FractionRing R)))
      fun x => ?_
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (FractionRing R)) x
    have hb : algebraMap (FractionRing R) (FractionRing (FractionRing R)) b ≠ 0 :=
      (IsLocalization.map_units (FractionRing (FractionRing R)) b).ne_zero
    refine ⟨a * (b : FractionRing R)⁻¹, ?_⟩
    simp only [Algebra.linearMap_apply, map_mul, map_inv₀]
    rw [← hab, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  haveI : FiniteDimensional (FractionRing R) K' := Module.Finite.trans (FractionRing (FractionRing R)) K'
  have h1 := hred K'
  letI : Algebra R K' := ((algebraMap (FractionRing R) K').comp (algebraMap R (FractionRing R))).toAlgebra
  haveI : IsScalarTower R (FractionRing R) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsReduced (L ⊗[R] K') := h1
  have e := IsLocalization.algebraTensorEquiv (nonZeroDivisors R) (FractionRing R) L K'
  exact isReduced_of_injective e e.injective

private theorem formallySmooth_localization_atPrime_of_minimal {B : Type u} [CommRing B] [IsReduced B]
    [Algebra R B] [Algebra.EssFiniteType R B] (hsep : IsSeparableOver R B) (Q0 : Ideal B)
    (hQ0' : Q0 ∈ minimalPrimes B) [Q0.IsPrime] (hnot : ∀ a : R, a ≠ 0 → algebraMap R B a ∉ Q0) :
    Algebra.FormallySmooth R (Localization.AtPrime Q0) := by
  have hunit : ∀ y : nonZeroDivisors R, IsUnit (algebraMap R (Localization.AtPrime Q0) y) := by
    intro y
    rw [IsScalarTower.algebraMap_apply R B (Localization.AtPrime Q0)]
    exact IsLocalization.map_units (Localization.AtPrime Q0) (M := Q0.primeCompl)
      ⟨algebraMap R B y, hnot y (nonZeroDivisors.ne_zero y.2)⟩
  letI : Algebra (FractionRing R) (Localization.AtPrime Q0) :=
    (IsLocalization.lift (M := nonZeroDivisors R) (S := FractionRing R) hunit).toAlgebra
  haveI : IsScalarTower R (FractionRing R) (Localization.AtPrime Q0) :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.lift_eq hunit x).symm
  have hinjL : Function.Injective (algebraMap R (Localization.AtPrime Q0)) := by
    intro a b hab
    by_contra hne
    have h0 : algebraMap R (Localization.AtPrime Q0) (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact (hunit ⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.2 hne)⟩).ne_zero h0
  have hsepF : IsSeparableOver (FractionRing R) (Localization.AtPrime Q0) :=
    isSeparableOver_fractionRing R (isSeparableOver_localization R Q0.primeCompl hinjL hsep)
  haveI : Algebra.EssFiniteType (FractionRing R) (Localization.AtPrime Q0) :=
    Algebra.EssFiniteType.of_comp R (FractionRing R) (Localization.AtPrime Q0)
  have hfield : IsField (Localization.AtPrime Q0) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← Localization.AtPrime.map_eq_maximalIdeal,
      Ideal.map_eq_bot_iff_le_ker]
    intro x hx
    exact (RingHom.mem_ker).2 (algebraMap_atPrime_eq_zero hQ0' hx)
  letI : Field (Localization.AtPrime Q0) := hfield.toField
  haveI : Algebra.FormallySmooth (FractionRing R) (Localization.AtPrime Q0) :=
    formallySmooth_of_isSeparableOver hsepF
  exact Algebra.FormallySmooth.comp R (FractionRing R) (Localization.AtPrime Q0)

theorem exists_smooth_of_minimal {B : Type u} [CommRing B] [IsReduced B] [Algebra R B] [Algebra.EssFiniteType R B]
    (hsep : IsSeparableOver R B) (s : B) (Q0 : Ideal B) (hQ0' : Q0 ∈ minimalPrimes B) (hs : s ∉ Q0)
    (hnot : ∀ a : R, a ≠ 0 → algebraMap R B a ∉ Q0) :
    ∃ Q : PrimeSpectrum (Localization.Away s), Q ∈ Algebra.smoothLocus R (Localization.Away s) := by
  haveI : Q0.IsPrime := hQ0'.1.1
  have hmem : (⟨Q0, inferInstance⟩ : PrimeSpectrum B) ∈
      Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away s))) := by
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
    exact hs
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨Q, ?_⟩
  rw [← Algebra.smoothLocus_comap_of_isLocalization s]
  show PrimeSpectrum.comap (algebraMap B (Localization.Away s)) Q ∈ Algebra.smoothLocus R B
  rw [hQ]
  exact formallySmooth_localization_atPrime_of_minimal R hsep Q0 hQ0' hnot

end

section

variable {k R : Type u} [Field k] [CommRing R] [IsDomain R] [Algebra k R] {r : ℕ}

theorem algebraMap_frameGroupoidRing : algebraMap R (FrameGroupoidRing k R r) = sourceMap k R r := rfl

theorem isNoetherianRing_frameGroupoidRing [Algebra.FiniteType k R] : IsNoetherianRing (FrameGroupoidRing k R r) := by
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  haveI : IsNoetherianRing (R ⊗[k] R) := Algebra.FiniteType.isNoetherianRing R (R ⊗[k] R)
  unfold FrameGroupoidRing
  infer_instance

theorem essFiniteType_frameGroupoidRing [Algebra.FiniteType k R] : Algebra.EssFiniteType R (FrameGroupoidRing k R r) := by
  have key : Algebra.EssFiniteType R (Localization.Away (genericMatrixPolynomial k R r).det) :=
    inferInstance
  convert key using 1

private theorem ker_identityPoint_mem {I : Ideal (FrameGroupoidRing k R r)}
    (hG : IsSubgroupoidAway k R r 1 I) :
    RingHom.ker (mkGroupoidPoint (k := k) (RingHom.id R) (1 : Matrix (Fin r) (Fin r) R) (by simp)) ∈
      separableComponents k R r I := by
  have hpt := isGroupoidPoint_closureIdeal_of_identity hG
    (mkGroupoidPoint (k := k) (RingHom.id R) (1 : Matrix (Fin r) (Fin r) R) (by simp))
    (by rw [source_mkGroupoidPoint, target_mkGroupoidPoint]) (frameMatrix_mkGroupoidPoint _ _ _)
  refine ker_mem_separableGenericPoints _ ?_ ?_ ?_
  · exact le_trans (le_closureIdeal k R r I) hpt
  · rw [source_mkGroupoidPoint]
    exact isSeparableHom_id
  · rw [target_mkGroupoidPoint]
    exact isSeparableHom_id

theorem separablePart_ne_top {I : Ideal (FrameGroupoidRing k R r)} (hG : IsSubgroupoidAway k R r 1 I) : separablePart k R r I ≠ ⊤ := by
  intro htop
  have hP := ker_identityPoint_mem hG
  have hle : separablePart k R r I ≤ RingHom.ker _ := sInf_le hP
  rw [htop, top_le_iff] at hle
  exact hP.1.ne_top hle

theorem separableComponents_nonempty {I : Ideal (FrameGroupoidRing k R r)} (hG : IsSubgroupoidAway k R r 1 I) : (separableComponents k R r I).Nonempty := by
  exact ⟨_, ker_identityPoint_mem hG⟩

theorem isSeparableHom_separablePart [Algebra.FiniteType k R] {I : Ideal (FrameGroupoidRing k R r)} (hG : IsSubgroupoidAway k R r 1 I)
    (φ : R →+* FrameGroupoidRing k R r) (hφ : ∀ P ∈ separableComponents k R r I, IsSeparableHom ((Ideal.Quotient.mk P).comp φ)) :
    IsReduced (FrameGroupoidRing k R r ⧸ separablePart k R r I) ∧ IsSeparableHom ((Ideal.Quotient.mk (separablePart k R r I)).comp φ) ∧
      (∀ Q ∈ minimalPrimes (FrameGroupoidRing k R r ⧸ separablePart k R r I),
        IsSeparableHom ((Ideal.Quotient.mk Q).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp φ))) ∧
      ∀ Q ∈ (separablePart k R r I).minimalPrimes, IsSeparableHom ((Ideal.Quotient.mk Q).comp φ) := by
  letI : Algebra R (FrameGroupoidRing k R r) := φ.toAlgebra
  have hS : ∀ P ∈ separableComponents k R r I, P.IsPrime ∧ IsSeparableOver R (FrameGroupoidRing k R r ⧸ P) :=
    fun P hP => ⟨hP.1, (isSeparableHom_iff_of_eq' R _ rfl).1 (hφ P hP)⟩
  have hne := separableComponents_nonempty hG
  haveI : IsNoetherianRing (FrameGroupoidRing k R r) := isNoetherianRing_frameGroupoidRing
  obtain ⟨h1, h2, -⟩ := isReduced_quotient_sInf_of_isSeparableOver R _ hne hS
  have h4 := isSeparableOver_minimalPrimes_sInf R _ hne hS
  have h5 := isSeparableOver_minimalPrimes_sInf' R _ hne hS
  exact ⟨h1, (isSeparableHom_iff_of_eq' R _ rfl).2 h2,
    fun Q hQ => (isSeparableHom_iff_of_eq' R _ rfl).2 (h4 Q hQ),
    fun Q hQ => (isSeparableHom_iff_of_eq' R _ rfl).2 (h5 Q hQ)⟩

theorem exists_smooth_point [Algebra.FiniteType k R] {I : Ideal (FrameGroupoidRing k R r)} (hG : IsSubgroupoidAway k R r 1 I)
    (f : R) (hf : f ≠ 0) :
    ∃ Q : PrimeSpectrum (SeparablePartAway k R r I f),
      (letI := (sourceAway k R r I f).toAlgebra; Q ∈ Algebra.smoothLocus R (SeparablePartAway k R r I f)) := by
  obtain ⟨hred, hsepS, hminS, -⟩ := isSeparableHom_separablePart hG (sourceMap k R r) fun P hP => hP.2.2.1
  obtain ⟨-, -, hminT, -⟩ := isSeparableHom_separablePart hG (targetMap k R r) fun P hP => hP.2.2.2
  haveI := hred
  have hsep : IsSeparableOver R (FrameGroupoidRing k R r ⧸ separablePart k R r I) :=
    (isSeparableHom_iff_of_eq' R _ rfl).1 hsepS
  haveI : Nontrivial (FrameGroupoidRing k R r ⧸ separablePart k R r I) :=
    Ideal.Quotient.nontrivial_iff.2 (separablePart_ne_top hG)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (FrameGroupoidRing k R r ⧸ separablePart k R r I)
  haveI := hM.isPrime
  obtain ⟨Q0, hQ0, -⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := M) bot_le
  have hiS : Function.Injective
      ((Ideal.Quotient.mk Q0).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp (sourceMap k R r))) :=
    (hminS Q0 hQ0).1
  have hiT : Function.Injective
      ((Ideal.Quotient.mk Q0).comp ((Ideal.Quotient.mk (separablePart k R r I)).comp (targetMap k R r))) :=
    (hminT Q0 hQ0).1
  have hnot : ∀ a : R, a ≠ 0 → algebraMap R (FrameGroupoidRing k R r ⧸ separablePart k R r I) a ∉ Q0 := by
    intro a ha hmem
    refine ha (hiS ?_)
    rw [map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  have hs : Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f) ∉ Q0 := by
    rw [map_mul]
    intro hmem
    rcases hQ0.1.1.mem_or_mem hmem with h | h
    · refine hf (hiS ?_)
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h
    · refine hf (hiT ?_)
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.2 h
  haveI : Algebra.EssFiniteType R (FrameGroupoidRing k R r) := essFiniteType_frameGroupoidRing
  obtain ⟨Q, hQ⟩ := exists_smooth_of_minimal R hsep _ Q0 hQ0 hs hnot
  refine ⟨Q, ?_⟩
  convert hQ
  exact Algebra.algebra_ext _ _ fun a => (IsScalarTower.algebraMap_apply R
    (FrameGroupoidRing k R r ⧸ separablePart k R r I) (Localization.Away
      (Ideal.Quotient.mk (separablePart k R r I) (sourceMap k R r f * targetMap k R r f))) a).symm

end

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
