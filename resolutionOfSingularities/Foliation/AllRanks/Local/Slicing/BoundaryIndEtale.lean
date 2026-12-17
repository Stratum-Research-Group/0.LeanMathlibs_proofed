import Foliation.AllRanks.Local.Slicing.LocalizeIndEtale
import Foliation.AllRanks.Local.Slicing.StronglyGoodRenamingHolds
import Foliation.AllRanks.Local.Slicing.BoundaryRegularLocal
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale
import Foliation.AllRanks.Local.GoodLocus.CotangentFlatInjective
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodEtaleInvariance
import Foliation.AllRanks.Local.TowerCharts.LocalRingLemmas
import Foliation.AllRanks.Local.Assembly.GoodnessUnderAutomorphisms
import Foliation.AllRanks.Local.Assembly.NormalisationLocalRingsConjugate
import Foliation.Curves.LocalToGlobal.RegularityDescent
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem isPartOfRegularSystem_map_of_localIndEtale {S T : Type u} [CommRing S] [CommRing T] [IsRegularLocalRing S] [IsRegularLocalRing T] [Algebra S T]
    (h : Algebra.LocalIndEtale S T) {r : ℕ} (x : Fin r → S) (hx : CodimOne.Local.Statement.IsPartOfRegularSystem x) :
    CodimOne.Local.Statement.IsPartOfRegularSystem fun i => algebraMap S T (x i) := by
  haveI : IsLocalHom (algebraMap S T) := h.1
  haveI : Module.Flat S T := Algebra.flat_of_localIndEtale h
  have hm := map_maximalIdeal_of_localIndEtale h
  rw [isPartOfRegularSystem_iff] at hx ⊢
  have hF : IsRegularLocalRing (T ⧸ (maximalIdeal S).map (algebraMap S T)) := by
    haveI : ((maximalIdeal S).map (algebraMap S T)).IsMaximal := hm ▸ maximalIdeal.isMaximal T
    letI := Ideal.Quotient.field ((maximalIdeal S).map (algebraMap S T))
    infer_instance
  exact ⟨fun i => map_nonunit _ _ (hx.1 i), fun c hc => GoodLocus.cotangent_map_injective_of_flat_regularFibre hF x hx.1 hx.2 c hc⟩

theorem isPartOfRegularSystem_of_map {S T : Type u} [CommRing S] [CommRing T] [IsRegularLocalRing S] [IsRegularLocalRing T] [Algebra S T]
    [IsLocalHom (algebraMap S T)] {r : ℕ} (x : Fin r → S) (hx : CodimOne.Local.Statement.IsPartOfRegularSystem fun i => algebraMap S T (x i)) :
    CodimOne.Local.Statement.IsPartOfRegularSystem x := by
  rw [isPartOfRegularSystem_iff] at hx ⊢
  have hdown : ∀ a : S, algebraMap S T a ∈ maximalIdeal T → a ∈ maximalIdeal S := fun a ha hu => ha (hu.map _)
  refine ⟨fun i => hdown _ (hx.1 i), fun c hc i => hdown _ (hx.2 (fun i => algebraMap S T (c i)) ?_ i)⟩
  have h1 : algebraMap S T (∑ i, c i * x i) ∈ (maximalIdeal S ^ 2).map (algebraMap S T) := Ideal.mem_map_of_mem _ hc
  rw [Ideal.map_pow, map_sum] at h1
  simp only [map_mul] at h1
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit _ a ha) 2 h1

set_option maxHeartbeats 2000000 in
theorem isFreeStronglyGoodAt_kummerNormalization_of_regular_cover (K : IntermediateField k E) [IsAlgClosed E] [Algebra.IsAlgebraic K E]
    (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)
    (hfr : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) [IsLocalRing O] [IsNoetherianRing O] [IsIntegrallyClosed O]
    [Algebra.EssFiniteType k O] {N r r' : ℕ} (hN : 0 < N) (x : Fin r → E) (s : Fin r' → E)
    (hx : ∀ i, IsUnitIn O (x i ^ N)) (hs : ∀ i, s i ^ N ∈ O) (F0 : IntermediateField K E)
    (hF0 : F0 = IntermediateField.adjoin K (Set.range x ∪ Set.range s)) (B0 : Subalgebra k E) [IsRegularLocalRing B0]
    (ha : normalizationIn K O F0 ≤ B0) (hb : ∀ z ∈ B0, ∃ a ∈ normalizationIn K O F0, ∃ b ∈ normalizationIn K O F0, b ≠ 0 ∧ b⁻¹ ∈ B0 ∧ z = a / b)
    (hc : ∀ z ∈ O, z⁻¹ ∈ B0 → z⁻¹ ∈ O) (sb : Fin r' → B0) (hsb : ∀ i, (sb i : E) = s i)
    (hbd : CodimOne.Local.Statement.IsPartOfRegularSystem sb) (hGG : IsFreeStronglyGoodAt K F B0 sb) (M : Ideal (Statement.RationalCharts.kummerNormalization K O s N)) (hM : M.IsMaximal) :
    ∃ _ : IsRegularLocalRing (localizationAt (Statement.RationalCharts.kummerNormalization K O s N) M), ∃ nb : Fin r' → localizationAt (Statement.RationalCharts.kummerNormalization K O s N) M,
      (∀ i, (nb i : E) = s i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt K F (localizationAt (Statement.RationalCharts.kummerNormalization K O s N) M) nb := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : NeZero (N : E) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E N
  have hx0 : ∀ i, x i ≠ 0 := fun i h => (hx i).2.1 (by rw [h, zero_pow hN.ne'])
  haveI : Finite ↥(Set.range x ∪ Set.range s) := ((Set.finite_range x).union (Set.finite_range s)).to_subtype
  haveI : FiniteDimensional K F0 := hF0 ▸ IntermediateField.finiteDimensional_adjoin
    fun z _ => (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  haveI : FiniteDimensional K (kummerField K s N) := finiteDimensional_Kp K s hN
  set F1 := kummerField K s N with hF1
  set K3 := F1 ⊔ IntermediateField.adjoin K (Set.range x) with hK3
  have hμ1 : ∀ z : E, z ^ N = 1 → z ∈ F1 := fun z hz => IntermediateField.subset_adjoin K _ (Or.inr hz)
  have hs1 : ∀ i, s i ∈ F1 := fun i => IntermediateField.subset_adjoin K _ (Or.inl ⟨i, rfl⟩)
  have hF13 : F1 ≤ K3 := le_sup_left
  have hxK3 : ∀ i, x i ∈ K3 := fun i =>
    (le_sup_right : IntermediateField.adjoin K (Set.range x) ≤ K3) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩)
  have hF03 : F0 ≤ K3 := by
    rw [hF0, IntermediateField.adjoin_le_iff]
    rintro z (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hxK3 i
    · exact hF13 (hs1 i)
  have hK30 : K3 ≤ F0 ⊔ IntermediateField.adjoin K (Set.range fun _ : Fin 1 => ζ) := by
    have h0 : ∀ z ∈ Set.range x ∪ Set.range s, z ∈ F0 ⊔ IntermediateField.adjoin K (Set.range fun _ : Fin 1 => ζ) :=
      fun z hz => (le_sup_left : F0 ≤ _) (hF0 ▸ IntermediateField.subset_adjoin K _ hz)
    refine sup_le ?_ (IntermediateField.adjoin_le_iff.2 fun z hz => h0 z (Or.inl hz))
    rw [hF1, kummerField, IntermediateField.adjoin_le_iff]
    rintro z (hz | hz)
    · exact h0 z (Or.inr hz)
    · haveI : NeZero N := ⟨hN.ne'⟩
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact pow_mem ((le_sup_right : IntermediateField.adjoin K (Set.range fun _ : Fin 1 => ζ) ≤ _)
        (IntermediateField.subset_adjoin K _ ⟨0, rfl⟩)) i

  let q0 : Ideal (normalizationIn K O F0) := primeBelow ha (maximalIdeal B0)
  have hq0 : q0.IsPrime := Ideal.comap_isPrime _ _
  have hB0 : localizationAt (normalizationIn K O F0) q0 = B0 := by
    refine le_antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨a, b, hb', rfl⟩ := (mem_localizationAt_iff _ _ hq0 _).1 hz
      rw [div_eq_mul_inv]
      exact mul_mem (ha a.2) (ne_zero_and_inv_mem_of_isUnit (A := B0) (x := ⟨b, ha b.2⟩) (not_not.1 hb')).2
    · obtain ⟨a, ha', b, hb', hb0, hbi, rfl⟩ := hb z hz
      exact (mem_localizationAt_iff _ _ hq0 _).2 ⟨⟨a, ha'⟩, ⟨b, hb'⟩, fun h => h (isUnit_of_inv_mem (A := B0) ⟨b, ha hb'⟩ hb0 hbi), rfl⟩
  have hO0 : O ≤ normalizationIn K O F0 := fun z hz => mem_normalizationIn_of_mem K O hOK F0 hz
  have hq0max : q0.IsMaximal := by
    letI : Algebra O (normalizationIn K O F0) := (Subalgebra.inclusion hO0).toRingHom.toAlgebra
    haveI : IsScalarTower O (normalizationIn K O F0) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsIntegral O (normalizationIn K O F0) := ⟨fun z =>
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O (normalizationIn K O F0) E) Subtype.val_injective).1
        ((mem_normalizationIn_iff K O F0).1 z.2).1⟩
    haveI := hq0
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) q0 ?_
    have : Ideal.under O q0 = maximalIdeal O := by
      refine le_antisymm (le_maximalIdeal (Ideal.comap_isPrime _ q0).ne_top) fun z hz hu => hz ?_
      obtain ⟨h0, hi⟩ := ne_zero_and_inv_mem_of_isUnit (A := B0) hu
      exact isUnit_of_inv_mem z h0 (hc z z.2 hi)
    rw [this]; exact maximalIdeal.isMaximal O
  letI a0 : Algebra (normalizationIn K O F0) (normalizationIn K O K3) := (Subalgebra.inclusion (normalizationIn_mono K O hF03)).toRingHom.toAlgebra
  haveI : Algebra.IsIntegral (normalizationIn K O F0) (normalizationIn K O K3) := isIntegral_normalizationIn_of_le K O hOK hF03
  have hinj0 : Function.Injective (algebraMap (normalizationIn K O F0) (normalizationIn K O K3)) := Subalgebra.inclusion_injective _
  obtain ⟨M3, hM3, hM3c⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (R := normalizationIn K O F0) (S := normalizationIn K O K3) q0
    (P_max := hq0max) (by rw [(RingHom.injective_iff_ker_eq_bot _).1 hinj0]; exact bot_le)
  have hM3c' : M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF03)) = q0 := hM3c
  haveI := hM3
  obtain ⟨h0, hl0, he0⟩ := kummerCover_essentiallyEtale_of_equations K O hOK hfr F0 K3 hF03 hN (fun z hz => hF13 (hμ1 z hz)) (fun _ : Fin 1 => ζ)
    (fun _ => hF13 (hμ1 ζ hζ.pow_eq_one)) hK30 M3 B0 _ (by rw [hM3c', hB0]) rfl
    (fun _ => ⟨hζ.ne_zero hN.ne', by rw [hζ.pow_eq_one]; exact one_mem _, by rw [hζ.pow_eq_one, inv_one]; exact one_mem _⟩)
  let M1 : Ideal (normalizationIn K O F1) := M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF13))
  have hM1p : M1.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨h1, hl1, he1⟩ := kummerCover_essentiallyEtale K O hOK hfr F1 K3 hF13 hN (fun z hz => hF13 (hμ1 z hz)) x hxK3 le_rfl M3
    (fun i => ⟨hx0 i, le_localizationAt _ _ hM1p (mem_normalizationIn_of_mem K O hOK F1 (hx i).1),
      le_localizationAt _ _ hM1p (mem_normalizationIn_of_mem K O hOK F1 (hx i).2.2)⟩)
  have hM1 : M1.IsMaximal := by
    letI : Algebra (normalizationIn K O F1) (normalizationIn K O K3) := (Subalgebra.inclusion (normalizationIn_mono K O hF13)).toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (normalizationIn K O F1) (normalizationIn K O K3) := isIntegral_normalizationIn_of_le K O hOK hF13
    exact Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := normalizationIn K O F1) M3
  set T := localizationAt (normalizationIn K O K3) M3 with hT
  set S1 := localizationAt (normalizationIn K O F1) M1 with hS1
  haveI : IsLocalRing T := isLocalRing_localizationAt _ M3 hM3.isPrime
  haveI : IsLocalRing S1 := isLocalRing_localizationAt _ M1 hM1p
  letI b0 : Algebra B0 T := (Subalgebra.inclusion h0).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap B0 T) := ⟨fun a ha => hl0.map_nonunit a ha⟩
  have hi0 := GoodLocus.localIndEtale_of_essentiallyEtale he0
  haveI hregT : IsRegularLocalRing T := (Curves.LocalToGlobal.regularOfLocalIndEtaleOverRegular _ _ hi0).1
  letI b1 : Algebra S1 T := (Subalgebra.inclusion h1).toRingHom.toAlgebra
  haveI : IsLocalHom (algebraMap S1 T) := ⟨fun a ha => hl1.map_nonunit a ha⟩
  have hi1 := GoodLocus.localIndEtale_of_essentiallyEtale he1
  haveI : Module.Flat S1 T := Algebra.flat_of_localIndEtale hi1
  haveI hreg1 : IsRegularLocalRing S1 :=
    Curves.LocalToGlobal.regularity_descends_along_flatLocalMap (B := T) (map_maximalIdeal_of_localIndEtale hi1)
  have hsint : ∀ i, IsIntegral O (s i) := fun i =>
    IsIntegral.of_pow hN (isIntegral_algebraMap (x := (⟨s i ^ N, hs i⟩ : O)))
  let n1 : Fin r' → S1 := fun i => ⟨s i, le_localizationAt _ _ hM1p ((mem_normalizationIn_iff K O F1).2 ⟨hsint i, hs1 i⟩)⟩
  have e01 : (fun i => algebraMap B0 T (sb i)) = fun i => algebraMap S1 T (n1 i) := funext fun i => Subtype.ext (hsb i)
  have hbd1 : CodimOne.Local.Statement.IsPartOfRegularSystem n1 := isPartOfRegularSystem_of_map (T := T) n1 (e01 ▸ isPartOfRegularSystem_map_of_localIndEtale hi0 sb hbd)
  have hfrS : ∀ {S : Subalgebra k E}, O ≤ S → ∀ z ∈ K, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ z = a / b := fun h z hz => by
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr z hz
    exact ⟨a, h ha, b, h hb, hb0, e⟩
  have hft0 : Algebra.EssFiniteType k B0 := hB0 ▸ essFiniteType_localization_normalizationIn K O hOK hfr F0 q0 hq0
  have hGT := (isFreeStronglyGoodEssEtaleInvariant E K F B0 T h0 inferInstance (hfrS (hO0.trans ha)) hft0 inferInstance hregT hl0
    he0 r' sb).1 hGG
  have hG1 : IsFreeStronglyGoodAt K F S1 n1 := (isFreeStronglyGoodEssEtaleInvariant E K F S1 T h1 inferInstance
    (hfrS fun z hz => le_localizationAt _ _ hM1p (mem_normalizationIn_of_mem K O hOK F1 hz)) (essFiniteType_localization_normalizationIn K O hOK hfr F1 M1 hM1p) hreg1 hregT
    hl1 he1 r' n1).2 (by
      have : (fun i => Subalgebra.inclusion h1 (n1 i)) = fun i => Subalgebra.inclusion h0 (sb i) := e01.symm
      rw [this]; exact hGT)

  obtain ⟨τ, hτ⟩ := Assembly.locAt_onor_conjugate_of_maximal K O hOK hfr hN hζ (fun i => s i ^ N) s hs (fun _ => rfl) M1 M hM1 hM
  set S2 := localizationAt (Statement.RationalCharts.kummerNormalization K O s N) M with hS2
  have t1 : ∀ a ∈ S1, τ a ∈ S2 := fun a ha => (hτ _).2 (by rwa [AlgEquiv.symm_apply_apply])
  have t2 : ∀ a ∈ S2, τ.symm a ∈ S1 := fun a ha => (hτ a).1 ha
  let φ : S1 ≃+* S2 :=
    { toFun := fun a => ⟨τ a, t1 a a.2⟩, invFun := fun a => ⟨τ.symm a, t2 a a.2⟩
      left_inv := fun a => Subtype.ext (τ.symm_apply_apply a), right_inv := fun a => Subtype.ext (τ.apply_symm_apply a)
      map_mul' := fun a b => Subtype.ext (map_mul τ _ _), map_add' := fun a b => Subtype.ext (map_add τ _ _) }
  haveI hreg2 : IsRegularLocalRing S2 := IsRegularLocalRing.of_ringEquiv φ
  have hs0 : ∀ i, s i ≠ 0 := fun i h => isPartOfRegularSystem_apply_ne_zero n1 hbd1 i (Subtype.ext h)
  have hτs : ∀ i, (τ (s i)) ^ N = s i ^ N := fun i => by
    rw [← map_pow]; exact τ.commutes ⟨s i ^ N, hOK _ (hs i)⟩
  have hτ0 : ∀ i, τ (s i) ≠ 0 := fun i h => hs0 i (τ.injective (h.trans (map_zero τ).symm))
  have hroot : ∀ z : E, z ^ N = 1 → z ∈ S2 := fun z hz => le_localizationAt _ _ hM.isPrime ((mem_normalizationIn_iff K O F1).2
    ⟨IsIntegral.of_pow hN (hz ▸ isIntegral_one), hμ1 z hz⟩)
  have hw : ∀ i, (s i / τ (s i)) ^ N = 1 := fun i => by rw [div_pow, hτs, div_self (pow_ne_zero _ (hs0 i))]
  let w : Fin r' → S2 := fun i => ⟨_, hroot _ (hw i)⟩
  have hwu : ∀ i, IsUnit (w i) := fun i => IsUnit.of_pow_eq_one (n := N) (Subtype.ext (by simpa using hw i)) hN.ne'
  refine ⟨hreg2, fun i => w i * φ (n1 i), fun i => div_mul_cancel₀ _ (hτ0 i),
    TowerCharts.isPartOfRegularSystem_ringEquiv_unit_mul φ n1 hbd1 w hwu, (isFreeStronglyGoodAt_units_mul_iff K F S2 (fun i => φ (n1 i)) w hwu).2 ?_⟩
  exact Assembly.isFreeStronglyGoodAt_of_algEquiv F τ S1 S2 hτ n1 _ (fun _ => rfl) hG1

end Foliation.AllRanks.Local.Slicing
