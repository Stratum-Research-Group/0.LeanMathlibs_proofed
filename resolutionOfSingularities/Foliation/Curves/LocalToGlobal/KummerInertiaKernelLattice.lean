import Foliation.Curves.LocalToGlobal.NewKummerRoots
import Foliation.Curves.LocalToGlobal.InertiaRingsDivisorial
import Foliation.Curves.LocalToGlobal.KummerTransport

universe u

namespace Foliation.Curves.LocalToGlobal

open Polynomial

theorem exists_basis_of_forall_smul_single_mem {r m : ℕ} (hm : 0 < m) (N : AddSubgroup (Fin r → ℤ))
    (hmN : ∀ i, (m : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ) ∈ N) :
    ∃ A Q : Fin r → Fin r → ℤ, (∀ i j, ∑ t, Q i t * A j t = if i = j then (m : ℤ) else 0) ∧
      (∀ t, (fun j => A j t) ∈ N) ∧ ∀ b ∈ N, ∃ c : Fin r → ℤ, ∀ j, b j = ∑ t, c t * A j t := by
  classical
  let NS : Submodule ℤ (Fin r → ℤ) := AddSubgroup.toIntSubmodule N
  have hmem : ∀ x, x ∈ NS ↔ x ∈ N := fun x => Iff.rfl
  obtain ⟨d, bb⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) NS
  have hd : d = r := by
    have h1 : Module.finrank ℤ NS = d := by rw [Module.finrank_eq_card_basis bb, Fintype.card_fin]
    have h2 : Module.finrank ℤ NS ≤ r := by
      have := Submodule.finrank_le NS
      rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    have h3 : r ≤ Module.finrank ℤ NS := by
      let v : Fin r → NS := fun i => ⟨(m : ℤ) • Pi.single i 1, (hmem _).2 (hmN i)⟩
      have hv : LinearIndependent ℤ v := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        have h := congrArg (fun z : NS => (z : Fin r → ℤ) i) hg
        simp only [v, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          Pi.single_apply, smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at h
        simp only [mul_ite, mul_one, mul_zero] at h
        rw [Finset.sum_ite_eq] at h
        simp only [Finset.mem_univ, if_true] at h
        have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
        exact (mul_eq_zero.1 h).resolve_right hm0
      have := hv.fintype_card_le_finrank
      rwa [Fintype.card_fin] at this
    omega
  subst hd
  let A : Fin d → Fin d → ℤ := fun j t => (bb t : Fin d → ℤ) j
  let Q : Fin d → Fin d → ℤ := fun i t => bb.repr ⟨(m : ℤ) • Pi.single i 1, (hmem _).2 (hmN i)⟩ t
  refine ⟨A, Q, fun i j => ?_, fun t => (hmem _).1 (bb t).2, fun b hb => ?_⟩
  · have h := bb.sum_repr ⟨(m : ℤ) • Pi.single i 1, (hmem _).2 (hmN i)⟩
    have h' := congrArg (fun z : NS => (z : Fin d → ℤ) j) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at h'
    rw [show (∑ t, Q i t * A j t) = ∑ t, (bb.repr ⟨(m : ℤ) • Pi.single i 1, (hmem _).2 (hmN i)⟩ t) *
      (bb t : Fin d → ℤ) j from rfl, h']
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (Ne.symm hij), if_neg hij, mul_zero]
  · refine ⟨fun t => bb.repr ⟨b, (hmem _).2 hb⟩ t, fun j => ?_⟩
    have h := bb.sum_repr ⟨b, (hmem _).2 hb⟩
    have h' := congrArg (fun z : NS => (z : Fin d → ℤ) j) h
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h'
    exact h'.symm

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Polynomial Foliation.Curves.LocalToGlobal Foliation.Statement.CompleteModels Foliation.Curves.GlobalStep IsLocalRing Foliation.Algebra

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

def normalizationInertiaSubgroup (y : Subalgebra k K) {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (M : Ideal (normalizationInExtension (L := L) y)) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x z : normalizationInExtension (L := L) y, (z : L) = σ x → z - x ∈ M}
  mul_mem' := by
    intro σ τ hσ hτ x z hxz
    let w : normalizationInExtension (L := L) y := ⟨τ x, (mem_normalizationInExtension_iff y _).2 (isIntegralOverSubalgebra_algEquiv y τ ((mem_normalizationInExtension_iff y _).1 x.2))⟩
    have h1 := hσ w z hxz
    have h2 := hτ x w rfl
    have e : z - x = (z - w) + (w - x) := by ring
    rw [e]; exact M.add_mem h1 h2
  one_mem' := by
    intro x z hxz
    have e : z = x := Subtype.ext hxz
    rw [e, sub_self]; exact M.zero_mem
  inv_mem' := by
    intro σ hσ x z hxz
    have h1 := hσ z x (by rw [hxz]; simp)
    have e : z - x = -(x - z) := by ring
    rw [e]; exact M.neg_mem h1

set_option maxHeartbeats 2000000 in

theorem exists_inertiaKernelBasis_and_prod_zpow_eq_unit_mul (hRad : EssEtaleOverReducedIsReduced.{u}) (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u})
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y]
    (hfrac : ∀ x : K, ∃ a ∈ y, ∃ b ∈ y, b ≠ 0 ∧ x = a / b)
    {r m : ℕ} (hm : 0 < m) (G : Fin r → K) (hG : ∀ i, G i ∈ y)
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r → L) (ζ : L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hn0 : ∀ i, n i ≠ 0) (hζ : IsPrimitiveRoot ζ m)
    (hgen : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤)
    (M : Ideal (normalizationInExtension (L := L) y)) (hMm : M.IsMaximal)
    (hreg : IsRegularLocalRing (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M))
    (hnS : ∀ i, n i ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M ∧
      IsNonunitIn ((Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M : Subalgebra k L) : Set L) (n i))
    (hrsp : ∀ c : Fin r → L, (∀ i, c i ∈ Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M) →
      (∑ i, c i * n i) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M) →
      ∀ i, IsNonunitIn ((Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M : Subalgebra k L) : Set L) (c i)) :
    ∃ A Q : Fin r → Fin r → ℤ, (∀ i j, ∑ t, Q i t * A j t = if i = j then (m : ℤ) else 0) ∧
      ∃ f υ : Fin r → K, (∀ j, f j ≠ 0) ∧ (∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y) ∧
        (∀ i, ∏ j, f j ^ Q i j = υ i * G i) ∧
        ∀ b : Fin r → ℤ, (∀ τ : L ≃ₐ[K] L, (∀ x z : normalizationInExtension (L := L) y, (z : L) = τ x → z - x ∈ M) →
          ∏ i, (τ (n i) / n i) ^ b i = 1) → ∃ c : Fin r → ℤ, ∀ j, b j = ∑ t, c t * A j t := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective

  let Kf : Subfield L := (algebraMap K L).fieldRange
  let O : Subring L := (subalgebraInExtension (L := L) y).toSubring
  have hOK : ∀ x ∈ O, x ∈ Kf := by
    intro x hx
    obtain ⟨c, -, rfl⟩ := Subalgebra.mem_map.1 hx
    exact ⟨c, rfl⟩
  have hfracO : ∀ x, x ∈ Kf ↔ x ∈ fractionSet O := by
    intro x
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac z
      refine ⟨⟨algebraMap K L a, Subalgebra.mem_map.2 ⟨a, ha, rfl⟩⟩,
        ⟨algebraMap K L b, Subalgebra.mem_map.2 ⟨b, hb, rfl⟩⟩, fun h => hb0 ?_, ?_⟩
      · have := congrArg Subtype.val h
        exact (_root_.map_eq_zero_iff _ (algebraMap K L).injective).1 this
      · show algebraMap K L (a / b) * algebraMap K L b = algebraMap K L a
        rw [← _root_.map_mul, div_mul_cancel₀ _ hb0]
    · rintro ⟨a, b, hb, hab⟩
      have hb0 : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
      have e : x = (a : L) / (b : L) := by rw [← hab, mul_div_cancel_right₀ _ hb0]
      rw [e]; exact Kf.div_mem (hOK _ a.2) (hOK _ b.2)
  let eO : y ≃+* O := (subalgebraInExtensionEquiv (L := L) y).toRingEquiv
  haveI : IsNoetherianRing O := isNoetherianRing_of_ringEquiv y eO
  haveI : IsIntegrallyClosed O := IsIntegrallyClosed.of_equiv eO
  haveI : IsLocalRing O := eO.isLocalRing

  have hLgal := kummer_finiteDimensional_isGalois hm ζ hζ n G hn hgen
  haveI : FiniteDimensional K L := hLgal.1
  haveI : IsGalois K L := hLgal.2
  letI algKKf : Algebra K Kf := (algebraMap K L).rangeRestrictField.toAlgebra
  haveI : IsScalarTower K Kf L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsGalois Kf L := IsGalois.tower_top_of_isGalois K Kf L
  haveI : FiniteDimensional Kf L := FiniteDimensional.right K Kf L

  haveI hfin : Module.Finite O (integralClosure O L) := by
    letI := algebraBaseField hOK
    haveI : IsScalarTower O Kf L := isScalarTower_base_field hOK
    haveI : IsFractionRing O Kf := isFractionRing_base_field hOK hfracO
    haveI : Algebra.IsSeparable Kf L := IsGalois.to_isSeparable
    exact IsIntegralClosure.finite O Kf L (integralClosure O L)

  let eIC : integralClosure O L ≃+* normalizationInExtension (L := L) y :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let mt : Ideal (integralClosure O L) := M.comap eIC.toRingHom
  haveI hmt : mt.IsMaximal := Ideal.comap_isMaximal_of_surjective _ eIC.surjective

  let S := Desingularization.LogRegularModels.localizationAt (normalizationInExtension (L := L) y) M
  haveI := hMm.isPrime
  have hcar : ∀ x : L, x ∈ localizedNormalization O mt ↔ x ∈ S := by
    intro x
    have hS : x ∈ S ↔ x ∈ (S : Set L) := Iff.rfl
    rw [hS, coe_localizationAt_eq_fractions]
    constructor
    · rintro ⟨a, s, hs, hxs⟩
      have hs' : (⟨s.1, s.2⟩ : normalizationInExtension (L := L) y) ∉ M := hs
      have hs0 : (s : L) ≠ 0 := fun h => hs' (by
        have : (⟨s.1, s.2⟩ : normalizationInExtension (L := L) y) = 0 := Subtype.ext h
        rw [this]; exact M.zero_mem)
      refine ⟨⟨a.1, a.2⟩, ⟨s.1, s.2⟩, hs', ?_⟩
      show x = (a : L) / (s : L)
      rw [← hxs, mul_div_cancel_right₀ _ hs0]
    · rintro ⟨a, b, hb, rfl⟩
      have hb0 : (b : L) ≠ 0 := coe_ne_zero_of_not_mem_ideal b hb
      refine ⟨⟨a.1, a.2⟩, ⟨b.1, b.2⟩, hb, ?_⟩
      show (a : L) / (b : L) * (b : L) = (a : L)
      rw [div_mul_cancel₀ _ hb0]
  let eS : S ≃+* localizedNormalization O mt :=
    { toFun := fun x => ⟨x.1, (hcar x.1).2 x.2⟩
      invFun := fun x => ⟨x.1, (hcar x.1).1 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  haveI : IsRegularLocalRing S := hreg
  haveI hregO : IsRegularLocalRing (localizedNormalization O mt) := IsRegularLocalRing.of_ringEquiv eS

  let nS : Fin r → S := fun i => ⟨n i, (hnS i).1⟩
  have hnonunit : ∀ z : S, IsNonunitIn ((S : Subalgebra k L) : Set L) (z : L) ↔ z ∈ maximalIdeal S := by
    intro z
    rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_coe_ne_zero_and_inv_mem]
    unfold IsNonunitIn
    simp only [SetLike.mem_coe]
    tauto
  have hmax : maximalIdealOf k S = maximalIdeal S := by
    unfold maximalIdealOf
    have e : {x : S | IsNonunitIn ((S : Subalgebra k L) : Set L) (x : L)} = (maximalIdeal S : Set S) := by
      ext t; exact hnonunit t
    rw [e, Ideal.span_eq]
  have hnSmax : ∀ i, nS i ∈ maximalIdeal S := fun i => (hnonunit (nS i)).1 (hnS i).2
  have hcritS : ∀ c : Fin r → S, (∑ i, c i * nS i) ∈ maximalIdeal S ^ 2 → ∀ i, c i ∈ maximalIdeal S := by
    intro c hc i
    have h1 : (∑ i, (c i : L) * n i) ∈ maximalIdealSqSet S := by
      refine ⟨∑ i, c i * nS i, ?_, ?_⟩
      · rw [hmax]; exact hc
      · simp [nS]
    exact (hnonunit (c i)).1 (hrsp (fun i => (c i : L)) (fun i => (c i).2) h1 i)
  let nO : Fin r → localizedNormalization O mt := fun i => eS (nS i)
  have hnOmax : ∀ i, nO i ∈ maximalIdeal (localizedNormalization O mt) := fun i =>
    (ringEquiv_mem_maximalIdeal_iff eS (nS i)).2 (hnSmax i)
  have hli := linearIndependent_cotangent_of_coeff_mem_maximalIdeal nO hnOmax
    (coeff_mem_maximalIdeal_of_ringEquiv eS nS hcritS)
  obtain ⟨hprime, hne, hindep⟩ := generator_conditions_of_regularParameters nO hnOmax hli
  have hGO : ∀ i, ((nO i : localizedNormalization O mt) : L) ^ m ∈ O := fun i => by
    show n i ^ m ∈ subalgebraInExtension (L := L) y
    rw [hn i]; exact Subalgebra.mem_map.2 ⟨G i, hG i, rfl⟩

  let IL := Foliation.Curves.LocalToGlobal.normalizationInertiaSubgroup y M
  have hζpow : ∀ (σ : L ≃ₐ[K] L) i, (σ (n i) / n i) ^ m = 1 := by
    intro σ i
    rw [div_pow, ← _root_.map_pow, hn i, AlgEquiv.commutes, div_self ((_root_.map_ne_zero _).2 ?_)]
    intro h0; apply hn0 i
    have e := hn i
    rw [h0, _root_.map_zero] at e
    exact pow_eq_zero_iff (by omega) |>.1 e
  have hmN : ∀ i, (m : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ) ∈ kummerCharacterKernel hn0 IL := by
    intro i σ _
    show ∏ j, (σ (n j) / n j) ^ ((m : ℤ) • (Pi.single i (1 : ℤ) : Fin r → ℤ)) j = 1
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (fun h => absurd (Finset.mem_univ i) h)]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, zpow_natCast, hζpow]
  obtain ⟨A, Q, hQA, hcol, hspan⟩ := Foliation.Curves.LocalToGlobal.exists_basis_of_forall_smul_single_mem hm (kummerCharacterKernel hn0 IL) hmN

  have hinert : ∀ σ ∈ galInertiaSubgroup Kf O hOK mt, ∃ τ ∈ IL, ∀ x, τ x = σ x := by
    intro σ hσ
    let τ : L ≃ₐ[K] L := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => by
      have := σ.commutes ⟨algebraMap K L c, ⟨c, rfl⟩⟩
      exact this)
    refine ⟨τ, ?_, fun x => rfl⟩
    intro x z hxz
    have h := hσ (eIC.symm x) (eIC.symm z) hxz
    exact h

  have hcolf : ∀ t, ∃ fK : K, ∃ v : L, v ≠ 0 ∧ v ∈ localizedInertiaInvariants Kf O hOK mt ∧ v⁻¹ ∈ localizedInertiaInvariants Kf O hOK mt ∧
      algebraMap K L fK = v * ∏ j, n j ^ A j t := by
    intro t
    obtain ⟨f, hf, -, ⟨v, hv0, hv, hv', hfv⟩, -⟩ := exists_divisorialSetOfRings_eq_span hOK hfracO mt nO m hm hprime hne hindep hGO
      hRad hE29 hE30 (fun j => A j t) (fun σ hσ => by
        obtain ⟨τ, hτ, hτσ⟩ := hinert σ hσ
        have := hcol t τ hτ
        simpa [kummerCharacter, kummerRootRatio, hτσ, nO, nS, eS] using this)
    obtain ⟨fK, hfK⟩ := hf.1
    exact ⟨fK, v, hv0, hv, hv', by rw [hfK, hfv]; rfl⟩
  choose fK v hv0 hv hv' hfv using hcolf
  have hf0 : ∀ t, fK t ≠ 0 := fun t h => by
    have e := hfv t
    rw [h, _root_.map_zero] at e
    exact mul_ne_zero (hv0 t) (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hn0 j)) e.symm

  have hG0 : ∀ i, G i ≠ 0 := fun i h => hn0 i (by
    have e := hn i
    rw [h, _root_.map_zero] at e
    exact pow_eq_zero_iff (by omega) |>.1 e)
  let υ : Fin r → K := fun i => (∏ t, fK t ^ Q i t) / G i
  have hV : ∀ i, algebraMap K L (υ i) = ∏ t, v t ^ Q i t := by
    intro i
    have e := prod_zpow_unit_mul_monomial_eq m A Q hQA n v (fun t => algebraMap K L (fK t)) hn0 hfv i
    have hnm0 : n i ^ m ≠ 0 := pow_ne_zero _ (hn0 i)
    simp only [υ, map_div₀, _root_.map_prod, map_zpow₀]
    rw [e, hn i, mul_div_assoc, div_self ((_root_.map_ne_zero _).2 (hG0 i)), mul_one]
  have hEt := essentiallyEtale_localizedInertiaInvariants hOK mt hfracO hE29 hE30
  have hOIinv : ∀ i, (∏ t, v t ^ Q i t) ∈ localizedInertiaInvariants Kf O hOK mt ∧ (∏ t, v t ^ Q i t)⁻¹ ∈ localizedInertiaInvariants Kf O hOK mt := by
    intro i
    refine ⟨Subring.prod_mem _ fun t _ => zpow_mem_subring_of_inv_mem _ (hv t) (hv' t) _, ?_⟩
    rw [← Finset.prod_inv_distrib]
    exact Subring.prod_mem _ fun t _ => by
      rw [← inv_zpow]; exact zpow_mem_subring_of_inv_mem _ (hv' t) (by rw [inv_inv]; exact hv t) _
  have hy_of : ∀ z : K, algebraMap K L z ∈ localizedNormalization O mt → z ∈ y := by
    intro z hz
    have h := localizedNormalization_inter_field_subset hOK mt (fun x hx => (hfracO x).1 hx) hEt _ hz ⟨z, rfl⟩
    obtain ⟨c, hc, hcz⟩ := Subalgebra.mem_map.1 h
    have : c = z := (algebraMap K L).injective hcz
    rw [← this]; exact hc
  have hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y := by
    intro i
    have hne0 : υ i ≠ 0 := div_ne_zero (Finset.prod_ne_zero_iff.2 fun t _ => zpow_ne_zero _ (hf0 t)) (hG0 i)
    refine ⟨hy_of _ ?_, hne0, hy_of _ ?_⟩
    · rw [hV i]; exact localizedInertiaInvariants_le_localizedNormalization hOK mt (hOIinv i).1
    · rw [map_inv₀, hV i]; exact localizedInertiaInvariants_le_localizedNormalization hOK mt (hOIinv i).2
  refine ⟨A, Q, hQA, fK, υ, hf0, hυ, fun i => ?_, fun b hb => hspan b (fun σ hσ => hb σ hσ)⟩
  show ∏ t, fK t ^ Q i t = (∏ t, fK t ^ Q i t) / G i * G i
  rw [div_mul_cancel₀ _ (hG0 i)]

end Foliation.Curves.LocalToGlobal
