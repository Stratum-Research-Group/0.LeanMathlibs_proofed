import Mathlib
import Foliation.AllRanks.Local.Slicing.KummerCoverInertia
import Foliation.Algebra.IntegralClosureFinite

universe u

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts Slicing Polynomial

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem isUnit_subalgebra_iff {S : Subalgebra k E} (x : S) : IsUnit x ↔ (x : E) ≠ 0 ∧ (x : E)⁻¹ ∈ S :=
  Curves.GlobalStep.isUnit_iff_coe_ne_zero_and_inv_mem S x

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in

theorem kummerCover_essentiallyEtale_of_equations (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) [IsNoetherianRing O] [IsIntegrallyClosed O]
    [Algebra.IsAlgebraic K E] [IsAlgClosed E] (F1 K3 : IntermediateField K E) [FiniteDimensional K F1]
    (hF13 : F1 ≤ K3) {m r : ℕ} (hm : 0 < m) (hμ : ∀ z : E, z ^ m = 1 → z ∈ K3) (ups : Fin r → E)
    (hups3 : ∀ i, ups i ∈ K3) (hK3 : K3 ≤ F1 ⊔ IntermediateField.adjoin K (Set.range ups))
    (M3 : Ideal (normalizationIn K O K3)) [hM3 : M3.IsMaximal] (A B : Subalgebra k E)
    (hA : A = localizationAt (normalizationIn K O F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF13))))
    (hB : B = localizationAt (normalizationIn K O K3) M3)
    (hU : ∀ i, ups i ≠ 0 ∧ ups i ^ m ∈ A ∧ (ups i ^ m)⁻¹ ∈ A) :
    ∃ h : A ≤ B, IsLocalHom (Subalgebra.inclusion h) ∧
      @Algebra.EssentiallyEtale _ _ _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra := by
  classical
  set ι := Subalgebra.inclusion (normalizationIn_mono K O hF13) with hι
  set M := M3.comap ι with hMdef
  have hMp : M.IsPrime := Ideal.comap_isPrime _ _
  have hM3p : M3.IsPrime := hM3.isPrime
  have hmemA : ∀ x, x ∈ A ↔ ∃ a b : normalizationIn K O F1, b ∉ M ∧ x = (a : E) / (b : E) := fun x => by
    rw [hA]; exact mem_localizationAt_iff _ _ hMp x
  have hmemB : ∀ x, x ∈ B ↔ ∃ a b : normalizationIn K O K3, b ∉ M3 ∧ x = (a : E) / (b : E) := fun x => by
    rw [hB]; exact mem_localizationAt_iff _ _ hM3p x
  have hleA : normalizationIn K O F1 ≤ A := fun x hx => (hmemA x).2 ⟨⟨x, hx⟩, 1, fun h => hMp.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hleB : normalizationIn K O K3 ≤ B := fun x hx => (hmemB x).2 ⟨⟨x, hx⟩, 1, fun h => hM3p.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hMF : ∀ b : normalizationIn K O F1, b ∉ M → ι b ∉ M3 := fun b hb h => hb h
  have hcoeι : ∀ b : normalizationIn K O F1, ((ι b : normalizationIn K O K3) : E) = (b : E) := fun b => Subalgebra.coe_inclusion _ b
  have hinvB : ∀ b : normalizationIn K O K3, b ∉ M3 → (b : E)⁻¹ ∈ B := fun b hb =>
    (hmemB _).2 ⟨1, b, hb, by simp⟩
  have hnotinv : ∀ c : normalizationIn K O K3, c ∈ M3 → (c : E) ≠ 0 → (c : E)⁻¹ ∉ B := by
    intro c hc hc0 h
    obtain ⟨a, b, hb, hab⟩ := (hmemB _).1 h
    have hb0 := coe_ne_zero_of_not_mem_prime _ _ hM3p hb
    have e : (b : E) = (c : E) * a := by
      field_simp at hab
      exact hab
    have : b = c * a := Subtype.ext (by rw [Subalgebra.coe_mul]; exact e)
    exact hb (this ▸ M3.mul_mem_right a hc)
  have hAB : A ≤ B := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (hmemA x).1 hx
    exact (hmemB _).2 ⟨ι a, ι b, hMF b hb, by rw [hcoeι, hcoeι]⟩
  refine ⟨hAB, ?_⟩
  have hloc : IsLocalHom (Subalgebra.inclusion hAB) := by
    refine ⟨fun x hx => ?_⟩
    rw [isUnit_subalgebra_iff, Subalgebra.coe_inclusion] at hx
    rw [isUnit_subalgebra_iff]
    obtain ⟨hx0, hxi⟩ := hx
    refine ⟨hx0, ?_⟩
    obtain ⟨a, b, hb, hab⟩ := (hmemA _).1 x.2
    have hb0 := coe_ne_zero_of_not_mem_prime _ _ hMp hb
    have ha0 : (a : E) ≠ 0 := fun h => hx0 (by rw [hab, h, zero_div])
    have haM : a ∉ M := by
      intro h
      have hinv : ((ι a : normalizationIn K O K3) : E)⁻¹ ∈ B := by
        have e : ((ι a : normalizationIn K O K3) : E)⁻¹ = (x : E)⁻¹ * (b : E)⁻¹ := by
          rw [hcoeι, hab]; field_simp
        rw [e]; exact B.mul_mem hxi (by rw [← hcoeι]; exact hinvB (ι b) (hMF b hb))
      exact hnotinv (ι a) h (by rw [hcoeι]; exact ha0) hinv
    rw [hab, inv_div]
    exact (hmemA _).2 ⟨b, a, haM, rfl⟩
  let iA : Algebra (normalizationIn K O F1) A := (Subalgebra.inclusion hleA).toRingHom.toAlgebra
  have hlocA : IsLocalization.AtPrime A M := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      have hb' : b ∉ M := hb
      have hb0 := coe_ne_zero_of_not_mem_prime _ _ hMp hb'
      have hinv : (b : E)⁻¹ ∈ A := (hmemA _).2 ⟨1, b, hb', by simp⟩
      rw [isUnit_subalgebra_iff]
      refine ⟨?_, ?_⟩
      · show ((Subalgebra.inclusion hleA b : A) : E) ≠ 0
        rw [Subalgebra.coe_inclusion]; exact hb0
      · show ((Subalgebra.inclusion hleA b : A) : E)⁻¹ ∈ A
        rw [Subalgebra.coe_inclusion]; exact hinv
    · rintro ⟨z, hz⟩
      obtain ⟨a, b, hb, rfl⟩ := (hmemA _).1 hz
      refine ⟨(a, ⟨b, hb⟩), ?_⟩
      apply Subtype.ext
      show ((⟨(a : E) / (b : E), hz⟩ : A) : E) * ((Subalgebra.inclusion hleA b : A) : E) =
        ((Subalgebra.inclusion hleA a : A) : E)
      rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion]
      exact div_mul_cancel₀ _ (coe_ne_zero_of_not_mem_prime _ _ hMp hb)
    · intro x y h
      refine ⟨1, ?_⟩
      have : x = y := Subalgebra.inclusion_injective _ h
      rw [this]
  have : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A M
  have : IsLocalRing B := by rw [hB]; exact isLocalRing_localizationAt _ M3 hM3p
  have : IsNoetherianRing (normalizationIn K O F1) := isNoetherianRing_normalizationIn K O hOK hfrac F1
  have hICF : IsIntegrallyClosed (normalizationIn K O F1) := isIntegrallyClosed_normalizationIn K O hOK hfrac F1
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing M.primeCompl A inferInstance
  have : IsIntegrallyClosed A := by
    refine isIntegrallyClosed_of_isLocalization A M.primeCompl ?_
    intro b hb
    exact mem_nonZeroDivisors_of_ne_zero (fun h => hb (h ▸ M.zero_mem))
  have hAF : ∀ x ∈ A, x ∈ F1 := by
    intro x hx
    obtain ⟨a, b, _, rfl⟩ := (hmemA x).1 hx
    exact div_mem ((mem_normalizationIn_iff K O F1).1 a.2).2 ((mem_normalizationIn_iff K O F1).1 b.2).2
  let toF : A →+* F1 :=
    { toFun := fun x => ⟨x, hAF x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let iAF : Algebra A F1 := toF.toAlgebra
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero F1 := charZero_of_injective_algebraMap (algebraMap K F1).injective
  have hOA : ∀ x ∈ O, x ∈ A := fun x hx => hleA (mem_normalizationIn_of_mem K O hOK F1 hx)
  have hfrAF : IsFractionRing A F1 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      rw [isUnit_iff_ne_zero]
      intro h
      apply mem_nonZeroDivisors_iff_ne_zero.1 hy
      exact Subtype.ext (congrArg (fun z : F1 => (z : E)) h)
    · intro z
      obtain ⟨a, ha, b, hb, hb0, hz⟩ := exists_eq_div_normalizationIn K O hOK hfrac F1 z.2
      refine ⟨(⟨a, hleA ha⟩, ⟨⟨b, hOA b hb⟩,
        mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))⟩), Subtype.ext ?_⟩
      show (z : E) * b = a
      rw [hz]; field_simp
    · intro x y h
      refine ⟨1, ?_⟩
      have : (x : E) = y := congrArg (fun z : F1 => (z : E)) h
      rw [Subtype.ext this]

  have hUF : ∀ i, ups i ^ m ∈ F1 := fun i => hAF _ (hU i).2.1
  let U : Fin r → F1 := fun i => ⟨ups i ^ m, hUF i⟩
  let p : F1[X] := ∏ i, (X ^ m - C (U i))
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => X_pow_sub_C_ne_zero hm (U i)
  have hroot : ∀ z : E, z ∈ p.rootSet E ↔ ∃ i, z ^ m = ups i ^ m := by
    intro z
    rw [mem_rootSet, and_iff_right hp0]
    simp only [p, _root_.map_prod, _root_.map_sub, _root_.map_pow, aeval_X, aeval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and, sub_eq_zero]
    exact Iff.rfl
  let K3N : IntermediateField F1 E := IntermediateField.adjoin F1 (p.rootSet E)
  have hspl : IsSplittingField F1 K3N p :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional F1 K3N := IsSplittingField.finiteDimensional K3N p
  have : Normal F1 K3N := Normal.of_isSplittingField p
  have : IsGalois F1 K3N := {}
  have hu3 : ∀ i, ups i ∈ K3N := fun i => IntermediateField.subset_adjoin F1 _ ((hroot _).2 ⟨i, rfl⟩)
  have hK3N : ∀ x : E, x ∈ K3N ↔ x ∈ K3 := by
    intro x
    constructor
    · intro hx
      have hle : K3N ≤ IntermediateField.extendScalars hF13 := by
        rw [IntermediateField.adjoin_le_iff]
        intro z hz
        obtain ⟨i, hi⟩ := (hroot z).1 hz
        have hu0 := (hU i).1
        have hζ : (z / ups i) ^ m = 1 := by rw [div_pow, hi, div_self (pow_ne_zero _ hu0)]
        have e : z = (z / ups i) * ups i := by field_simp
        show z ∈ K3
        rw [e]; exact K3.mul_mem (hμ _ hζ) (hups3 i)
      exact hle hx
    · intro hx
      have hle : F1 ⊔ IntermediateField.adjoin K (Set.range ups) ≤ K3N.restrictScalars K := by
        refine sup_le (fun y hy => ?_) ?_
        · exact (IntermediateField.mem_restrictScalars K).2 (K3N.algebraMap_mem ⟨y, hy⟩)
        · rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          exact (IntermediateField.mem_restrictScalars K).2 (hu3 i)
      exact (IntermediateField.mem_restrictScalars K).1 (hle (hK3 hx))
  have hgen : ∀ x ∈ K3N, x ∈ IntermediateField.adjoin F1 (Set.range ups) := by
    intro x hx
    have hle : F1 ⊔ IntermediateField.adjoin K (Set.range ups) ≤
        (IntermediateField.adjoin F1 (Set.range ups)).restrictScalars K := by
      refine sup_le (fun y hy => (IntermediateField.mem_restrictScalars K).2
        ((IntermediateField.adjoin F1 (Set.range ups)).algebraMap_mem ⟨y, hy⟩)) ?_
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact (IntermediateField.mem_restrictScalars K).2 (IntermediateField.subset_adjoin F1 _ ⟨i, rfl⟩)
    exact (IntermediateField.mem_restrictScalars K).1 (hle (hK3 ((hK3N x).1 hx)))

  let iAN : Algebra A K3N := ((algebraMap F1 K3N).comp (algebraMap A F1)).toAlgebra
  have : IsScalarTower A F1 K3N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let iO1N : Algebra (normalizationIn K O F1) K3N := ((algebraMap A K3N).comp (algebraMap (normalizationIn K O F1) A)).toAlgebra
  have : IsScalarTower (normalizationIn K O F1) A K3N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (normalizationIn K O F1) K3N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let iOO1 : Algebra O (normalizationIn K O F1) :=
    (Subalgebra.inclusion (fun x hx => mem_normalizationIn_of_mem K O hOK F1 hx)).toRingHom.toAlgebra
  have : IsScalarTower O (normalizationIn K O F1) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hOint : Algebra.IsIntegral O (normalizationIn K O F1) := ⟨fun z => by
    have h1 := ((mem_normalizationIn_iff K O F1).1 z.2).1
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom O (normalizationIn K O F1) E) Subtype.val_injective).1 h1⟩
  let iOA : Algebra O A := ((algebraMap (normalizationIn K O F1) A).comp (algebraMap O (normalizationIn K O F1))).toAlgebra
  let iON : Algebra O K3N := ((algebraMap A K3N).comp (algebraMap O A)).toAlgebra
  have : IsScalarTower O A K3N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower O K3N E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hintA : ∀ (a : E) (ha : a ∈ K3N), IsIntegral O a → IsIntegral A (⟨a, ha⟩ : K3N) := by
    intro a ha hia
    have h1 : IsIntegral O (⟨a, ha⟩ : K3N) :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O K3N E) Subtype.val_injective).1 hia
    exact h1.tower_top
  have hTB : ∀ x : K3N, IsIntegral A x → (x : E) ∈ B := by
    intro x hx
    obtain ⟨⟨c, hc⟩, hcx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M.primeCompl x hx
    rw [Submonoid.mk_smul, Algebra.smul_def] at hcx
    have hcE : IsIntegral (normalizationIn K O F1) ((c : E) * x) :=
      hcx.map (IsScalarTower.toAlgHom (normalizationIn K O F1) K3N E)
    have hcO : IsIntegral O ((c : E) * x) := isIntegral_trans _ hcE
    have hc3 : (c : E) * x ∈ normalizationIn K O K3 :=
      (mem_normalizationIn_iff K O K3).2 ⟨hcO, K3.mul_mem (hF13 ((mem_normalizationIn_iff K O F1).1 c.2).2) ((hK3N x).1 x.2)⟩
    have hcM : c ∉ M := hc
    have hc0 : (c : E) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hMp hcM
    have e : (x : E) = ((c : E) * x) * (c : E)⁻¹ := by field_simp
    rw [e]
    have hci := hinvB (ι c) (hMF c hcM)
    rw [hcoeι] at hci
    exact B.mul_mem (hleB hc3) hci
  have huA : ∀ j, IsIntegral A (⟨ups j, hu3 j⟩ : K3N) := fun j => by
    refine IsIntegral.of_pow hm ?_
    have e : (⟨ups j, hu3 j⟩ : K3N) ^ m = algebraMap A K3N ⟨ups j ^ m, (hU j).2.1⟩ := Subtype.ext rfl
    rw [e]; exact isIntegral_algebraMap
  have huiA : ∀ j, IsIntegral A (⟨(ups j)⁻¹, K3N.inv_mem (hu3 j)⟩ : K3N) := fun j => by
    refine IsIntegral.of_pow hm ?_
    have e : (⟨(ups j)⁻¹, K3N.inv_mem (hu3 j)⟩ : K3N) ^ m = algebraMap A K3N ⟨(ups j ^ m)⁻¹, (hU j).2.2⟩ :=
      Subtype.ext (by show ((ups j)⁻¹) ^ m = (ups j ^ m)⁻¹; rw [inv_pow])
    rw [e]; exact isIntegral_algebraMap
  have huB : ∀ j, ups j ∈ B ∧ (ups j)⁻¹ ∈ B ∧ ups j ≠ 0 := fun j =>
    ⟨hTB _ (huA j), hTB _ (huiA j), (hU j).1⟩
  let incl2 : integralClosure A K3N →+* B :=
    { toFun := fun x => ⟨((x : K3N) : E), hTB x x.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let NN : Ideal (integralClosure A K3N) := (maximalIdeal B).comap incl2
  have : NN.IsPrime := Ideal.comap_isPrime _ _
  have hI : ∀ σ : K3N ≃ₐ[F1] K3N, σ ∈ (⊥ : Subgroup (K3N ≃ₐ[F1] K3N)) ↔
      ∀ x y : integralClosure A K3N, (y : K3N) = σ (x : K3N) → y - x ∈ NN := by
    intro σ
    rw [Subgroup.mem_bot]
    constructor
    · rintro rfl x y hxy
      have : y = x := Subtype.ext hxy
      rw [this, sub_self]; exact NN.zero_mem
    · intro h
      have hσA : ∀ j, IsIntegral A (σ ⟨ups j, hu3 j⟩) := fun j =>
        (huA j).map (σ.toAlgHom.restrictScalars A)
      refine inertia_trivial_of_kummer F1 K3N hm ups hu3 hUF hgen B huB σ (fun j => hTB _ (hσA j)) fun j => ?_
      exact h ⟨⟨ups j, hu3 j⟩, huA j⟩ ⟨σ ⟨ups j, hu3 j⟩, hσA j⟩ rfl
  have hFU0 := (Algebra.unramifiedIffLeInertiaField A F1 K3N NN ⊥ hI ⊤).1 (by simp)
  set T' := Algebra.integralClosureIn A (⊤ : IntermediateField F1 K3N) with hT'
  have hT'le : T' ≤ integralClosure A K3N := inf_le_left
  let ψ : T' →+* B := incl2.comp (Subalgebra.inclusion hT'le).toRingHom
  let iTB : Algebra T' B := ψ.toAlgebra
  have hlocB : IsLocalization (NN.comap (Subalgebra.inclusion hT'le)).primeCompl B := by
    refine ⟨fun t => ?_, fun z => ?_, fun {x₁ x₂} hxy => ?_⟩
    · have ht : ψ t ∉ maximalIdeal B := t.2
      rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at ht
      exact ht
    · obtain ⟨a, b, hb, hz⟩ := (hmemB _).1 z.2
      have haN := (hK3N a).2 ((mem_normalizationIn_iff K O K3).1 a.2).2
      have hbN := (hK3N b).2 ((mem_normalizationIn_iff K O K3).1 b.2).2
      have haT : (⟨a, haN⟩ : K3N) ∈ T' :=
        Algebra.mem_integralClosureIn.2 ⟨hintA _ haN ((mem_normalizationIn_iff K O K3).1 a.2).1, IntermediateField.mem_top⟩
      have hbT : (⟨b, hbN⟩ : K3N) ∈ T' :=
        Algebra.mem_integralClosureIn.2 ⟨hintA _ hbN ((mem_normalizationIn_iff K O K3).1 b.2).1, IntermediateField.mem_top⟩
      have hb0 := coe_ne_zero_of_not_mem_prime _ _ hM3p hb
      have hbq : (⟨_, hbT⟩ : T') ∈ (NN.comap (Subalgebra.inclusion hT'le)).primeCompl := by
        show ψ ⟨_, hbT⟩ ∉ maximalIdeal B
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not, isUnit_subalgebra_iff]
        exact ⟨hb0, hinvB b hb⟩
      refine ⟨(⟨_, haT⟩, ⟨⟨_, hbT⟩, hbq⟩), Subtype.ext ?_⟩
      show (z : E) * b = a
      rw [hz]; field_simp
    · refine ⟨1, ?_⟩
      rw [Submonoid.coe_one, one_mul, one_mul]
      have h2 := congrArg (fun w : B => (w : E)) hxy
      exact Subtype.ext (Subtype.ext h2)
  let iAB : Algebra A B := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower A T' B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified A (Localization.AtPrime (NN.comap (Subalgebra.inclusion hT'le))) := hFU0
  have hFU : Algebra.FormallyUnramified A B :=
    Algebra.FormallyUnramified.of_equiv ((IsLocalization.algEquiv (NN.comap (Subalgebra.inclusion hT'le)).primeCompl
      (Localization.AtPrime (NN.comap (Subalgebra.inclusion hT'le))) B).restrictScalars A)
  have hfinT : Module.Finite A T' := Algebra.integralClosureFiniteCharZero A F1 K3N ⊤
  have : Algebra.EssFiniteType T' B :=
    Algebra.EssFiniteType.of_isLocalization _ (NN.comap (Subalgebra.inclusion hT'le)).primeCompl
  have : Algebra.EssFiniteType A B := Algebra.EssFiniteType.comp _ T' _
  have hloc' : IsLocalHom (algebraMap A B) := ⟨fun a ha => hloc.map_nonunit a ha⟩
  have hinj : Function.Injective (algebraMap A B) := fun a b h =>
    Subtype.ext (congrArg (fun w : B => (w : E)) h)
  exact ⟨hloc, Algebra.unramifiedOverNormalIsEssentiallyEtale A B hinj hloc' inferInstance inferInstance⟩

theorem kummerCover_essentiallyEtale (K : IntermediateField k E) (O : Subalgebra k E) (hOK : ∀ x ∈ O, x ∈ K)
    (hfrac : ∀ x ∈ K, ∃ a ∈ O, ∃ b ∈ O, b ≠ 0 ∧ x = a / b) [IsNoetherianRing O] [IsIntegrallyClosed O]
    [Algebra.IsAlgebraic K E] [IsAlgClosed E] (F1 K3 : IntermediateField K E) [FiniteDimensional K F1]
    (hF13 : F1 ≤ K3) {m r : ℕ} (hm : 0 < m) (hμ : ∀ z : E, z ^ m = 1 → z ∈ K3) (ups : Fin r → E)
    (hups3 : ∀ i, ups i ∈ K3) (hK3 : K3 ≤ F1 ⊔ IntermediateField.adjoin K (Set.range ups))
    (M3 : Ideal (normalizationIn K O K3)) [hM3 : M3.IsMaximal]
    (hU : ∀ i, ups i ≠ 0 ∧ ups i ^ m ∈ localizationAt (normalizationIn K O F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF13))) ∧
      (ups i ^ m)⁻¹ ∈ localizationAt (normalizationIn K O F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF13)))) :
    ∃ h : localizationAt (normalizationIn K O F1) (M3.comap (Subalgebra.inclusion (normalizationIn_mono K O hF13))) ≤ localizationAt (normalizationIn K O K3) M3,
      IsLocalHom (Subalgebra.inclusion h) ∧
      @Algebra.EssentiallyEtale _ _ _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra :=
  kummerCover_essentiallyEtale_of_equations K O hOK hfrac F1 K3 hF13 hm hμ ups hups3 hK3 M3 _ _ rfl rfl hU

end Foliation.AllRanks.Local.Slicing
