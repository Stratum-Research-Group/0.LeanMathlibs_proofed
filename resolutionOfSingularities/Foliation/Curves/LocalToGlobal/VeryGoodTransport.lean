import Foliation.Curves.LocalToGlobal.SubfieldAsAlgebra
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.LocalToGlobal

open Desingularization.LogRegularModels Compat.Torification GlobalStep Statement.CompleteModels

variable {k K E : Type u} [Field k] [Field K] [Algebra k K] [Field E] [Algebra k E]

theorem veryGood_of_data_in_extension [CharZero k] (hV1 : VeryGoodOfDataAtOneMaximalIdeal.{u}) (D : Derivation k K K)
    (X W₁ : Model k K) (hW₁ : IsNormalVariety W₁)
    (ι : K →ₐ[k] E) (Kf : IntermediateField k E) (hKf : ∀ x : E, x ∈ Kf ↔ ∃ a : K, ι a = x)
    (hE : IsAlgClosed E)
    (St : Subalgebra k E) (hy : St.comap ι ∈ W₁)
    (R₀ : Subalgebra k K) (hR₀ : R₀ ∈ X) (hdom : Dominates (St.comap ι) R₀) (l : K)
    (hl : IsLocalGeneratorAt k D R₀ l)
    (fπ : K) (hfπ : fπ ≠ 0) (hpull : pullback X (nonGoodLocusIdeal D X) (St.comap ι) = spanIn (St.comap ι) {fπ})
    (Dc : Derivation k E E) (hDc : ∀ a : K, Dc (ι a) = ι (l * D a))
    {I : Type} [Fintype I] [Nonempty I] (ρ : I → E) (m : ℕ) (hm : 0 < m)
    (hρ : ∀ i, ρ i ^ m ∈ St ∧ ρ i ^ m ∈ Kf)
    (a : I → ℕ) (ha : ∀ i, 0 < a i) (c0 : I → ℤ) :
    let Kp : IntermediateField Kf E := IntermediateField.adjoin Kf (Set.range ρ ∪ {ζ | ζ ^ m = 1})
    let Sp : Subalgebra k E := St ⊓ (Kp.restrictScalars k).toSubalgebra
    let Ot : Set E := {x | x ∈ Kp ∧ ∃ p : Polynomial E, p.Monic ∧ (∀ j, p.coeff j ∈ St ∧ p.coeff j ∈ Kf) ∧
      p.eval x = 0}
    (Sp : Set E) = {z | ∃ a ∈ Ot, ∃ b ∈ Ot, ¬ IsNonunitIn (Sp : Set E) b ∧ z = a / b} →
    (∃ u : E, u ≠ 0 ∧ u ∈ Sp ∧ u⁻¹ ∈ Sp ∧ ι fπ = u * ∏ i, ρ i ^ a i) →
    IsRegularLocalRing Sp →
    (∀ i, ρ i ∈ Sp ∧ IsNonunitIn (Sp : Set E) (ρ i)) →
    (∀ cf : I → E, (∀ i, cf i ∈ Sp) →
      (∑ i, cf i * ρ i) ∈ ((↑) : Sp → E) '' ((maximalIdealOf k Sp ^ 2 : Ideal Sp) : Set Sp) →
      ∀ i, IsNonunitIn (Sp : Set E) (cf i)) →
    (∀ s ∈ Sp, (∏ i, ρ i ^ c0 i)⁻¹ * Dc s ∈ Sp) →
    (∀ i, ∃ g ∈ Sp, (∏ j, ρ j ^ c0 j)⁻¹ * Dc (ρ i) = ρ i * g) →
    IsLogCanonicalAt k Sp (fun x => (∏ i, ρ i ^ c0 i)⁻¹ * Dc x) →
    IsVeryGood D X W₁ (St.comap ι) := by
  intro Kp Sp Ot hloc hv3 hreg hnon hind hv4a hv4b hv4c
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k

  let Kk : IntermediateField k E := Kp.restrictScalars k
  have hKkmem : ∀ x : E, x ∈ Kk ↔ x ∈ Kp := fun x => Iff.rfl
  have hKfKp : ∀ x : E, x ∈ Kf → x ∈ Kp := fun x hx => Kp.algebraMap_mem ⟨x, hx⟩
  have hKK : ∀ a : K, ι a ∈ Kk := fun a => (hKkmem _).2 (hKfKp _ ((hKf _).2 ⟨a, rfl⟩))
  letI algK : Algebra K Kk := (baseToIntermediate ι Kk hKK).toAlgebra
  haveI := isScalarTower_baseToIntermediate ι Kk hKK
  have hφ : ∀ a : K, ((algebraMap K Kk a : Kk) : E) = ι a := fun a => rfl
  let j : Kk →+* E := algebraMap Kk E
  have hj : ∀ z : Kk, j z = (z : E) := fun z => rfl

  set y : Subalgebra k K := St.comap ι with hydef
  have hyι : ∀ a, a ∈ y ↔ ι a ∈ St := fun a => Iff.rfl
  have hSpKp : ∀ p : E, p ∈ Sp → p ∈ Kp := fun p hp => hp.2
  have hsurj : ∀ p ∈ Sp, ∃ z : Kk, j z = p := fun p hp => ⟨⟨p, hSpKp p hp⟩, rfl⟩
  haveI : IsLocalRing Sp := hreg.toIsLocalRing

  let Oti : Subalgebra y Kk := integralClosure y Kk
  have hR : ∀ r : y, algebraMap y Kk r = algebraMap K Kk (r : K) := fun r => rfl
  let Ot' : Subalgebra k Kk :=
    { carrier := (Oti : Set Kk)
      mul_mem' := fun ha hb => Oti.mul_mem ha hb
      add_mem' := fun ha hb => Oti.add_mem ha hb
      algebraMap_mem' := fun c => by
        have : algebraMap k Kk c = algebraMap y Kk (algebraMap k y c) := by
          apply Subtype.ext; show algebraMap k E c = ι (algebraMap k K c); rw [ι.commutes]
        rw [this]; exact Oti.algebraMap_mem _ }
  have hOtmem : ∀ x : Kk, x ∈ Ot' ↔ IsIntegral y x := fun x => Iff.rfl
  have hOt : (Ot' : Set Kk) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ i, p.coeff i ∈ y) ∧
      p.eval₂ (algebraMap K Kk) x = 0} := by
    ext x
    show IsIntegral y x ↔ _
    have hc : (algebraMap K Kk).comp (algebraMap y K) = algebraMap y Kk := RingHom.ext fun r => rfl
    constructor
    · rintro ⟨p, hp, h0⟩
      refine ⟨p.map (algebraMap y K), hp.map _, fun i => ?_, ?_⟩
      · rw [Polynomial.coeff_map]; exact (p.coeff i).2
      · rw [Polynomial.eval₂_map, hc]; exact h0
    · rintro ⟨p, hp, hc', h0⟩
      have hl : p ∈ Polynomial.lifts (algebraMap y K) := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro n; exact ⟨⟨_, hc' n⟩, rfl⟩
      obtain ⟨q, hmap, -, hmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hp
      refine ⟨q, hmon, ?_⟩
      rw [← hc, ← Polynomial.eval₂_map, hmap]; exact h0

  have memOt : ∀ x : Kk, x ∈ Ot' → (x : E) ∈ Ot := by
    intro x hx
    have hx' : x ∈ (Ot' : Set Kk) := hx
    rw [hOt] at hx'
    exact ⟨x.2, (exists_monic_subalgebra_iff_of_embedding ι Kk hφ y St hyι Kf hKf x).1 hx'⟩
  have ofOt : ∀ x : E, x ∈ Ot → ∃ x' : Kk, x' ∈ Ot' ∧ (x' : E) = x := by
    rintro x ⟨hxK, hxp⟩
    refine ⟨⟨x, hxK⟩, ?_, rfl⟩
    have : (⟨x, hxK⟩ : Kk) ∈ (Ot' : Set Kk) := by
      rw [hOt]; exact (exists_monic_subalgebra_iff_of_embedding ι Kk hφ y St hyι Kf hKf ⟨x, hxK⟩).2 hxp
    exact this
  have hOtSp : ∀ x : Kk, x ∈ Ot' → (x : E) ∈ Sp := by
    intro x hx
    have h1 : (1 : E) ∈ Ot := memOt 1 Ot'.one_mem
    have : (x : E) ∈ (Sp : Set E) := by
      rw [hloc]
      refine ⟨x, memOt x hx, 1, h1, ?_, (div_one _).symm⟩
      unfold IsNonunitIn
      simp only [one_ne_zero, inv_one, false_or, not_not, SetLike.mem_coe]
      exact Sp.one_mem
    exact this

  let ψ : Ot' →+* Sp :=
    { toFun := fun x => ⟨((x : Kk) : E), hOtSp x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let M : Ideal Ot' := Ideal.comap ψ (IsLocalRing.maximalIdeal Sp)
  have hM : ∀ x : Ot', x ∈ M ↔ IsNonunitIn (Sp : Set E) ((x : Kk) : E) := by
    intro x
    show ψ x ∈ IsLocalRing.maximalIdeal Sp ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact (isNonunitIn_iff_not_isUnit (ψ x)).symm
  haveI hMp : M.IsPrime := Ideal.comap_isPrime ψ _
  have hyloc : IsLocalRing y :=
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k).loc_iff.1 (isLocalSubalgebra_of_mem_isVariety (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k) hW₁ hy)
  let f : y →+* Ot' := RingHom.codRestrict (algebraMap y Kk) Ot' (fun r => Oti.algebraMap_mem r)
  have hf : f.IsIntegral := by
    intro x
    obtain ⟨p, hp, h0⟩ := (hOtmem x).1 x.2
    refine ⟨p, hp, ?_⟩
    apply Subtype.ext
    have hc : (algebraMap Ot' Kk).comp f = algebraMap y Kk := RingHom.ext fun r => rfl
    have := Polynomial.hom_eval₂ p f (algebraMap Ot' Kk) x
    rw [hc] at this
    show algebraMap Ot' Kk (Polynomial.eval₂ f x p) = 0
    rw [this]; exact h0
  have hcomap : M.comap f = IsLocalRing.maximalIdeal y := by
    ext r
    rw [Ideal.mem_comap, hM, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← isNonunitIn_iff_not_isUnit]
    show IsNonunitIn (Sp : Set E) (ι r) ↔ IsNonunitIn (y : Set K) (r : K)
    unfold IsNonunitIn
    have h0 : ι r = 0 ↔ (r : K) = 0 := ⟨fun h => ι.toRingHom.injective (by rw [map_zero]; exact h),
      fun h => by rw [h, map_zero]⟩
    have h1 : (ι r)⁻¹ ∈ (Sp : Set E) ↔ (r : K)⁻¹ ∈ (y : Set K) := by
      rw [← map_inv₀]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, hKfKp _ ((hKf _).2 ⟨_, rfl⟩)⟩
    rw [h0, h1]
  have hMmax : M.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' f hf M (by rw [hcomap]; exact IsLocalRing.maximalIdeal.isMaximal y)

  have hOP : ∀ z : Kk, z ∈ Desingularization.LogRegularModels.localizationAt Ot' M ↔ j z ∈ Sp := by
    intro z
    constructor
    · intro hz
      have hle : Desingularization.LogRegularModels.localizationAt Ot' M ≤ Sp.comap (IsScalarTower.toAlgHom k Kk E) := by
        unfold Desingularization.LogRegularModels.localizationAt
        refine Algebra.adjoin_le ?_
        rintro x (hx | ⟨b, hb, rfl⟩)
        · exact hOtSp x hx
        · have hb' := (not_congr (hM b)).1 hb
          unfold IsNonunitIn at hb'
          simp only [not_or, not_not] at hb'
          show (((b : Kk)⁻¹ : Kk) : E) ∈ Sp
          rw [IntermediateField.coe_inv]; exact hb'.2
      exact hle hz
    · intro hz
      have hz' : (z : E) ∈ (Sp : Set E) := hz
      rw [hloc] at hz'
      obtain ⟨a, ha, b, hb, hbu, hzab⟩ := hz'
      obtain ⟨a', ha', rfl⟩ := ofOt a ha
      obtain ⟨b', hb', rfl⟩ := ofOt b hb
      have hbM : (⟨b', hb'⟩ : Ot') ∉ M := by rw [hM]; exact hbu
      have hzeq : z = a' * b'⁻¹ := by
        apply Subtype.ext
        rw [hzab, IntermediateField.coe_mul, IntermediateField.coe_inv, div_eq_mul_inv]
      rw [hzeq]
      unfold Desingularization.LogRegularModels.localizationAt
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha'))
        (Algebra.subset_adjoin (Or.inr ⟨⟨b', hb'⟩, hbM, rfl⟩))

  let e := Fintype.equivFin I
  have hρKp : ∀ i, ρ i ∈ Kp := fun i => IntermediateField.subset_adjoin Kf _ (Or.inl ⟨i, rfl⟩)
  let n : Fin (Fintype.card I) → Kk := fun t => ⟨ρ (e.symm t), hρKp _⟩
  let G : Fin (Fintype.card I) → K := fun t => ((hKf _).1 (hρ (e.symm t)).2).choose
  have hG : ∀ t, ι (G t) = ρ (e.symm t) ^ m := fun t => ((hKf _).1 (hρ (e.symm t)).2).choose_spec
  haveI : NeZero (m : E) := ⟨Nat.cast_ne_zero.2 hm.ne'⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζE, hζE⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m E)
    (ne_of_gt (Polynomial.degree_cyclotomic_pos m E hm))
  have hprim : IsPrimitiveRoot ζE m := (Polynomial.isRoot_cyclotomic_iff).1 hζE
  have hζKp : ζE ∈ Kp := IntermediateField.subset_adjoin Kf _ (Or.inr hprim.pow_eq_one)
  let ζ : Kk := ⟨ζE, hζKp⟩
  have hζ : IsPrimitiveRoot ζ m := hprim.of_map_of_injective (f := algebraMap Kk E) (algebraMap Kk E).injective
  have hn : ∀ t, n t ^ m = algebraMap K Kk (G t) := by
    intro t; apply Subtype.ext; rw [hφ, hG]; rfl
  have htop : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤ := by
    refine adjoin_eq_top_of_generators ι Kk hφ Kf hKf Kp hKkmem (Set.range ρ ∪ {ζ | ζ ^ m = 1}) rfl _ ?_
    rintro s (⟨i, rfl⟩ | hs)
    · refine ⟨n (e i), IntermediateField.subset_adjoin K _ (Set.mem_insert_of_mem _ ⟨e i, rfl⟩), ?_⟩
      show ρ (e.symm (e i)) = ρ i
      rw [Equiv.symm_apply_apply]
    · obtain ⟨t, -, ht⟩ := hprim.eq_pow_of_pow_eq_one hs
      refine ⟨ζ ^ t, pow_mem (IntermediateField.subset_adjoin K _ (Set.mem_insert _ _)) t, ?_⟩
      rw [← ht]; rfl

  have halg : ∀ s ∈ insert ζ (Set.range n), IsAlgebraic K s := by
    rintro s (rfl | ⟨t, rfl⟩)
    · refine ⟨Polynomial.X ^ m - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero hm 1, ?_⟩
      simp [hζ.pow_eq_one]
    · refine ⟨Polynomial.X ^ m - Polynomial.C (G t), Polynomial.X_pow_sub_C_ne_zero hm _, ?_⟩
      simp [hn t]
  have hOP' : ∀ z : Kk, z ∈ Desingularization.LogRegularModels.localizationAt Ot' M ↔ j z ∈ Sp := hOP
  let a' : Fin (Fintype.card I) → ℕ := fun t => a (e.symm t)
  let c0' : Fin (Fintype.card I) → ℤ := fun t => c0 (e.symm t)
  have hprodρ : j (∏ t, n t ^ c0' t) = ∏ i, ρ i ^ c0 i := by
    rw [map_prod]
    simp only [map_zpow₀]
    exact Equiv.prod_comp e.symm (fun i => ρ i ^ c0 i)
  have hVD : KummerVeryGoodDataAt D l fπ n a' c0' Ot' M := by
    obtain ⟨uE, hu0, huSp, huiSp, hfu⟩ := hv3
    refine ⟨hMmax, ?_, isRegularLocalRing_of_embedding j (Desingularization.LogRegularModels.localizationAt Ot' M) Sp hOP' hsurj, fun t => ?_, ?_, ?_⟩
    · refine ⟨⟨uE, hSpKp _ huSp⟩, fun h => hu0 (congrArg Subtype.val h), (hOP' _).2 huSp,
        (hOP' _).2 (by rw [map_inv₀]; exact huiSp), ?_⟩
      apply j.injective
      rw [map_mul, map_prod]
      show ι fπ = uE * _
      rw [hfu]
      congr 1
      simp only [map_pow]
      exact (Equiv.prod_comp e.symm (fun i => ρ i ^ a i)).symm
    · exact ⟨(hOP' _).2 (hnon _).1, (isNonunitIn_iff_of_embedding j (Desingularization.LogRegularModels.localizationAt Ot' M) Sp hOP' hsurj _).2 (hnon _).2⟩
    · intro c hc hsq
      have hcSp : ∀ i, j (c (e i)) ∈ Sp := fun i => (hOP' _).1 (hc _)
      have hsum : j (∑ t, c t * n t) = ∑ i, j (c (e i)) * ρ i := by
        rw [map_sum]
        simp only [map_mul]
        rw [← Equiv.sum_comp e]
        simp only [n, Equiv.symm_apply_apply]
        rfl
      have := hind (fun i => j (c (e i))) hcSp (by
        rw [← hsum, ← mem_maximalIdealOf_sq_iff_of_embedding j (Desingularization.LogRegularModels.localizationAt Ot' M) Sp hOP' hsurj]; exact hsq)
      intro t
      rw [isNonunitIn_iff_of_embedding j (Desingularization.LogRegularModels.localizationAt Ot' M) Sp hOP' hsurj]
      have h2 := this (e.symm t)
      simpa using h2
    · intro δ hδ
      have hag : ∀ z : Kk, ((δ z : Kk) : E) = Dc (z : E) :=
        derivation_eq_of_agree_on_base ι Kk hφ _ htop halg δ Dc (fun a0 => by rw [hδ a0, hφ, hDc])
      have hθ : ∀ z : Kk, j ((∏ t, n t ^ c0' t)⁻¹ * δ z) = (∏ i, ρ i ^ c0 i)⁻¹ * Dc (j z) := by
        intro z; rw [map_mul, map_inv₀, hprodρ]; exact congrArg _ (hag z)
      refine ⟨fun s hs => (hOP' _).2 (by rw [hθ]; exact hv4a _ ((hOP' s).1 hs)), fun t => ?_, ?_⟩
      · obtain ⟨g, hg, hgeq⟩ := hv4b (e.symm t)
        obtain ⟨g', rfl⟩ := hsurj g hg
        refine ⟨g', (hOP' _).2 hg, ?_⟩
        apply j.injective
        rw [hθ, map_mul]
        exact hgeq
      · exact isLogCanonicalAt_of_embedding j (Desingularization.LogRegularModels.localizationAt Ot' M) Sp hOP' hsurj _ _ hθ hv4c
  exact hV1 k K D X W₁ y R₀ l fπ hW₁ hy hR₀ hdom hl hfπ hpull (Fintype.card I) m G Fintype.card_pos hm
    (fun t => by show ι (G t) ∈ St; rw [hG]; exact (hρ _).1) Kk n ζ hn hζ htop a' c0' (fun t => ha _) Ot' hOt
    ⟨M, hVD⟩

end Foliation.Curves.LocalToGlobal
