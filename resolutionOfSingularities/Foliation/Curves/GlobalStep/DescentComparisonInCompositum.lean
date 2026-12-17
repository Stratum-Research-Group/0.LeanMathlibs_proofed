import Foliation.Curves.GlobalStep.DescentGeneratorsAndChartUnits

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

set_option maxHeartbeats 1000000 in

theorem exists_isUnitIn_mul_mem_ak_of_ak_succ_eq_of_compositum (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {a : IdealSheaf k K}
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (ch : KummerChart D X W V L)
    {L₁ : Type u} [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁] (ch₁ : KummerChart D X W V L₁)
    (hm : ch.m = ch₁.m) {R : Subalgebra k K} (hR : R ∈ spec ch.A) (hR₁ : R ∈ spec ch₁.A)
    {r r₁ : ℕ} (f : Fin r → K) (f₁ : Fin r₁ → K) (hf : IsGeneratedOn ch.A a (Set.range f))
    (hf₁ : IsGeneratedOn ch₁.A a (Set.range f₁)) (hl : ch.l ≠ 0) {k₁ : ℕ} (hk : ch₁.derivativeIdeal f₁ (k₁ + 1) = ch₁.derivativeIdeal f₁ k₁)
    {F : Type u} [Field F] [Algebra L F] [FiniteDimensional L F] (ι₁ : L₁ →+* F)
    (hι₁ : ∀ a : K, ι₁ (algebraMap K L₁ a) = algebraMap L F (algebraMap K L a)) :
    ∀ x ∈ ch.derivativeIdeal f (k₁ + 1), ∃ b ∈ ch.A, IsUnitIn R b ∧
      ∀ y : ch.A', (y : L) = algebraMap K L b * x → y ∈ ch.derivativeIdeal f k₁ := by
  intro x hx
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hAR : ch.A ≤ R := (hB.spec_iff.1 hR).2.1
  have hA₁R : ch₁.A ≤ R := (hB.spec_iff.1 hR₁).2.1
  have hRW : R ∈ W := hV.1.1 (ch.spec_subset hR)
  have hδ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW hV ch
  have hδ₁ := kummerChart_derivation_mem_of_rootScaledDerivationPreservesKummerNormalisation rootScaledDerivationPreservesKummerNormalisation hX hW hV ch₁

  obtain ⟨c, hcR, hc⟩ := isLocalGeneratorAt_ratio_mem hW hRW (ch.isGeneratorAt R hR) (ch₁.isGeneratorAt R hR₁)
  obtain ⟨c', hc'R, hc'⟩ := isLocalGeneratorAt_ratio_mem hW hRW (ch₁.isGeneratorAt R hR₁) (ch.isGeneratorAt R hR)
  have hcc' : c * c' = 1 := by
    have h1 : ch.l = (c * c') * ch.l := by rw [mul_assoc, ← hc', ← hc]
    have h2 : (c * c' - 1) * ch.l = 0 := by linear_combination -h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hl)
  have hc0 : c ≠ 0 := left_ne_zero_of_mul_eq_one hcc'
  have hcinv : c⁻¹ ∈ R := by rw [← eq_inv_of_mul_eq_one_right hcc']; exact hc'R

  have hG₁ : IsDeltaLocalEquation D X W ch.m R ch₁.G := hm ▸ ch₁.isDeltaLocalEquation R hR₁
  have hVU : IsUnitIn R (ch₁.G ^ ch.m / ch.G ^ ch.m) :=
    localEquationsDifferByUnit k K D X W hX hW R hRW ch.m ch.m ch₁.G ch.G ch.m_pos ch.m_pos hG₁ (ch.isDeltaLocalEquation R hR)

  let _ : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra k F := ((algebraMap L F).comp (algebraMap k L)).toAlgebra
  have : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower k K F := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap L F (algebraMap k L a) = algebraMap L F (algebraMap K L (algebraMap k K a))
    rw [IsScalarTower.algebraMap_apply k K L a])
  have hKF : ∀ a : K, algebraMap K F a = algebraMap L F (algebraMap K L a) := fun _ => rfl
  have hcomm : ∀ a : k, ι₁ (algebraMap k L₁ a) = algebraMap k F a := fun a => by
    show ι₁ (algebraMap k L₁ a) = algebraMap L F (algebraMap k L a)
    rw [IsScalarTower.algebraMap_apply k K L₁, hι₁, IsScalarTower.algebraMap_apply k K L a]
  let ι₁k : L₁ →ₐ[k] F := { ι₁ with commutes' := hcomm }

  have : Algebra.IsAlgebraic L F := Algebra.IsAlgebraic.of_finite L F
  obtain ⟨δ₃, hδ₃'⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := L) (F' := F) (M := F)
    ((Algebra.linearMap L F).compDer ch.δ)
  have hδ₃ : ∀ y : L, δ₃ (algebraMap L F y) = algebraMap L F (ch.δ y) := fun y => by
    have := congrArg (fun d : Derivation k L F => d y) hδ₃'
    simpa using this

  have hg := kummerChart_equationRoot_ne_zero ch
  have hg₁ := kummerChart_equationRoot_ne_zero ch₁
  have hιg : algebraMap L F ch.g ≠ 0 := (map_ne_zero _).2 hg
  have hιg₁ : ι₁ ch₁.g ≠ 0 := (map_ne_zero ι₁).2 hg₁
  set w : F := ι₁ ch₁.g / algebraMap L F ch.g with hw
  have hw0 : w ≠ 0 := div_ne_zero hιg₁ hιg
  have e1 : ι₁ ch₁.g ^ ch.m = algebraMap K F ch₁.G := by rw [← map_pow, hm, ch₁.g_pow, hι₁]; rfl
  have e2 : algebraMap L F ch.g ^ ch.m = algebraMap K F ch.G := by rw [← map_pow, ch.g_pow]; rfl
  have hwm : w ^ ch.m = algebraMap K F (ch₁.G / ch.G) := by rw [hw, div_pow, e1, e2, map_div₀]
  have hwmm : w ^ (ch.m * ch.m) = algebraMap K F (ch₁.G ^ ch.m / ch.G ^ ch.m) := by
    rw [pow_mul, hwm, ← map_pow, div_pow]
  set η : F := algebraMap K F c * w with hη
  have hη0 : η ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hc0) hw0

  have hrel : ∀ z : L₁, δ₃ (ι₁ z) = η * ι₁ (ch₁.δ z) := by
    let _ : Algebra L₁ F := ι₁.toAlgebra
    have : IsScalarTower K L₁ F := IsScalarTower.of_algebraMap_eq (fun a => (hι₁ a).symm)
    have : IsScalarTower k L₁ F := IsScalarTower.of_algebraMap_eq (fun a => (ι₁k.commutes a).symm)
    have : FiniteDimensional K L₁ := kummerChart_field_finiteDimensional ch₁
    have : Algebra.IsAlgebraic K L₁ := Algebra.IsAlgebraic.of_finite K L₁
    let D₁ : Derivation k L₁ F := δ₃.compAlgebraMap L₁
    let D₂ : Derivation k L₁ F := ((LinearMap.mulLeft L₁ η).comp (Algebra.linearMap L₁ F)).compDer ch₁.δ
    have hD : D₁ = D₂ := by
      apply Algebra.derivation_eq_of_compAlgebraMap_eq (F := K)
      ext a
      show δ₃ (ι₁ (algebraMap K L₁ a)) = η * ι₁ (ch₁.δ (algebraMap K L₁ a))
      rw [hι₁, hδ₃, ch.δ_eq, ch₁.δ_eq, hc, map_mul ι₁, map_inv₀ ι₁, hι₁, hη, hw]
      simp only [map_mul, map_inv₀, hKF]
      field_simp
    intro z
    exact congrArg (fun d : Derivation k L₁ F => d z) hD

  let S : Set F := (algebraMap L F '' (ch.A' : Set L)) ∪ (algebraMap K F '' (R : Set K)) ∪
    (ι₁ '' (ch₁.A' : Set L₁)) ∪ {w, w⁻¹}
  let B : Subalgebra k F := Algebra.adjoin k S
  have hSB : ∀ z ∈ S, z ∈ B := fun z hz => Algebra.subset_adjoin hz
  have hA'B : ∀ y ∈ ch.A', algebraMap L F y ∈ B := fun y hy => hSB _ (Or.inl (Or.inl (Or.inl ⟨y, hy, rfl⟩)))
  have hRB : ∀ r ∈ R, algebraMap K F r ∈ B := fun r hr => hSB _ (Or.inl (Or.inl (Or.inr ⟨r, hr, rfl⟩)))
  have hA₁'B : ∀ y ∈ ch₁.A', ι₁ y ∈ B := fun y hy => hSB _ (Or.inl (Or.inr ⟨y, hy, rfl⟩))
  have hwB : w ∈ B := hSB _ (Or.inr (Or.inl rfl))
  have hwiB : w⁻¹ ∈ B := hSB _ (Or.inr (Or.inr rfl))

  have hδA : ∀ z ∈ ch.A, δ₃ (algebraMap K F z) ∈ B := fun z hz => by
    rw [hKF, hδ₃]; exact hA'B _ (hδ _ (kummerChart_algebraMap_mem_integralClosure' ch hz))
  have hδR : ∀ r ∈ R, δ₃ (algebraMap K F r) ∈ B := by
    intro r hr
    obtain ⟨b, hbA, hbU, hbr⟩ := exists_isUnitIn_mul_mem_of_mem_spec hR hr
    have hb0 : b ≠ 0 := hbU.2.1
    have hr' : algebraMap K F r = algebraMap K F (b * r) * algebraMap K F b⁻¹ := by
      rw [← map_mul]; congr 1; field_simp
    have hbinv : δ₃ (algebraMap K F b⁻¹) ∈ B := by
      rw [map_inv₀, Derivation.leibniz_inv, smul_eq_mul]
      exact B.mul_mem (B.neg_mem (B.pow_mem (by rw [← map_inv₀]; exact hRB _ hbU.2.2) 2)) (hδA b hbA)
    rw [hr', Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hRB _ (hAR hbr)) hbinv) (B.mul_mem (hRB _ hbU.2.2) (hδA _ hbr))
  have hδw : δ₃ w ∈ B := by
    rw [derivation_apply_eq_of_pow_charZero δ₃ (ch.m * ch.m) (Nat.mul_pos ch.m_pos ch.m_pos) w, hwmm]
    refine B.mul_mem (B.mul_mem (B.mul_mem hwB (hδR _ hVU.1)) ?_) (B.algebraMap_mem _)
    rw [← map_inv₀]; exact hRB _ hVU.2.2
  have hθB : ∀ z ∈ B, δ₃ z ∈ B := by
    refine leibniz_map_adjoin_le (⇑δ₃) (map_add δ₃) (fun x y => by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul])
      S B le_rfl (fun c0 => by rw [Derivation.map_algebraMap]; exact B.zero_mem) ?_
    rintro z (((⟨y, hy, rfl⟩ | ⟨r0, hr0, rfl⟩) | ⟨y, hy, rfl⟩) | hz)
    · rw [hδ₃]; exact hA'B _ (hδ _ hy)
    · exact hδR r0 hr0
    · rw [hrel]; exact B.mul_mem (B.mul_mem (hRB _ hcR) hwB) (hA₁'B _ (hδ₁ _ hy))
    · rcases hz with rfl | rfl
      · exact hδw
      · rw [Derivation.leibniz_inv, smul_eq_mul]
        exact B.mul_mem (B.neg_mem (B.pow_mem hwiB 2)) hδw

  have : IsScalarTower R L F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hRint : ∀ r ∈ R, IsIntegral R (algebraMap K F r) := fun r hr => by
    have : algebraMap K F r = algebraMap R F ⟨r, hr⟩ := rfl
    rw [this]; exact isIntegral_algebraMap
  have hBint : ∀ z ∈ B, IsIntegral R z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with ((⟨y, hy, rfl⟩ | ⟨r0, hr0, rfl⟩) | ⟨y, hy, rfl⟩) | hz
      · have h1 : IsIntegral ch.A y := (kummerChart_mem_integralClosure_iff ch y).1 hy
        have h2 : IsIntegral R y :=
          isIntegral_of_ringHom_compatible (Subalgebra.inclusion hAR).toRingHom (fun _ => rfl) h1
        exact h2.algebraMap
      · exact hRint r0 hr0
      · have h1 : IsIntegral ch₁.A y := (kummerChart_mem_integralClosure_iff ch₁ y).1 hy
        exact IsIntegral.map_of_comp_eq (Subalgebra.inclusion hA₁R).toRingHom ι₁
          (RingHom.ext fun a => (hι₁ (a : K)).symm) h1
      · rcases hz with rfl | rfl
        · refine IsIntegral.of_pow (Nat.mul_pos ch.m_pos ch.m_pos) ?_
          rw [hwmm]; exact hRint _ hVU.1
        · refine IsIntegral.of_pow (Nat.mul_pos ch.m_pos ch.m_pos) ?_
          rw [inv_pow, hwmm, ← map_inv₀]; exact hRint _ hVU.2.2
    | algebraMap c0 =>
      rw [IsScalarTower.algebraMap_apply k K F]; exact hRint _ (R.algebraMap_mem c0)
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy

  have hfA : ∀ i, algebraMap K L (f i) ∈ ch.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch (hf.1 ⟨i, rfl⟩)
  have hf₁A : ∀ i, algebraMap K L₁ (f₁ i) ∈ ch₁.A' := fun i => kummerChart_algebraMap_mem_integralClosure' ch₁ (hf₁.1 ⟨i, rfl⟩)
  have hfB : ∀ i, algebraMap K F (f i) ∈ B := fun i => hRB _ (hAR (hf.1 ⟨i, rfl⟩))
  have hf₁B : ∀ i, algebraMap K F (f₁ i) ∈ B := fun i => hRB _ (hA₁R (hf₁.1 ⟨i, rfl⟩))
  have hφ : ∀ y ∈ ch.A', (IsScalarTower.toAlgHom k L F) y ∈ B := fun y hy => hA'B y hy
  have eq1 : ∀ n, Ideal.map ((IsScalarTower.toAlgHom k L F).toRingHom.restrict ch.A' B hφ) (ch.derivativeIdeal f n) =
      iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f i)) n :=
    fun n => map_iteratedDerivationIdeal_eq_iteratedDerivationIdeal_comp ch.A' ch.δ hδ B δ₃ (IsScalarTower.toAlgHom k L F) hφ (fun y => hδ₃ y)
      (fun i => algebraMap K L (f i)) hfA n
  have hηB : η ∈ B := B.mul_mem (hRB _ hcR) hwB
  have hηiB : η⁻¹ ∈ B := by rw [hη, mul_inv, ← map_inv₀]; exact B.mul_mem (hRB _ hcinv) hwiB
  have eq2 : ∀ n, Ideal.map (ι₁k.toRingHom.restrict ch₁.A' B hA₁'B) (ch₁.derivativeIdeal f₁ n) =
      iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f₁ i)) n := by
    intro n
    have := map_iteratedDerivationIdeal_eq_iteratedDerivationIdeal_comp_of_comm_mul_unit ch₁.A' ch₁.δ hδ₁ B δ₃ hθB ι₁k hA₁'B hηB hηiB hη0 hrel
      (fun i => algebraMap K L₁ (f₁ i)) hf₁A n
    have hfun : (fun i => ι₁k (algebraMap K L₁ (f₁ i))) = fun i => algebraMap K F (f₁ i) :=
      funext fun i => hι₁ (f₁ i)
    rw [hfun] at this
    exact this
  have hsub : ∀ {s s' : ℕ} (g : Fin s → K) (g' : Fin s' → K), (∀ i, g i ∈ spanIn R (Set.range g')) →
      (∀ j, algebraMap K F (g' j) ∈ B) →
      Ideal.span {x : B | ∃ i, (x : F) = algebraMap K F (g i)} ≤
        Ideal.span {x : B | ∃ j, (x : F) = algebraMap K F (g' j)} := by
    intro s s' g g' hg hg'B
    apply Ideal.span_le.2
    rintro y ⟨i, hy⟩
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (hg i)
    have hye : y = ∑ j, (⟨algebraMap K F (cc j), hRB _ (cc j).2⟩ : B) * ⟨_, hg'B j⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
      rw [hy, ← hcc, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    rw [hye]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hspan := hf.2 R hR
  have hspan₁ := hf₁.2 R hR₁
  have eq0 : iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f i)) 0 = iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f₁ i)) 0 := by
    rw [iteratedDerivationIdeal_zero_eq_span_range B δ₃ hθB _ hfB, iteratedDerivationIdeal_zero_eq_span_range B δ₃ hθB _ hf₁B]
    apply le_antisymm
    · exact hsub f f₁ (fun i => by rw [← hspan₁, hspan]; exact Submodule.subset_span ⟨i, rfl⟩) hf₁B
    · exact hsub f₁ f (fun i => by rw [← hspan, hspan₁]; exact Submodule.subset_span ⟨i, rfl⟩) hfB
  have hchain := iteratedDerivationIdeal_eq_of_iteratedDerivationIdeal_zero_eq B δ₃ hθB _ _ hfB hf₁B eq0
  have hstab : iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f i)) (k₁ + 1) =
      iteratedDerivationIdeal B δ₃ (fun i => algebraMap K F (f i)) k₁ := by
    rw [hchain, hchain, ← eq2, ← eq2, hk]

  have hxB := Ideal.mem_map_of_mem ((IsScalarTower.toAlgHom k L F).toRingHom.restrict ch.A' B hφ) hx
  rw [eq1, hstab, ← eq1, KummerChart.derivativeIdeal, iteratedDerivationIdeal_eq_span_range_iterate ch.A' ch.δ hδ _ hfA k₁, Ideal.map_span, ← Set.range_comp,
    Ideal.mem_span_range_iff_exists_fun] at hxB
  obtain ⟨cB, hcB⟩ := hxB
  set gen := fun p : Fin (k₁ + 1) × Fin r =>
    (⟨(⇑ch.δ)^[p.1] (algebraMap K L (f p.2)), derivation_iterate_mem ch.A' ch.δ hδ p.1 (hfA p.2)⟩ : ch.A') with hgen
  have hF : ∑ p, (cB p : F) * algebraMap L F (gen p : L) = algebraMap L F (x : L) := by
    have := congrArg Subtype.val hcB
    push_cast at this
    exact this
  obtain ⟨z, hz, hzsum⟩ := exists_isIntegral_finrank_mul_eq_sum_of_map (O := R) (fun p => (gen p : L)) (x : L) (fun p => (cB p : F))
    (fun p => hBint _ (cB p).2) hF

  choose b hbA hbU hbint using fun p => exists_isUnitIn_mul_isIntegral_of_mem_spec hR (z p) (hz p)
  set β := ∏ p, b p with hβ
  have hβA : β ∈ ch.A := prod_mem fun p _ => hbA p
  refine ⟨(Module.finrank L F : K) * β, ch.A.mul_mem (natCast_mem _ _) hβA,
    isUnitIn_mul_of_isUnitIn (isUnitIn_natCast_of_ne_zero R Module.finrank_pos.ne') (isUnitIn_finsetProd_of_isUnitIn R _ _ fun p _ => hbU p), ?_⟩
  intro y hy
  have hmem : ∀ p, algebraMap K L β * z p ∈ ch.A' := fun p => by
    rw [hβ, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p), map_mul, mul_assoc]
    exact ch.A'.mul_mem (kummerChart_algebraMap_mem_integralClosure' ch (prod_mem fun q _ => hbA q)) ((kummerChart_mem_integralClosure_iff ch _).2 (hbint p))
  have hye : y = ∑ p, (⟨_, hmem p⟩ : ch.A') * gen p := by
    apply Subtype.ext
    rw [hy, map_mul, map_natCast, mul_comm (Module.finrank L F : L) _, mul_assoc, hzsum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [hye, KummerChart.derivativeIdeal, iteratedDerivationIdeal_eq_span_range_iterate ch.A' ch.δ hδ _ hfA k₁]
  exact Ideal.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩)

end

end Foliation.Curves.GlobalStep
