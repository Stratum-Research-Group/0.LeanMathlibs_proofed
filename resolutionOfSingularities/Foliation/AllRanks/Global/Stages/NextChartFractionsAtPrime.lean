import Foliation.AllRanks.Global.Stages.NextChartFractionsAtPrimeFrame

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages Pointwise

universe u

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem rootChart_fractionsOfIntegralClosure_at_prime (K : IntermediateField k E) (Yi : Model k K) (c : IdealSheaf k K) {N' : ℕ} (hN' : 0 < N')
    (A : Subalgebra k E) {g : E} (hg : g ∈ A) (hg0 : g ≠ 0) (jA J : Set E) (hjA : jA ⊆ A)
    (hJ : J = spanIn (awayE A g) jA) {φ s : E} (hφ : φ ∈ J) (hφ0 : φ ≠ 0)
    (B1 : Subalgebra k E) (hB1 : B1 = rootChart (awayE A g) J φ s)
    (hsep : ∀ (B : Subalgebra k E) (Q : Ideal B), Q.IsPrime → ∀ R ∈ Yi, ∀ R' ∈ Yi,
      LiesOverPoint K B Q R → LiesOverPoint K B Q R' → R = R')
    (hcov : ∀ Q : Ideal A, Q.IsPrime → ∃ R ∈ Yi, LiesOverPoint K A Q R)
    (hz : ∀ Q : Ideal A, Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K A Q R →
      ∃ N : Ideal (integralClosureIn K R (IntermediateField.adjoin k (A : Set E))), N.IsMaximal ∧
        locE A Q = locE (integralClosureIn K R (IntermediateField.adjoin k (A : Set E))) N)
    (hlic : ∀ Q : Ideal A, Q.IsPrime → ∀ R ∈ Yi, LiesOverPoint K A Q R →
      (∀ f ∈ c R, (f : E) ∈ integralClosureIdeal (locE A Q)
        (((Submodule.span (locE A Q) jA) ^ N' : Submodule (locE A Q) E) : Set E)) ∧
      (∀ F ∈ jA, F ^ N' ∈ integralClosureIdeal (locE A Q) ((fun f : K => (f : E)) '' c R)))
    (hKL : ∀ x : K, (x : E) ∈ IntermediateField.adjoin k (B1 : Set E))
    (Q1 : Ideal B1) (hQ1 : Q1.IsPrime) (R1 : Subalgebra k K) (hR1 : R1 ∈ normalizedBlowup Yi c)
    (hlo : LiesOverPoint K B1 Q1 R1) :
    ∀ x ∈ B1, ∃ t ∈ integralClosureIn K R1 (IntermediateField.adjoin k (B1 : Set E)),
      ∃ w ∈ integralClosureIn K R1 (IntermediateField.adjoin k (B1 : Set E)), w ≠ 0 ∧ w⁻¹ ∈ locE B1 Q1 ∧ x = t / w := by
  subst hB1
  have hAB : A ≤ awayE A g := subalgebra_le_awayE A g
  have hJBg : J ⊆ awayE A g := by rw [hJ]; exact spanIn_subset_of_subset (fun y hy => hAB (hjA hy))
  have hφBg : φ ∈ awayE A g := hJBg hφ
  have hBgB1 : awayE A g ≤ rootChart (awayE A g) J φ s := base_le_rootChart _ _ _ _
  have hJφ : ∀ x ∈ J, x / φ ∈ rootChart (awayE A g) J φ s := fun x hx =>
    div_mem_rootChart _ J φ s hJBg hφBg hx
  have hB1O : rootChart (awayE A g) J φ s ≤ locE (rootChart (awayE A g) J φ s) Q1 :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hB1L : ∀ y ∈ rootChart (awayE A g) J φ s,
      y ∈ IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E) :=
    fun y hy => IntermediateField.subset_adjoin k _ hy
  obtain ⟨hOice, hS1O, M, hMp, hnotM⟩ :=
    locE_integrallyClosed_and_integralClosure_le_of_dominates _ (isIntClosedInFracE_rootChart _ _ _ _) Q1 hQ1 (Statement.mapToExtension K R1) hlo
  have hR1S1 : Statement.mapToExtension K R1 ≤ (integralClosure (Statement.mapToExtension K R1) E).restrictScalars k ⊓
      (IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E)).toSubalgebra := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨isIntegral_subalgebra_of_mem ⟨x, hx, rfl⟩, hKL x⟩
  have hLocICE : ∀ y ∈ IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E),
      IsIntegral (locE _ M) y → y ∈ locE _ M := fun y hy hyi =>
    mem_locE_of_isIntegral_of_mem_field _ _ M hMp hnotM _ (Statement.mapToExtension K R1) hR1S1 rfl hy hyi
  have hLocInv : ∀ y ∈ locE _ M, y ≠ 0 → y⁻¹ ∈ locE (rootChart (awayE A g) J φ s) Q1 → y⁻¹ ∈ locE _ M :=
    fun y hy hy0 hyO => inv_mem_locE_of_mem_locE_of_inv_mem _ _ hS1O M hMp hnotM hy hy0 hyO

  have hAB1 : A ≤ rootChart (awayE A g) J φ s := hAB.trans hBgB1
  have hQ : (Q1.comap (Subalgebra.inclusion hAB1)).IsPrime := Ideal.IsPrime.comap _
  have hdomAQ := dominates_locE_comap hAB1 Q1 hQ1
  obtain ⟨R, hRY, hRlo⟩ := hcov _ hQ
  obtain ⟨R0, hR0Y, f, hf, hf0, A', hA'eq, hR1s, hR1R0⟩ := hR1
  have hR0eq : R = R0 :=
    hsep _ Q1 hQ1 R hRY R0 hR0Y (dominates_trans_subalgebraE hdomAQ hRlo) (dominates_trans_subalgebraE hlo (dominates_toE_of_dominates K hR1R0))
  subst hR0eq

  obtain ⟨N, -, hAQ⟩ := hz _ hQ R hRY hRlo
  have hRR1 : Statement.mapToExtension K R ≤ Statement.mapToExtension K R1 := (dominates_toE_of_dominates K hR1R0).1
  have hAL : IntermediateField.adjoin k (A : Set E) ≤
      IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E) :=
    IntermediateField.adjoin.mono k _ _ (fun y hy => hAB1 hy)
  have hAQLoc : locE A (Q1.comap (Subalgebra.inclusion hAB1)) ≤ locE _ M := by
    rw [hAQ]
    refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro y hy
      exact integralClosure_le_locE _ M ⟨isIntegral_mono_subalgebra hRR1 hy.1, hAL hy.2⟩
    · rintro _ ⟨n, hn, rfl⟩
      have hn0 : (n : E) ≠ 0 := by
        intro h; apply hn; rw [show n = 0 from Subtype.ext h]; exact N.zero_mem
      have hnO : (n : E)⁻¹ ∈ locE (rootChart (awayE A g) J φ s) Q1 := by
        apply hdomAQ.1
        rw [hAQ]
        exact Algebra.subset_adjoin (Or.inr ⟨n, hn, rfl⟩)
      exact inv_mem_locE_of_inv_mem _ _ M hnotM (w := ⟨n, isIntegral_mono_subalgebra hRR1 n.2.1, hAL n.2.2⟩) hn0 hnO
  have hALoc : A ≤ locE _ M := fun y hy => hAQLoc (Algebra.subset_adjoin (Or.inl hy))
  have hBgLoc : awayE A g ≤ locE _ M := by
    refine Algebra.adjoin_le (Set.union_subset (fun y hy => hALoc hy) ?_)
    rintro _ rfl
    exact hLocInv g (hALoc hg) hg0 (hB1O (hBgB1 (inv_mem_awayE_self A g)))

  have hfE0 : (f : E) ≠ 0 := (map_ne_zero K.val).2 hf0
  have hfL : (f : E) ∈ IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E) := hKL f
  have hA'R1 : A' ≤ R1 := by
    obtain ⟨p, -, hpe⟩ := hR1s
    rw [hpe]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hcf : ∀ z ∈ (fun f : K => (f : E)) '' c R, z / (f : E) ∈ locE _ M := by
    rintro _ ⟨z0, hz0, rfl⟩
    have h1 : z0 / f ∈ A' := by
      rw [hA'eq]; exact subalgebra_le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨z0, hz0, rfl⟩))
    have h2 : ((z0 / f : K) : E) ∈ locE _ M := integralClosure_le_locE _ M (hR1S1 (Subalgebra.mem_map.2 ⟨_, hA'R1 h1, rfl⟩))
    rwa [IntermediateField.coe_div] at h2
  have hL : ∀ y ∈ A, y ∈ IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E) :=
    fun y hy => hB1L _ (hAB1 hy)

  have hlicQ := hlic _ hQ R hRY hRlo
  have hF3 : ∀ F ∈ jA, F ^ N' / (f : E) ∈ locE _ M := by
    intro F hF
    have hint := isIntegral_div_of_mem_icl (L := locE _ M) hfE0 (hlicQ.2 F hF) (span_pow_div_pow_mem hAQLoc hcf)
    exact hLocICE _ (div_mem (pow_mem (hL F (hjA hF)) N') hfL) hint
  have hgen : ∀ p ∈ jA ^ N', p / (f : E) ∈ locE _ M := by
    intro p hp
    obtain ⟨hpA, hpL⟩ := setPow_pow_div_pow_mem hjA hF3 N' p hp
    have h1 : (p / (f : E)) ^ N' ∈ locE _ M := by rw [div_pow]; exact hpL
    exact hLocICE _ (div_mem (hL p hpA) hfL) (IsIntegral.of_pow hN' (isIntegral_subalgebra_of_mem h1))
  have hspan3 : ∀ w ∈ ((Submodule.span (awayE A g) jA) ^ N' : Submodule (awayE A g) E),
      w / (f : E) ∈ locE _ M := by
    intro w hw
    rw [Submodule.span_pow] at hw
    exact div_mem_of_mem_spanIn hBgLoc hw hgen

  have hAQO := hdomAQ.1
  have hjAφ : ∀ y ∈ jA, y / φ ∈ locE (rootChart (awayE A g) J φ s) Q1 := fun y hy =>
    hB1O (hJφ y (by rw [hJ]; exact subset_spanIn_self _ _ hy))
  have hgenO : ∀ y ∈ (((Submodule.span (locE A (Q1.comap (Subalgebra.inclusion hAB1))) jA) ^ N' :
      Submodule _ E) : Set E), y / φ ^ N' ∈ locE (rootChart (awayE A g) J φ s) Q1 :=
    fun y hy => span_pow_div_pow_mem hAQO hjAφ N' y hy
  have hφL : φ ∈ IntermediateField.adjoin k (rootChart (awayE A g) J φ s : Set E) := hB1L _ (hBgB1 hφBg)
  have hfφ : (f : E) / φ ^ N' ∈ locE (rootChart (awayE A g) J φ s) Q1 :=
    hOice _ (div_mem hfL (pow_mem hφL N'))
      (isIntegral_div_of_mem_icl (pow_ne_zero _ hφ0) (hlicQ.1 f hf) (span_pow_div_pow_mem hAQO hgenO))

  have hφspan : φ ∈ Submodule.span (awayE A g) jA := by rw [hJ] at hφ; exact hφ
  have hφf : φ ^ N' / (f : E) ∈ locE _ M := hspan3 _ (Submodule.pow_mem_pow _ hφspan N')
  have hφf0 : φ ^ N' / (f : E) ≠ 0 := div_ne_zero (pow_ne_zero _ hφ0) hfE0
  have hinvφ : (φ ^ N' / (f : E))⁻¹ ∈ locE _ M := hLocInv _ hφf hφf0 (by rw [inv_div]; exact hfφ)
  have hJloc : ∀ x ∈ J, x / φ ∈ locE _ M := by
    intro x hx
    rw [hJ] at hx
    refine div_mem_of_mem_spanIn hBgLoc hx (fun F hF => ?_)
    have h1 : (F / φ) ^ N' = F ^ N' / (f : E) * (φ ^ N' / (f : E))⁻¹ := by
      rw [div_pow, inv_div]; field_simp
    have h2 : (F / φ) ^ N' ∈ locE _ M := by rw [h1]; exact Subalgebra.mul_mem _ (hF3 F hF) hinvφ
    exact hLocICE _ (div_mem (hL F (hjA hF)) hφL) (IsIntegral.of_pow hN' (isIntegral_subalgebra_of_mem h2))

  have hle : Algebra.adjoin k ((awayE A g : Set E) ∪ (fun f => f / φ) '' J) ≤ locE _ M :=
    Algebra.adjoin_le (Set.union_subset (fun y hy => hBgLoc hy) (by rintro _ ⟨y, hy, rfl⟩; exact hJloc y hy))
  intro x hx
  have hxLoc : x ∈ locE _ M :=
    hLocICE x (hB1L x hx) (isIntegral_mono_subalgebra hle ((mem_rootChart_iff _ _ _ _ _).1 hx).1)
  obtain ⟨t, w, hwM, rfl⟩ := (mem_locE_iff_exists_div_of_not_mem _ M hMp x).1 hxLoc
  exact ⟨t, t.2, w, w.2, ((hnotM w).1 hwM).1, ((hnotM w).1 hwM).2, rfl⟩

end

end Foliation.AllRanks.Global.Stages

end
