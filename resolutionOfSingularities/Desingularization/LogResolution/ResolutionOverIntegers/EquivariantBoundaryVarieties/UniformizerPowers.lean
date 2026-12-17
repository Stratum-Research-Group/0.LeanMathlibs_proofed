import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralSpans
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite

theorem exists_eq_div_uniformizer_pow {k K : Type*} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k]
    [Field K] [Algebra k K] [FaithfulSMul k K] {ϖ : k} (hϖ : Irreducible ϖ) (f : FractionRing k) :
    let _ : Algebra (FractionRing k) K := FractionRing.liftAlgebra k K
    ∃ n : ℕ, ∃ c : k, algebraMap k K c = (algebraMap k K ϖ) ^ n * algebraMap (FractionRing k) K f := by
  intro _
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors k) f
  have hb0 : (b : k) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0 hϖ
  refine ⟨n, a * ↑u⁻¹, ?_⟩
  have hbK : algebraMap k K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k K)).2 hb0
  dsimp only
  rw [IsFractionRing.mk'_eq_div, map_div₀, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply, eq_comm, mul_div_assoc', div_eq_iff hbK, hu]
  simp only [map_mul, map_pow]
  have : algebraMap k K (↑u⁻¹ : k) * algebraMap k K (u : k) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination (-(algebraMap k K a * algebraMap k K ϖ ^ n)) * this

theorem exists_finset_uniformizer_pow_mul_mem_span {k K : Type*} [CommRing k] [IsDomain k] [IsDiscreteValuationRing k] [CharZero k]
    [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K} (hA : A.FG)
    (hF : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) {ϖ : k} (hϖ : Irreducible ϖ) :
    ∃ T : Finset K, (∀ t ∈ T, IsIntegral A t) ∧
      ∀ x : K, IsIntegral A x → ∃ m : ℕ, (algebraMap k K ϖ) ^ m * x ∈ Submodule.span A (T : Set K) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  set π := algebraMap k K ϖ with hπ
  have hπA : π ∈ A := A.algebraMap_mem ϖ
  obtain ⟨T0, hT0⟩ := hA
  let F := FractionRing k
  let _ : Algebra F K := FractionRing.liftAlgebra k K
  let AF : Subalgebra F K := Algebra.adjoin F (T0 : Set K)
  have hAAF : (A : Set K) ⊆ AF := by
    intro a ha
    have hle : A ≤ AF.restrictScalars k := by
      rw [← hT0, Algebra.adjoin_le_iff]
      intro z hz
      exact (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
    exact hle ha
  have hden : ∀ c ∈ AF, ∃ m : ℕ, π ^ m * c ∈ A := by
    intro c hc
    induction hc using Algebra.adjoin_induction with
    | mem z hz =>
      refine ⟨0, ?_⟩
      rw [pow_zero, one_mul, ← hT0]
      exact Algebra.subset_adjoin hz
    | algebraMap f =>
      obtain ⟨n, c, hc⟩ := exists_eq_div_uniformizer_pow (K := K) hϖ f
      exact ⟨n, hc ▸ A.algebraMap_mem c⟩
    | add x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx; obtain ⟨m', hm'⟩ := hy
      refine ⟨m + m', ?_⟩
      have : π ^ (m + m') * (x + y) = π ^ m' * (π ^ m * x) + π ^ m * (π ^ m' * y) := by ring
      rw [this]
      exact A.add_mem (A.mul_mem (A.pow_mem hπA _) hm) (A.mul_mem (A.pow_mem hπA _) hm')
    | mul x y _ _ hx hy =>
      obtain ⟨m, hm⟩ := hx; obtain ⟨m', hm'⟩ := hy
      refine ⟨m + m', ?_⟩
      have : π ^ (m + m') * (x * y) = (π ^ m * x) * (π ^ m' * y) := by ring
      rw [this]; exact A.mul_mem hm hm'
  have : Algebra.FiniteType F AF := (Subalgebra.fg_iff_finiteType AF).1 ⟨T0, rfl⟩
  obtain ⟨s, g, ginj, gfin⟩ := exists_finite_inj_algHom_of_fg F AF
  let P := MvPolynomial (Fin s) F
  let ι : P →ₐ[F] K := AF.val.comp g
  let _ : Algebra P K := ι.toRingHom.toAlgebra
  let _ : Algebra P AF := g.toRingHom.toAlgebra
  have : IsScalarTower P AF K := IsScalarTower.of_algebraMap_eq fun p => rfl
  have : Module.Finite P AF := gfin
  have : Algebra.IsIntegral P AF := inferInstance
  have : FaithfulSMul P K :=
    (faithfulSMul_iff_algebraMap_injective _ K).2 (Subtype.val_injective.comp ginj)
  have hPAF : ∀ x : K, IsIntegral AF x → IsIntegral P x := fun x h => isIntegral_trans x h
  have hTAF : ∀ z ∈ T0, z ∈ AF := fun z hz => Algebra.subset_adjoin hz
  have hZ : ∀ z ∈ T0, IsIntegral P z := fun z hz =>
    hPAF z (isIntegral_algebraMap (R := AF) (x := (⟨z, hTAF z hz⟩ : AF)))
  have hkP : ∀ c : k, algebraMap k K c = algebraMap P K (MvPolynomial.C (algebraMap k F c)) := by
    intro c
    show _ = AF.val (g (algebraMap F P (algebraMap k F c)))
    rw [g.commutes]
    exact IsScalarTower.algebraMap_apply k F K c
  have hAP : (A : Set K) ⊆ Algebra.adjoin P (T0 : Set K) := by
    intro a ha
    rw [← hT0] at ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz => exact Algebra.subset_adjoin hz
    | algebraMap c => rw [hkP]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy
  have hfr : ∀ x : K, ∃ a ∈ Algebra.adjoin P (T0 : Set K), ∃ b ∈ Algebra.adjoin P (T0 : Set K),
      x = a / b := by
    intro x
    obtain ⟨a, ha, b, hb, -, rfl⟩ := hF x
    exact ⟨a, hAP ha, b, hAP hb, rfl⟩
  obtain ⟨G, hGi, hG⟩ := exists_finset_integral_span_of_charZero T0 hZ hfr
  have hπi : IsIntegral A π := isIntegral_algebraMap (R := A) (x := (⟨π, hπA⟩ : A))
  have hGA : ∀ y ∈ G, ∃ M : ℕ, IsIntegral A (π ^ M * y) := by
    intro y hy
    refine exists_isIntegral_pow_mul_of_isIntegral (R := A) AF hπi (fun c hc => ?_) ((hGi y hy).tower_top (A := AF))
    obtain ⟨m, hm⟩ := hden c hc
    exact ⟨m, isIntegral_algebraMap (R := A) (x := (⟨_, hm⟩ : A))⟩
  choose! Mg hMg using hGA
  refine ⟨G.image (fun y => π ^ Mg y * y), fun t ht => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ht
    exact hMg y hy
  set W := Submodule.span A (↑(G.image (fun y => π ^ Mg y * y)) : Set K)
  have hsm : ∀ (a : A) (w : K), w ∈ W → (a : K) * w ∈ W := fun a w hw => W.smul_mem a hw
  have hxP : IsIntegral P x := hPAF x (isIntegral_of_coe_subset hAAF hx)
  have key : ∀ z ∈ Submodule.span P (G : Set K), ∃ m : ℕ, π ^ m * z ∈ W := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      exact ⟨Mg y, Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨y, hy, rfl⟩)⟩
    | zero => exact ⟨0, by rw [mul_zero]; exact W.zero_mem⟩
    | add z z' _ _ h h' =>
      obtain ⟨m, hm⟩ := h; obtain ⟨m', hm'⟩ := h'
      refine ⟨m + m', ?_⟩
      have : π ^ (m + m') * (z + z') = π ^ m' * (π ^ m * z) + π ^ m * (π ^ m' * z') := by ring
      rw [this]
      exact W.add_mem (hsm (⟨π, hπA⟩ ^ m') _ hm) (hsm (⟨π, hπA⟩ ^ m) _ hm')
    | smul c z _ h =>
      obtain ⟨m, hm⟩ := h
      obtain ⟨m0, hm0⟩ := hden (g c) (g c).2
      refine ⟨m0 + m, ?_⟩
      have : π ^ (m0 + m) * (c • z) = (π ^ m0 * (g c : K)) * (π ^ m * z) := by
        rw [Algebra.smul_def]
        show _ * (AF.val (g c) * z) = _
        simp only [Subalgebra.coe_val]
        ring
      rw [this]
      exact hsm ⟨_, hm0⟩ _ hm
  exact key x (hG x hxP)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite
