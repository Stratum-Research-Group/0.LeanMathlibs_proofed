import Desingularization.SemistableReduction.SeriesFamilies.NormalizedBlowupChart
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_inv_mem {S : Subalgebra k K'} {u : K'} (hu : u ∈ S) (hu' : u⁻¹ ∈ S) (n : ℤ) : u ^ n ∈ S := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact S.pow_mem hu n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hu' _

theorem mem_radical_comap (i : K →ₐ[k] K') {R : Subalgebra k K'} {x y : K} (hy : y ≠ 0) (h : i x ∈ Desingularization.LogRegularModels.radical R {i y}) :
    x ∈ Desingularization.LogRegularModels.radical (R.comap i) {y} := by
  rw [mem_radical_singleton] at h ⊢
  obtain ⟨hx, n, r, hr, e⟩ := h
  have hiy : i y ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hy
  refine ⟨hx, n, x ^ n / y, ?_, by rw [div_mul_cancel₀ _ hy]⟩
  show i (x ^ n / y) ∈ R
  rw [map_div₀, map_pow, e, mul_div_cancel_right₀ _ hiy]; exact hr

theorem weight_mk_zero_zero {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (z : ℤ) : wt ((0, 0, z) : ExponentLattice r c) = z * wt (0, 0, 1) := by
  have : ((0, 0, z) : ExponentLattice r c) = z • ((0, 0, 1) : ExponentLattice r c) := by ext <;> simp
  rw [this, map_zsmul, smul_eq_mul]

variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem isLogRegular_comap_of_mem_spec_torificChart (hMG : UnramifiedOverMonoidAlgebraGood k) (hGL : MuInvariantChartDescends k) (hTC : TorificationLatticeSplits) (hM : 0 < M)
    (htr : Transcendental i.fieldRange μ) (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (hgR : i g ∈ R') (hg0 : g ≠ 0) (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hU₀ : IsFormallyUnramifiedInclusion (monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c} D.W) A₀)
    (gl : Fin M → ExponentLattice D.r D.c) (hglp : ∀ l : Fin M, gl l ∈ augmentedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ))
    (hch : Desingularization.LogRegularModels.IsAffineChart (adjoinMapCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) {R'' : Subalgebra k K'}
    (hR''A : R'' ∈ Desingularization.LogRegularModels.spec (adjoinMapCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) (hRR : R' ≤ R'') :
    Desingularization.LogRegularModels.IsLogRegular (principalIdeal g) (R''.comap i) := by
  have hμ : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have h0 := character_zero D
  have hm := character_add D
  set A' := adjoinMapCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl) with hA'
  set Q₀ : Set D.wt.ker := {x | (x : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl} with hQ₀
  set A'₀ := adjoinMapCharacters (AlgHom.id k K) A₀ χ₀ Q₀ with hA'₀
  set w₀ := D.wt (D.a₀, 0, 0) with hw₀
  set aL : ExponentLattice D.r D.c := (M • D.a₀, 0, -(D.q * w₀)) with haL
  have hkey : aL = M • ((D.a₀, 0, 0) : ExponentLattice D.r D.c) + (-w₀) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by
    rw [haL]; ext <;> simp [mul_comm]
  have haw : D.wt aL = 0 := by
    rw [hkey, map_add, map_nsmul, map_zsmul, weight_mk_zero_zero, D.hq, ← hw₀, smul_eq_mul, nsmul_eq_mul]; ring
  let a : D.wt.ker := ⟨aL, haw⟩
  have hchar0 : IsCharacterSystem k χ₀ D.W :=
    isCharacterSystem_of_injective i χ₀ D.χ D.wt.ker.subtype Subtype.val_injective hχ₀ D.W D.char
  obtain ⟨-, -, hrest⟩ := hTC D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hM D.hq
    D.hm.1 D.hm.2.1 D.hm.2.2
  have hspl0 : IsSplitWithOrderUnit Q₀ a := (hrest gl hglp).2 a rfl
  have hFrac0 : SpansFractionField A'₀ := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA₀.2.1 x
    exact ⟨p, map_mem_adjoinMapCharacters (AlgHom.id k K) χ₀ Q₀ hp, q, map_mem_adjoinMapCharacters (AlgHom.id k K) χ₀ Q₀ hq, hq0, rfl⟩
  have hUnr0 : IsFormallyUnramifiedInclusion (monoidSubalgebra k χ₀ Q₀ D.W) A'₀ :=
    isFormallyUnramifiedInclusion_adjoinMapCharacters (AlgHom.id k K) χ₀ {x | (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c} χ₀ Q₀ D.W A₀ hU₀
      (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_augmentedMonoid hx, rfl⟩)
  obtain ⟨hch0, hgood0⟩ := hMG χ₀ Q₀ a D.W A'₀ hchar0 hspl0 (adjoinMapCharacters_fg (AlgHom.id k K) hchar0.1 hchar0.2.1 hA₀.1 hspl0)
    hFrac0 hUnr0
  set u := D.χ (0, 0, D.q) with hu
  obtain ⟨c', ec⟩ := D.hwt (0, 0, D.q)
  rw [weight_mk_zero_zero, D.hq, zpow_natCast] at ec
  have hneg : -((0, 0, D.q) : ExponentLattice D.r D.c) = (0, 0, -D.q) := by ext <;> simp
  have huA : u ∈ A' := character_mem_adjoinMapCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_augmentedMonoid (mk_zero_zero_mem_augmentedMonoid _ _))
  have huA' : u⁻¹ ∈ A' := by
    rw [hu, ← chi_neg h0 hm, hneg]; exact character_mem_adjoinMapCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_augmentedMonoid (mk_zero_zero_mem_augmentedMonoid _ _))
  have hu' : u = μ ^ M * i c' := by rw [hu, ec, mul_comm]
  have hinv : IsMuInvariant i μ A' := by
    apply isMuInvariant_adjoin i μ hμ
    rintro _ (⟨b, -, rfl⟩ | ⟨x, -, rfl⟩)
    · exact ⟨0, b, by simp⟩
    · exact ⟨_, D.hwt x⟩
  have hunit : Desingularization.LogRegularModels.IsUnitIn A' (μ ^ M * i c') := by
    rw [← hu']; exact ⟨huA, character_ne_zero D _, huA'⟩
  obtain ⟨-, -, hspec, hnorm⟩ := hGL K K' i μ A' M c' htr htop hM hch hinv hunit
  have hle1 : A' ≤ Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (A'₀ : Set K) ∪ {μ ^ M * i c', (μ ^ M * i c')⁻¹})) := by
    rw [← hu']
    apply Algebra.adjoin_le
    rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨b, map_mem_adjoinMapCharacters (AlgHom.id k K) χ₀ Q₀ hb, rfl⟩))
    · set w := D.wt x
      have hy : M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl :=
        add_mem_torificChartMonoid (nsmul_mem_torificChartMonoid hx M) (mem_torificChartMonoid_of_mem_augmentedMonoid (mk_zero_zero_mem_augmentedMonoid _ _))
      have hyw : D.wt (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) = 0 := by
        rw [map_add, map_nsmul, weight_mk_zero_zero, neg_mul, mul_assoc, D.hq, nsmul_eq_mul]; ring
      let y : D.wt.ker := ⟨_, hyw⟩
      have hyA : χ₀ y ∈ A'₀ := character_mem_adjoinMapCharacters (AlgHom.id k K) A₀ χ₀ (show y ∈ Q₀ from hy)
      have e2 : ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) = (-w) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by ext <;> simp
      have e3 : D.χ x ^ M = i (χ₀ y) * u ^ w := by
        rw [hχ₀]
        show D.χ x ^ M = D.χ (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) * u ^ w
        rw [hm, e2, chi_zsmul h0 hm, chi_nsmul h0 hm, ← hu, mul_assoc, ← zpow_add₀ (character_ne_zero D _), neg_add_cancel,
          zpow_zero, mul_one]
      apply Algebra.subset_adjoin
      apply IsIntegral.of_pow hM
      rw [e3]
      apply isIntegral_of_mem
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hyA, rfl⟩)) (zpow_mem_of_inv_mem ?_ ?_ w)
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))
  have hcomap : A'.comap i = A'₀ := by
    apply le_antisymm
    · intro x hx
      have : x ∈ (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (A'₀ : Set K) ∪
          {μ ^ M * i c', (μ ^ M * i c')⁻¹}))).comap i := hle1 hx
      rw [hnorm] at this
      exact normalization_le le_rfl hch0.2.2 this
    · apply Algebra.adjoin_le
      rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact map_mem_adjoinMapCharacters i D.χ _ hb
      · show i (χ₀ x) ∈ A'
        rw [hχ₀]; exact character_mem_adjoinMapCharacters i A₀ D.χ hx
  have hspec0 : R''.comap i ∈ Desingularization.LogRegularModels.spec A'₀ := hcomap ▸ hspec R'' hR''A
  refine hgood0 _ hspec0 (principalIdeal g) ?_
  show Desingularization.LogRegularModels.radical _ (Desingularization.LogRegularModels.spanIn _ {g}) = _
  rw [radical_spanIn]
  have hu2 : ∀ n : ℤ, u ^ n ∈ R'' := zpow_mem_of_inv_mem (hRR (D.mem _ (mk_zero_zero_mem_augmentedMonoid _ _)))
    (by rw [hu, ← chi_neg h0 hm, hneg]; exact hRR (D.mem _ (mk_zero_zero_mem_augmentedMonoid _ _)))
  have ha₀ : ((D.a₀, 0, 0) : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c := ⟨D.a0_mem, fun _ => le_rfl⟩
  have hchiA : i (χ₀ a) = D.χ (D.a₀, 0, 0) ^ M * u ^ (-w₀) := by
    rw [hχ₀]; show D.χ aL = _
    rw [hkey, hm, chi_nsmul h0 hm, chi_zsmul h0 hm]
  have hig : i g ∈ Desingularization.LogRegularModels.radical R'' {D.χ (D.a₀, 0, 0)} := by
    have : i g ∈ Desingularization.LogRegularModels.radical R' {i g} := mem_radical_singleton_self hgR
    rw [D.bdry] at this
    exact mem_radical_of_le hRR this
  have hc0 : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R'' {i g} := by
    have : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R' {D.χ (D.a₀, 0, 0)} := mem_radical_singleton_self (D.mem _ ha₀)
    rw [← D.bdry] at this
    exact mem_radical_of_le hRR this
  have hcR : D.χ (D.a₀, 0, 0) ∈ R'' := hRR (D.mem _ ha₀)
  have h1 : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R'' {i (χ₀ a)} := by
    rw [mem_radical_singleton]
    refine ⟨hcR, M, u ^ w₀, hu2 _, ?_⟩
    rw [hchiA, ← mul_assoc, mul_comm (u ^ w₀), mul_assoc, ← zpow_add₀ (character_ne_zero D _), add_neg_cancel, zpow_zero,
      mul_one]
  have h2 : i (χ₀ a) ∈ Desingularization.LogRegularModels.radical R'' {D.χ (D.a₀, 0, 0)} := by
    rw [mem_radical_singleton]
    obtain ⟨M', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    have hr : D.χ (D.a₀, 0, 0) ^ M' * u ^ (-w₀) ∈ R'' := R''.mul_mem (R''.pow_mem hcR _) (hu2 _)
    refine ⟨by rw [hchiA]; exact R''.mul_mem (R''.pow_mem hcR _) (hu2 _), 1, _, hr, ?_⟩
    rw [pow_one, hchiA, pow_succ]; ring
  apply radical_singleton_eq_of_mem
  · exact mem_radical_comap i (chi_ne_zero hchar0.1 hchar0.2.1 a) (mem_radical_singleton_trans hig h1)
  · exact mem_radical_comap i hg0 (mem_radical_singleton_trans h2 hc0)

end
end Desingularization.SemistableReduction.BallFamilies.TorificationBlowupPreservesGood
