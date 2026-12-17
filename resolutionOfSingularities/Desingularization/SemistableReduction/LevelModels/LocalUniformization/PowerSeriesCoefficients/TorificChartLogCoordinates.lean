import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizedBlowupCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_inv_mem {S : Subalgebra vk.integer K'} {u : K'} (hu : u ∈ S) (hu' : u⁻¹ ∈ S) (n : ℤ) : u ^ n ∈ S := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact S.pow_mem hu n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hu' _

theorem mem_radical_comap_of_map_mem_radical (i : K →ₐ[k] K') {R : Subalgebra vk.integer K'} {x y : K} (hy : y ≠ 0) (h : i x ∈ GlobalPrincipalization.radical R {i y}) :
    x ∈ GlobalPrincipalization.radical (R.comap (i.restrictScalars vk.integer)) {y} := by
  rw [mem_radical_singleton] at h ⊢
  obtain ⟨hx, n, r, hr, e⟩ := h
  have hiy : i y ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hy
  refine ⟨hx, n, x ^ n / y, ?_, by rw [div_mul_cancel₀ _ hy]⟩
  show i (x ^ n / y) ∈ R
  rw [map_div₀, map_pow, e, mul_div_cancel_right₀ _ hiy]; exact hr

theorem weight_zero_zero_eq_mul {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (z : ℤ) : wt ((0, 0, z) : ExponentLattice r c) = z * wt (0, 0, 1) := by
  have : ((0, 0, z) : ExponentLattice r c) = z • ((0, 0, 1) : ExponentLattice r c) := by ext <;> simp
  rw [this, map_zsmul, smul_eq_mul]

variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra vk.integer K'}

theorem term_one (D : HomogeneousLogCoordinates i μ M g R') (x : ExponentLattice D.r D.c) : term D.χ ((1 : k), x) = D.χ x := by
  show algebraMap k K' 1 * D.χ x = _
  rw [map_one, one_mul]

theorem hasLogCoordinates_comap_of_mem_spec_torificChart (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) (hMG : UnramifiedOverMonoidAlgebraIsGoodChart vk) (hGL : InvariantChartComapIsChart vk) (hTC : TorificMonoidFiniteAndSplitWithConstants vk) (hM : 0 < M)
    (htr : Transcendental i.fieldRange μ) (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (hgR : i g ∈ R') (hg0 : g ≠ 0)
    (hbd : ∃ ϖ' : k, ϖ' ≠ 0 ∧ vk ϖ' < 1 ∧ GlobalPrincipalization.radical R' {i g} = GlobalPrincipalization.radical R' {algebraMap k K' ϖ'}) (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra vk.integer K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : GlobalPrincipalization.IsAffineChart A₀)
    (hU₀ : IsUnramifiedOver (monomialSubalgebra vk χ₀ {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} D.W) A₀)
    (gl : Fin M → k × ExponentLattice D.r D.c) (hglp : ∀ l : Fin M, gl l ∈ extendedExponentMonoid D.vertexMonoid D.c ∧ D.wt (gl l).2 = (l : ℕ))
    (hconst : ∀ a : k, (a, (0 : ExponentLattice D.r D.c)) ∈ torificChartMonoid vk D.vertexMonoid D.wt gl → vk a ≤ 1)
    (hch : GlobalPrincipalization.IsAffineChart (adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl))) {R'' : Subalgebra vk.integer K'}
    (hR''A : R'' ∈ spec (adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl))) (hRR : R' ≤ R'') :
    HasLogCoordinates (principalIdeal g) (R''.comap (i.restrictScalars vk.integer)) := by
  have hμ : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have h0 := character_zero D
  have hm := character_add D
  set A' := adjoinImageAndCharacterTerms i A₀ D.χ (torificChartMonoid vk D.vertexMonoid D.wt gl) with hA'
  set Q₀ : Set (k × D.wt.ker) := {x | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ torificChartMonoid vk D.vertexMonoid D.wt gl} with hQ₀
  set A'₀ := adjoinImageAndCharacterTerms (AlgHom.id k K) A₀ χ₀ Q₀ with hA'₀
  have h1Q : ((1 : k), (0 : Fin D.r → ℤ)) ∈ D.vertexMonoid := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  have htm : ∀ x : k × D.wt.ker, i (term χ₀ x) = term D.χ (x.1, (x.2 : ExponentLattice D.r D.c)) := by
    intro x; unfold term; rw [map_mul, AlgHom.commutes, hχ₀]
  have hchar0 : IsIndependentCharacterSystem vk χ₀ D.W :=
    isIndependentCharacterSystem_of_injective_map i χ₀ D.χ D.wt.ker.subtype Subtype.val_injective hχ₀ D.W D.char
  obtain ⟨-, -, hrest⟩ := hTC D.r D.c M D.m D.t D.wt D.q D.m₁ D.vert hM D.hq D.hm.1 D.hm.2.1 D.hm.2.2
  obtain ⟨ϖ, hϖ0, hϖ1, -, hspl0⟩ := hrest gl hglp hconst
  have hFrac0 : IsFractionSubalgebra A'₀ := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA₀.2.1 x
    exact ⟨p, map_mem_adjoinImageAndCharacterTerms (AlgHom.id k K) χ₀ Q₀ hp, q, map_mem_adjoinImageAndCharacterTerms (AlgHom.id k K) χ₀ Q₀ hq, hq0, rfl⟩
  have hUnr0 : IsUnramifiedOver (monomialSubalgebra vk χ₀ Q₀ D.W) A'₀ :=
    isUnramifiedOver_adjoinImageAndCharacterTerms (AlgHom.id k K) χ₀ {x : k × D.wt.ker | (x.1, (x.2 : ExponentLattice D.r D.c)) ∈ extendedExponentMonoid D.vertexMonoid D.c} χ₀ Q₀ D.W A₀ hU₀
      (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_extendedExponentMonoid hx, rfl⟩)
  obtain ⟨hch0, hgood0⟩ := hMG χ₀ Q₀ (ϖ, 0) D.W A'₀ hchar0 hspl0 (adjoinImageAndCharacterTerms_fg hM1 (AlgHom.id k K) hchar0.1 hchar0.2.1 hA₀.1 hspl0)
    hFrac0 hUnr0
  set u := D.χ (0, 0, D.q) with hu
  obtain ⟨c', ec⟩ := D.hwt (0, 0, D.q)
  rw [weight_zero_zero_eq_mul, D.hq, zpow_natCast] at ec
  have hneg : -((0, 0, D.q) : ExponentLattice D.r D.c) = (0, 0, -D.q) := by ext <;> simp
  have huA : u ∈ A' := by
    rw [hu, ← term_one D]; exact term_mem_adjoinImageAndCharacterTerms i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedExponentMonoid (one_mem_extendedExponentMonoid_of_one_mem h1Q _))
  have huA' : u⁻¹ ∈ A' := by
    rw [hu, ← character_neg h0 hm, hneg, ← term_one D]; exact term_mem_adjoinImageAndCharacterTerms i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedExponentMonoid (one_mem_extendedExponentMonoid_of_one_mem h1Q _))
  have hu' : u = μ ^ M * i c' := by rw [hu, ec, mul_comm]
  have hinv : IsWeightInvariant i μ A' := by
    apply isWeightInvariant_adjoin_of_isWeightHomogeneous i μ hμ
    rintro _ (⟨b, -, rfl⟩ | ⟨x, -, rfl⟩)
    · exact ⟨0, b, by simp⟩
    · exact ⟨_, hasWeight_term D x⟩
  have hunit : IsUnitIn A' (μ ^ M * i c') := by
    rw [← hu']; exact ⟨huA, character_ne_zero D _, huA'⟩
  obtain ⟨-, -, hspec, hnorm⟩ := hGL K K' i μ A' M c' htr htop hM hch hinv hunit
  have hle1 : A' ≤ GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (A'₀ : Set K) ∪ {μ ^ M * i c', (μ ^ M * i c')⁻¹})) := by
    rw [← hu']
    apply Algebra.adjoin_le
    rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨b, map_mem_adjoinImageAndCharacterTerms (AlgHom.id k K) χ₀ Q₀ hb, rfl⟩))
    · set w := D.wt x.2
      have hy : (x.1 ^ M * 1, M • x.2 + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) ∈ torificChartMonoid vk D.vertexMonoid D.wt gl :=
        mul_add_mem_torificChartMonoid (pow_nsmul_mem_torificChartMonoid hx M) (mem_torificChartMonoid_of_mem_extendedExponentMonoid (one_mem_extendedExponentMonoid_of_one_mem h1Q _))
      have hyw : D.wt (M • x.2 + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) = 0 := by
        rw [map_add, map_nsmul, weight_zero_zero_eq_mul, neg_mul, mul_assoc, D.hq, nsmul_eq_mul]; ring
      let y : k × D.wt.ker := (x.1 ^ M * 1, ⟨_, hyw⟩)
      have hyA : term χ₀ y ∈ A'₀ := term_mem_adjoinImageAndCharacterTerms (AlgHom.id k K) A₀ χ₀ (show y ∈ Q₀ from hy)
      have e2 : ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) = (-w) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by ext <;> simp
      have e3 : term D.χ x ^ M = i (term χ₀ y) * u ^ w := by
        rw [htm]
        show (algebraMap k K' x.1 * D.χ x.2) ^ M =
          algebraMap k K' (x.1 ^ M * 1) * D.χ (M • x.2 + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) * u ^ w
        rw [hm, e2, character_zsmul h0 hm, character_nsmul h0 hm, ← hu, mul_one, map_pow, mul_pow, mul_assoc, mul_assoc,
          ← zpow_add₀ (character_ne_zero D _), neg_add_cancel, zpow_zero, mul_one]
      apply Algebra.subset_adjoin
      apply IsIntegral.of_pow hM
      rw [e3]
      apply isIntegral_of_mem
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hyA, rfl⟩)) (zpow_mem_of_inv_mem ?_ ?_ w)
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
      · exact Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))
  have hcomap : A'.comap (i.restrictScalars vk.integer) = A'₀ := by
    apply le_antisymm
    · intro x hx
      have : x ∈ (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (A'₀ : Set K) ∪
          {μ ^ M * i c', (μ ^ M * i c')⁻¹}))).comap (i.restrictScalars vk.integer) := hle1 hx
      rw [hnorm] at this
      exact normalization_le le_rfl hch0.2.2 this
    · apply Algebra.adjoin_le
      rintro _ (⟨b, hb, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact map_mem_adjoinImageAndCharacterTerms i D.χ _ hb
      · show i (term χ₀ x) ∈ A'
        rw [htm]; exact term_mem_adjoinImageAndCharacterTerms i A₀ D.χ hx
  have hspec0 : R''.comap (i.restrictScalars vk.integer) ∈ spec A'₀ := hcomap ▸ hspec R'' hR''A
  refine hgood0 _ hspec0 (principalIdeal g) ?_
  show GlobalPrincipalization.radical _ (span _ {g}) = _
  rw [radical_span]
  have hc0 : term χ₀ (ϖ, 0) = algebraMap k K ϖ := by
    show algebraMap k K ϖ * χ₀ 0 = _
    rw [hchar0.1, mul_one]
  rw [hc0]
  obtain ⟨ϖ', hϖ'0, hϖ'1, hbd⟩ := hbd
  apply radical_singleton_eq_of_mem
  · refine mem_radical_comap_of_map_mem_radical i ((map_ne_zero _).2 hϖ0) ?_
    rw [AlgHom.commutes]
    have : i g ∈ GlobalPrincipalization.radical R' {i g} := mem_radical_singleton_self hgR
    rw [hbd] at this
    exact mem_radical_singleton_trans (radical_mono hRR this) (algebraMap_mem_radical_of_valuation_lt_one R'' hϖ'1 hϖ0)
  · refine mem_radical_comap_of_map_mem_radical i hg0 ?_
    rw [AlgHom.commutes]
    have : algebraMap k K' ϖ' ∈ GlobalPrincipalization.radical R' {algebraMap k K' ϖ'} :=
      mem_radical_singleton_self (R'.algebraMap_mem (⟨ϖ', hϖ'1.le⟩ : vk.integer))
    rw [← hbd] at this
    exact mem_radical_singleton_trans (algebraMap_mem_radical_of_valuation_lt_one R'' hϖ1 hϖ'0) (radical_mono hRR this)

theorem isUnitIn_of_mem_radical {R : Subalgebra vk.integer K'} {x y : K'} (hx : IsUnitIn R x) (h : x ∈ GlobalPrincipalization.radical R {y}) (hy : y ∈ R) : IsUnitIn R y := by
  obtain ⟨-, n, r, hr, e⟩ := mem_radical_singleton.1 h
  have hxn : x ^ n ≠ 0 := pow_ne_zero n hx.2.1
  have hy0 : y ≠ 0 := fun h0 => hxn (by rw [e, h0, mul_zero])
  have hr0 : r ≠ 0 := fun h0 => hxn (by rw [e, h0, zero_mul])
  refine ⟨hy, hy0, ?_⟩
  have e2 : y⁻¹ = r * (x⁻¹) ^ n := by
    rw [inv_pow, e, mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0, one_mul]
  rw [e2]
  exact R.mul_mem hr (R.pow_mem hx.2.2 n)

theorem eq_of_mem_normalizedBlowup_of_isUnitIn (hB : SpecLocalizationProperties vk) {E R'' : Subalgebra vk.integer K'} (hE : GlobalPrincipalization.IsAffineChart E) (hR' : R' ∈ spec E) (hμ : IsUnitIn R' μ)
    (hR'' : R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M)) : R'' = R' := by
  obtain ⟨R₀, hR₀, j, hjJ, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  subst hR₀
  have hpt := hB.pt ⟨E, hE, hR'⟩
  have hL : IsLocalSubalgebra R'' := (hB.spec_iff.1 hRN).1
  have hNR : N ≤ R'' := le_of_mem_spec hRN
  have hXN : Algebra.adjoin vk.integer ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ N := hN ▸ le_normalization _
  have hw : ∀ l : ℕ, ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.weightIdeal i μ l R₀, f ∈ R₀ := by
    intro l f hf
    have := div_mem_of_mem_span (le_refl R₀) (c := 1) (fun s hs => by rw [div_one]; exact hs.1) f hf
    rwa [div_one] at this
  have hT : ∀ f ∈ torificIdeal i μ M R₀, f ∈ R₀ := by
    intro f hf
    have := div_mem_of_mem_span (le_refl R₀) (c := 1) (fun s hs => by
      obtain ⟨a, ha, rfl⟩ := hs
      rw [div_one]; exact Subalgebra.prod_mem _ fun l _ => hw _ _ (ha l)) f hf
    rwa [div_one] at this
  have hPT : ∏ l : Fin M, μ ^ (l : ℕ) ∈ torificIdeal i μ M R₀ :=
    Submodule.subset_span ⟨fun l => μ ^ (l : ℕ), fun l => Submodule.subset_span ⟨R₀.pow_mem hμ.1 _, 1, by simp⟩, rfl⟩
  have hP0 : ∏ l : Fin M, μ ^ (l : ℕ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ hμ.2.1
  have hPi : (∏ l : Fin M, μ ^ (l : ℕ))⁻¹ ∈ R₀ := by
    rw [← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun l _ => by rw [← inv_pow]; exact R₀.pow_mem hμ.2.2 _
  have hjinv : j⁻¹ ∈ R'' := by
    have h1 : (∏ l : Fin M, μ ^ (l : ℕ)) / j ∈ R'' := hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨_, hPT, rfl⟩)))
    have e : j⁻¹ = (∏ l : Fin M, μ ^ (l : ℕ))⁻¹ * ((∏ l : Fin M, μ ^ (l : ℕ)) / j) := by
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hP0, one_mul]
    rw [e]; exact R''.mul_mem (hdom.1 hPi) h1
  have hjU : IsUnitIn R₀ j := isUnitIn_of_dominates hdom (hT j hjJ) ⟨hdom.1 (hT j hjJ), hj0, hjinv⟩
  have hX : Algebra.adjoin vk.integer ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ R₀ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨f, hf, rfl⟩)
    · exact hx
    · show f / j ∈ R₀
      rw [div_eq_mul_inv]; exact R₀.mul_mem (hT f hf) hjU.2.2
  have hN0 : N ≤ R₀ := hN ▸ normalization_le hX hpt.2.1
  have hR''0 : R'' ∈ spec R₀ := hB.mid hRN hN0 hdom.1
  exact (hB.centre hL hdom.1).unique ⟨hR''0, le_rfl, subset_rfl⟩ ⟨hB.self hpt.1, hdom⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
