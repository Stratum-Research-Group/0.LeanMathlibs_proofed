import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.TorificChartLogRegular
import Desingularization.LogResolution.TorusFamilies.TorificationLatticeSplitting
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem isLogRegularFFinite_comap_of_torificChart (hMG : SplitMonoidChartGood k) (hGL : GradedLocalChart k) (hTC : TorificationLatticeSplitting) (hM : 0 < M)
    (htr : Transcendental i.fieldRange μ) (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (hgR : i g ∈ R') (hg0 : g ≠ 0) (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hPM₀ : monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W ≤ A₀)
    (hU₀ : IsGeneratedOverPthPowers (χ₀ '' {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A₀)
    (gl : Fin M → ExponentLattice D.r D.c) (hglp : ∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ))
    (hch : Desingularization.LogRegularModels.IsAffineChart (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) {R'' : Subalgebra k K'}
    (hR''A : R'' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl))) (hRR : R' ≤ R'') :
    IsLogRegularFFinite (principalIdeal g) (R''.comap i) := by
  have hμ : μ ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  have h0 := character_zero D
  have hm := character_add D
  set A' := adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl) with hA'
  set Q₀ : Set D.wt.ker := {x | (x : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl} with hQ₀
  set A'₀ := adjoinCharacters (AlgHom.id k K) A₀ χ₀ Q₀ with hA'₀
  set w₀ := D.wt (D.a₀, 0, 0) with hw₀
  set aL : ExponentLattice D.r D.c := (M • D.a₀, 0, -(D.q * w₀)) with haL
  have hkey : aL = M • ((D.a₀, 0, 0) : ExponentLattice D.r D.c) + (-w₀) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by
    rw [haL]; ext <;> simp [mul_comm]
  have haw : D.wt aL = 0 := by
    rw [hkey, map_add, map_nsmul, map_zsmul, apply_zero_zero_eq_mul_apply_zero_zero_one, D.hq, ← hw₀, smul_eq_mul, nsmul_eq_mul]; ring
  let a : D.wt.ker := ⟨aL, haw⟩
  have hchar0 : IsCharacter k χ₀ D.W := isCharacter_of_isCharacter_map i χ₀ D.χ D.wt.ker.subtype hχ₀ D.W D.char
  obtain ⟨-, -, hrest⟩ := hTC D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hM D.hq
    D.hm.1 D.hm.2.1 D.hm.2.2
  have hspl0 : IsSplitWithOrderUnit Q₀ a := (hrest gl hglp).2 a rfl
  have hFrac0 : GeneratesField A'₀ := by
    intro x
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA₀.2.1 x
    exact ⟨p, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hp, q, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hq, hq0, rfl⟩
  have hPM0 : monoidSubalgebra k χ₀ Q₀ D.W ≤ A'₀ :=
    monoidSubalgebra_le_adjoinCharacters (AlgHom.id k K) χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} χ₀ Q₀ D.W A₀ hPM₀
  have hUnr0 : IsGeneratedOverPthPowers (χ₀ '' Q₀ ∪ Set.range D.W) A'₀ :=
    isGeneratedOverPthPowers_adjoinCharacters (AlgHom.id k K) χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} χ₀ Q₀ D.W A₀ rfl hU₀
      (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_extendedMonoid hx, rfl⟩)
  have hdim0 : HasPDegree (ringExpChar K) K (@Module.finrank ℤ D.wt.ker _ _ (AddCommGroup.toIntModule _) + D.d) := by
    rw [finrank_ker_of_apply_eq_one D.wt D.m₁ D.hm.2.2]; exact D.dim
  obtain ⟨hch0, hgood0⟩ := hMG χ₀ Q₀ a D.W A'₀ hchar0 hspl0 (adjoinCharacters_fg (AlgHom.id k K) hchar0.1 hchar0.2 hA₀.1 hspl0)
    hFrac0 ⟨hPM0, hUnr0, hdim0⟩
  set u := D.χ (0, 0, D.q) with hu
  obtain ⟨c', ec⟩ := D.hwt (0, 0, D.q)
  rw [apply_zero_zero_eq_mul_apply_zero_zero_one, D.hq, zpow_natCast] at ec
  have hneg : -((0, 0, D.q) : ExponentLattice D.r D.c) = (0, 0, -D.q) := by ext <;> simp
  have huA : u ∈ A' := character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
  have huA' : u⁻¹ ∈ A' := by
    rw [hu, ← character_neg h0 hm, hneg]; exact character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
  have hu' : u = μ ^ M * i c' := by rw [hu, ec, mul_comm]
  have hinv : IsPowerInvariant i μ A' := by
    apply isPowerInvariant_adjoin i μ hμ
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
    · exact le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨b, map_mem_adjoinCharacters (AlgHom.id k K) χ₀ Q₀ hb, rfl⟩))
    · set w := D.wt x
      have hy : M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) ∈ torificChartMonoid D.Q D.wt gl :=
        add_mem_torificChartMonoid (nsmul_mem_torificChartMonoid hx M) (mem_torificChartMonoid_of_mem_extendedMonoid (mk_zero_zero_mem_extendedMonoid _ _))
      have hyw : D.wt (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) = 0 := by
        rw [map_add, map_nsmul, apply_zero_zero_eq_mul_apply_zero_zero_one, neg_mul, mul_assoc, D.hq, nsmul_eq_mul]; ring
      let y : D.wt.ker := ⟨_, hyw⟩
      have hyA : χ₀ y ∈ A'₀ := character_mem_adjoinCharacters (AlgHom.id k K) A₀ χ₀ (show y ∈ Q₀ from hy)
      have e2 : ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c) = (-w) • ((0, 0, D.q) : ExponentLattice D.r D.c) := by ext <;> simp
      have e3 : D.χ x ^ M = i (χ₀ y) * u ^ w := by
        rw [hχ₀]
        show D.χ x ^ M = D.χ (M • x + ((0, 0, -(w * D.q)) : ExponentLattice D.r D.c)) * u ^ w
        rw [hm, e2, character_zsmul h0 hm, character_nsmul h0 hm, ← hu, mul_assoc, ← zpow_add₀ (character_ne_zero D _), neg_add_cancel,
          zpow_zero, mul_one]
      apply Algebra.subset_adjoin
      apply IsIntegral.of_pow hM
      rw [e3]
      apply isIntegral_of_mem
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨_, hyA, rfl⟩)) (zpow_mem_of_mem_of_inv_mem ?_ ?_ w)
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
      · exact map_mem_adjoinCharacters i D.χ _ hb
      · show i (χ₀ x) ∈ A'
        rw [hχ₀]; exact character_mem_adjoinCharacters i A₀ D.χ hx
  have hspec0 : R''.comap i ∈ Desingularization.LogRegularModels.spec A'₀ := hcomap ▸ hspec R'' hR''A
  refine hgood0 _ hspec0 (principalIdeal g) ?_
  show Desingularization.LogRegularModels.radical _ (Desingularization.LogRegularModels.spanIn _ {g}) = _
  rw [radical_spanIn]
  have hu2 : ∀ n : ℤ, u ^ n ∈ R'' := zpow_mem_of_mem_of_inv_mem (hRR (D.mem _ (mk_zero_zero_mem_extendedMonoid _ _)))
    (by rw [hu, ← character_neg h0 hm, hneg]; exact hRR (D.mem _ (mk_zero_zero_mem_extendedMonoid _ _)))
  have ha₀ : ((D.a₀, 0, 0) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := ⟨D.a0_mem, fun _ => le_rfl⟩
  have hchiA : i (χ₀ a) = D.χ (D.a₀, 0, 0) ^ M * u ^ (-w₀) := by
    rw [hχ₀]; show D.χ aL = _
    rw [hkey, hm, character_nsmul h0 hm, character_zsmul h0 hm]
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
  · exact mem_radical_comap_of_map_mem_radical i (Desingularization.LogResolution.Torification.TorificationPreservesGood.character_ne_zero hchar0.1 hchar0.2 a) (mem_radical_trans hig h1)
  · exact mem_radical_comap_of_map_mem_radical i hg0 (mem_radical_trans h2 hc0)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters

universe u

theorem torusBlowupGood_of_splitMonoidChartGood (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hMG : SplitMonoidChartGood k) (hHomogeneousLogCoordsExist : HomogeneousLogCoordinatesExist k) (hTCh : InvariantPartIsLogChart k) : TorusBlowupGood k := by
  intro K K' _ _ _ _ i μ E M c g hT R' hR' hG R'' hR''
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap k K').injective p
  have hB := localizationAxioms k
  obtain ⟨D⟩ := hHomogeneousLogCoordsExist i μ E M c g hT R' hR' hG
  obtain ⟨A₀, χ₀, hχ₀, hA₀, hsp₀, ⟨hPM₀, hU₀⟩, hR'B⟩ := hTCh i μ E M c g hT R' hR' D
  have hgR : i g ∈ R' := le_of_mem_spec hR' hT.g_mem
  obtain ⟨gl, hglp, hch, hR''A, hRR, hgood⟩ := exists_torificChart_isLogRegularFFinite p hB hMG torificationLatticeSplitting hT.pos hT.tr hT.top hgR D A₀ χ₀ hχ₀
    hA₀ hsp₀ hPM₀ hU₀ hR'B hR''
  exact ⟨hgood, isLogRegularFFinite_comap_of_torificChart hMG (gradedLocalChart_of_localizationAxioms k hB) torificationLatticeSplitting hT.pos hT.tr hT.top hgR hT.g_ne D A₀ χ₀ hχ₀ hA₀ hPM₀ hU₀
    gl hglp hch hR''A hRR⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
