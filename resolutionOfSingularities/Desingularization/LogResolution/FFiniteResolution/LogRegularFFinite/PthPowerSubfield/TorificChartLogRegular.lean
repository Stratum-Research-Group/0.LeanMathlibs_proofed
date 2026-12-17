import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.CharacterAdjunction
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PDegreeOfTranscendental
open scoped BigOperators Pointwise

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers Desingularization.LogResolution.Torification Desingularization.LogResolution.Torification.TorificationPreservesGood Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem hasPDegree_finrank_add_numResidue (p : ℕ) [Fact p.Prime] [CharP K p] [CharP K' p] (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (D : HomogeneousLogCoordinates i μ M g R') :
    HasPDegree (ringExpChar K') K' (@Module.finrank ℤ (ExponentLattice D.r D.c) _ _ (AddCommGroup.toIntModule _) + D.d) := by
  have h0 : HasPDegree p K (D.r + D.c + D.d) := by rw [← ringExpChar_eq_of_charP p K]; exact D.dim
  have h1 := hasPDegree_succ_of_transcendental p i μ htr htop h0
  rw [ringExpChar_eq_of_charP p K', finrank_exponentLattice]
  have e : D.r + D.c + 1 + D.d = D.r + D.c + D.d + 1 := by ring
  rw [e]
  exact h1

theorem exists_torificChart_isLogRegularFFinite (p : ℕ) [Fact p.Prime] [CharP K p] [CharP K' p] (hB : LocalizationAxioms k) (hMG : SplitMonoidChartGood k) (hTC : TorificationLatticeSplitting)
    (hM : 0 < M) (htr : Transcendental i.fieldRange μ)
    (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hgR : i g ∈ R') (D : HomogeneousLogCoordinates i μ M g R')
    (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K) (hχ₀ : ∀ x, i (χ₀ x) = D.χ x) (hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀)
    (hsp₀ : R'.comap i ∈ Desingularization.LogRegularModels.spec A₀) (hPM₀ : monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W ≤ A₀)
    (hU₀ : IsGeneratedOverPthPowers (χ₀ '' {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A₀)
    (hR'B : R' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (extendedMonoid D.Q D.c))) {R'' : Subalgebra k K'} (hR'' : R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M)) :
    ∃ gl : Fin M → ExponentLattice D.r D.c, (∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ)) ∧
      Desingularization.LogRegularModels.IsAffineChart (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl)) ∧ R'' ∈ Desingularization.LogRegularModels.spec (adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl)) ∧ R' ≤ R'' ∧
      IsLogRegularFFinite (principalIdeal (i g)) R'' := by
  obtain ⟨R₀, hR₀, j, hjJ, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [Set.mem_singleton_iff] at hR₀
  subst hR₀
  have hRR : R₀ ≤ R'' := hdom.1
  have hNR : N ≤ R'' := le_of_mem_spec hRN
  have hNn : ∀ x, IsIntegral N x → x ∈ N := fun x hx => by rw [hN] at hx ⊢; exact mem_normalization_of_isIntegral _ hx
  have hXN : Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ N := hN ▸ le_normalization _
  have hL : IsLocalSubring R'' := (hB.spec_iff.1 hRN).1
  have hj : Submodule.span R'' (torificIdeal i μ M R₀) = Submodule.span R'' {j} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      rw [SetLike.mem_coe, Submodule.mem_span_singleton]
      exact ⟨⟨f / j, hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))⟩, div_mul_cancel₀ f hj0⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Submodule.subset_span hjJ
  obtain ⟨-, hSex, hrest⟩ := hTC D.r D.c M D.Q D.a₀ D.wt D.q D.m₁ D.fg D.sat D.gen D.a0_mem D.unit hM D.hq
    D.hm.1 D.hm.2.1 D.hm.2.2
  choose S _ hS1 hS2 using hSex
  choose gl hgl hgle using exists_spanIn_character_eq_singleton D hB hL hRR hj0 hj S hS1 hS2
  have hglp : ∀ l : Fin M, gl l ∈ extendedMonoid D.Q D.c ∧ D.wt (gl l) = (l : ℕ) := fun l => hS1 _ _ (hgl l)
  have hsub : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'' :=
    fun l m hm hw => character_sub_mem D hRR (hS2 _) (hgle l) hm hw
  have hQ : ∀ x ∈ torificChartMonoid D.Q D.wt gl, D.χ x ∈ R'' := fun x hx => character_mem_of_mem_torificChartMonoid D hB hNn hRN hRR gl hsub hx
  obtain ⟨hspl, -⟩ := hrest gl hglp
  set A' := adjoinCharacters i A₀ D.χ (torificChartMonoid D.Q D.wt gl) with hA'
  have hA₀R : A₀ ≤ R₀.comap i := le_of_mem_spec hsp₀
  have hA'R : A' ≤ R'' := by
    apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact hRR (hA₀R ha)
    · exact hQ x hx
  obtain ⟨h1, e1⟩ := D.hwt D.m₁
  rw [D.hm.2.2, zpow_one] at e1
  have he : ringExpChar K = ringExpChar K' := by rw [ringExpChar_eq_of_charP p K, ringExpChar_eq_of_charP p K']
  obtain ⟨hch, hgood⟩ := hMG D.χ (torificChartMonoid D.Q D.wt gl) (D.a₀, 0, 0) (fun l => i (D.W l)) A' D.char hspl
    (adjoinCharacters_fg i (character_zero D) (character_add D) hA₀.1 hspl)
    (generatesField_of_adjoin_eq_top i μ htop A' A₀ hA₀.2.1 (fun a ha => map_mem_adjoinCharacters i _ _ ha)
      (character_mem_adjoinCharacters i A₀ D.χ (mem_torificChartMonoid_of_mem_extendedMonoid D.hm.1)) e1 (character_ne_zero D _))
    ⟨monoidSubalgebra_le_adjoinCharacters i χ₀ _ D.χ (torificChartMonoid D.Q D.wt gl) D.W A₀ hPM₀,
      isGeneratedOverPthPowers_adjoinCharacters i χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.χ (torificChartMonoid D.Q D.wt gl) D.W A₀ he hU₀
        (fun x hx => ⟨x, mem_torificChartMonoid_of_mem_extendedMonoid hx, hχ₀ x⟩),
      hasPDegree_finrank_add_numResidue p htr htop D⟩
  obtain ⟨R₃, ⟨hR₃, hdom₃⟩, -⟩ := hB.centre hL hA'R
  have hpt := hB.pt ⟨A', hch, hR₃⟩
  have hR₃n : ∀ x, IsIntegral R₃ x → x ∈ R₃ := hpt.2.1
  have hA'3 : A' ≤ R₃ := le_of_mem_spec hR₃
  have hR'3 : R₀ ≤ R₃ := by
    obtain ⟨-, hloc⟩ := hB.spec_iff.1 hR'B
    intro x hx
    obtain ⟨a, ha, b, hb, hub, rfl⟩ := hloc.2 x hx
    have hBA : adjoinCharacters i A₀ D.χ (extendedMonoid D.Q D.c) ≤ A' :=
      Algebra.adjoin_mono (Set.union_subset_union le_rfl (Set.image_mono fun y hy => mem_torificChartMonoid_of_mem_extendedMonoid hy))
    have hb3 : Desingularization.LogRegularModels.IsUnitIn R₃ b := isUnitIn_of_dominates hdom₃ (hA'3 (hBA hb)) ⟨hRR hub.1, hub.2.1, hRR hub.2.2⟩
    rw [div_eq_mul_inv]; exact R₃.mul_mem (hA'3 (hBA ha)) hb3.2.2
  set P := ∏ l : Fin M, D.χ (gl l) with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => character_ne_zero D _
  have hPT : P ∈ torificIdeal i μ M R₀ := by
    apply Submodule.subset_span
    refine ⟨fun l => D.χ (gl l), fun l => ?_, rfl⟩
    apply Submodule.subset_span
    obtain ⟨g', e'⟩ := D.hwt (gl l)
    refine ⟨D.mem _ (hglp l).1, g', ?_⟩
    show D.χ (gl l) = _
    rw [e', (hglp l).2, zpow_natCast]
  have hpiece : ∀ l : Fin M, ∀ a ∈ Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R₀, a / D.χ (gl l) ∈ R₃ := by
    intro l
    apply div_mem_of_mem_spanIn hR'3
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span (l : ℕ) _ hf ⟨g', by rw [zpow_natCast]⟩
    refine div_mem_of_mem_spanIn (fun x hx => ?_) ?_ _ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact hR'3 hy
    · rintro _ ⟨x, hx, hw, rfl⟩
      rw [← character_sub (character_zero D) (character_add D)]
      apply hA'3
      apply character_mem_adjoinCharacters
      exact ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inr ⟨l, x, hx, hw, rfl⟩)⟩
  have hdivP : ∀ f ∈ torificIdeal i μ M R₀, f / P ∈ R₃ := by
    apply div_mem_of_mem_spanIn hR'3
    rintro _ ⟨a, ha, rfl⟩
    rw [hPdef, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => hpiece l _ (ha l)
  have hu3 : j / P ∈ R₃ := hdivP j hjJ
  have hPj : P / j ∈ R'' := by
    have hmem : P ∈ Submodule.span R'' {j} := hj ▸ Submodule.subset_span hPT
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hmem
    rw [← hr, Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_right₀ _ hj0]; exact r.2
  have huU : Desingularization.LogRegularModels.IsUnitIn R₃ (j / P) := by
    refine isUnitIn_of_dominates hdom₃ hu3 ⟨hdom₃.1 hu3, div_ne_zero hj0 hP0, ?_⟩
    rw [inv_div]; exact hPj
  have hX3 : Algebra.adjoin k ((R₀ : Set K') ∪ (fun f => f / j) '' torificIdeal i μ M R₀) ≤ R₃ := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨f, hf, rfl⟩)
    · exact hR'3 hx
    · have e : f / j = f / P * (j / P)⁻¹ := by field_simp
      show f / j ∈ R₃
      rw [e]; exact R₃.mul_mem (hdivP f hf) huU.2.2
  have hN3 : N ≤ R₃ := hN ▸ normalization_le hX3 hR₃n
  have hR''3 : R'' ∈ Desingularization.LogRegularModels.spec R₃ := hB.mid hRN hN3 hdom₃.1
  have heq : R'' = R₃ := (hB.centre hL hdom₃.1).unique ⟨hR''3, le_rfl, subset_rfl⟩ ⟨hB.self hpt.1, hdom₃⟩
  rw [← heq] at hR₃
  refine ⟨gl, hglp, hch, hR₃, hRR, hgood R'' hR₃ _ ?_⟩
  show Desingularization.LogRegularModels.radical R'' (Desingularization.LogRegularModels.spanIn R'' {i g}) = _
  rw [radical_spanIn]
  have ha₀ : ((D.a₀, 0, 0) : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c := ⟨D.a0_mem, fun _ => le_rfl⟩
  apply radical_singleton_eq_of_mem
  · have hself : i g ∈ Desingularization.LogRegularModels.radical R₀ {i g} := mem_radical_singleton_self hgR
    rw [D.bdry] at hself
    exact mem_radical_of_le hRR hself
  · have hself : D.χ (D.a₀, 0, 0) ∈ Desingularization.LogRegularModels.radical R₀ {D.χ (D.a₀, 0, 0)} := mem_radical_singleton_self (D.mem _ ha₀)
    rw [← D.bdry] at hself
    exact mem_radical_of_le hRR hself

end
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.TorificChartCharacters
