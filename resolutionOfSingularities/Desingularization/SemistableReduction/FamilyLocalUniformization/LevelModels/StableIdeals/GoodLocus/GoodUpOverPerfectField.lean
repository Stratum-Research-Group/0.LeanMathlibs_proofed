import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GoodLocusSpread
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.LevelPointSubalgebra
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem dominates_of_dominates_of_dominates {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {R₁ R₂ R₃ : Subalgebra k' K'} (h : Desingularization.LogRegularModels.Dominates R₁ R₂)
    (h' : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ :=
  ⟨le_trans h'.1 h.1, fun _ hx => h.2 (h'.2 hx)⟩

theorem levelPointSubalgebra_isLocalSubalgebra (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) := by
  intro x hx
  have hx' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hx
  rcases lt_or_eq_of_le hx'.2 with hlt | heq
  · right
    have h1x : (1 - x) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z := Subalgebra.sub_mem _ (Subalgebra.one_mem _) hx
    have h1x' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 h1x
    refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one h1x (le_antisymm h1x'.2 ?_)
    have ha := z.add _ h1x'.1 _ hx'.1
    rw [← map_add, sub_add_cancel, map_one, z.one] at ha
    rcases le_max_iff.1 ha with h | h
    · exact h
    · exact absurd h (not_le.2 hlt)
  · exact Or.inl (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_levelPointSubalgebra_of_eq_one hx heq)

theorem levelPointSubalgebra_dominates_of_isLevelCenter {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {T : Subalgebra kk L.formField} (hT : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z T) :
    Desingularization.LogRegularModels.Dominates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra L z) T := by
  refine ⟨fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hx, (hT.2 x hx).1⟩,
    fun f hf => ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.2 ⟨hT.1 hf.1, (hT.2 f hf.1).1⟩, fun hu => ?_⟩⟩
  have hlt := (hT.2 f hf.1).2.2 hf.2
  have hi := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_levelPointSubalgebra.1 hu.2.2
  have hm := z.mul _ (hT.1 hf.1) _ hi.1
  rw [← map_mul, mul_inv_cancel₀ hu.2.1, map_one, z.one] at hm
  have hlt' : z.v (L.incl f) * z.v (L.incl f⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.2 (z.nonneg _)) (by rw [mul_one]; exact hlt)
  exact absurd hm.symm hlt'.ne

theorem isUnitIn_comapSubalgebra_iff {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {R : Subalgebra g.vE.integer K} {f : L.formField} : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) f ↔ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (L.incl f) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 ((map_eq_zero L.incl).1 h0), ?_⟩
    rw [← map_inv₀]; exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h0 => h2 (by rw [h0, map_zero]), ?_⟩
    show L.incl f⁻¹ ∈ R
    rw [map_inv₀]; exact h3

theorem comapSubalgebra_isLevelCenter_of_hasCenter {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K} {R : Subalgebra g.vE.integer K} (h : z.HasCenter R) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuationCenter L z (L.comapSubalgebra R) :=
  ⟨fun _ hx => h.1 hx, fun f hf => ⟨(h.2 _ hf).1, by rw [(h.2 _ hf).2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_comapSubalgebra_iff]⟩⟩

theorem span_algebraMap_subset_radical_of_valuation_lt_one {R : Subalgebra g.vE.integer K} {m : K} {a b : g.Eb} (ha : a ≠ 0) (hb : g.vE b < 1)
    (h : algebraMap g.Eb K a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m}) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb K b} ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical R {m} := by
  intro x hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨-, n, hn⟩ := h
  have ha' : 0 < g.vE a := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff _).2 ha
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ha' hb
  have hc : g.vE (b ^ k / a) ≤ 1 := by
    rw [map_div₀, map_pow]
    exact div_le_one_of_le₀ hk.le zero_le
  have hcR : algebraMap g.Eb K (b ^ k / a) ∈ R := R.algebraMap_mem (⟨b ^ k / a, hc⟩ : g.vE.integer)
  have hbR : algebraMap g.Eb K b ∈ R := R.algebraMap_mem (⟨b, hb.le⟩ : g.vE.integer)
  refine ⟨R.mul_mem r.2 hbR, k * n, ?_⟩
  have he : (r • algebraMap g.Eb K b) ^ (k * n) =
      (⟨(r : K) ^ (k * n) * algebraMap g.Eb K (b ^ k / a) ^ n, R.mul_mem (R.pow_mem r.2 _) (R.pow_mem hcR _)⟩ : R) • algebraMap g.Eb K a ^ n := by
    have h1 : algebraMap g.Eb K (b ^ k / a) * algebraMap g.Eb K a = algebraMap g.Eb K b ^ k := by
      rw [← map_mul, div_mul_cancel₀ _ ha, map_pow]
    show ((r : K) * algebraMap g.Eb K b) ^ (k * n) = (r : K) ^ (k * n) * algebraMap g.Eb K (b ^ k / a) ^ n * algebraMap g.Eb K a ^ n
    rw [mul_assoc, ← mul_pow (algebraMap g.Eb K (b ^ k / a)), h1, ← pow_mul, mul_pow]
  rw [he]
  exact Submodule.smul_mem _ _ hn
end

theorem monomials_uniformizerIdeal_eq_boundaryIdeal {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) {R : Subalgebra g.vE.integer A.K} (hR : R ∈ A.variety) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (Desingularization.SemistableReduction.LevelSubrings.uniformizerIdeal g A.K) R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials A.boundaryIdeal R := by
  have hne : A.F.ϖ ≠ 0 := by
    intro h0; have := A.F.nrm; rw [h0, map_zero] at this; simp at this; exact (Real.exp_pos _).ne this
  have hlt : g.vE A.F.ϖ < 1 := by
    have h2 := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num)
    rw [Real.exp_zero, ← A.F.nrm] at h2
    exact_mod_cast h2
  have hsub : A.boundaryIdeal R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {algebraMap g.Eb A.K A.F.ϖ} := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨R', hR', hd, hf⟩
    rw [A.F.const R' hR'] at hf
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
    exact Submodule.mem_span_singleton.2 ⟨⟨r, hd.1 r.2⟩, rfl⟩
  have hmem : algebraMap g.Eb A.K A.F.ϖ ∈ A.boundaryIdeal R :=
    Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, by rw [A.F.const R hR]; exact Submodule.subset_span rfl⟩
  ext m
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_algebraMap_subset_radical_of_valuation_lt_one g.π_ne hlt (h3 (Submodule.subset_span rfl)) (hsub hx)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.span_algebraMap_subset_radical_of_valuation_lt_one hne g.π_lt (h3 hmem)⟩

theorem goodUpOfGoodUnitLocus_of_perfectBaseField {kk : Type u} [Field kk] [Desingularization.PerfectBaseField kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodUpOfGoodUnitLocus g := by
  intro A L B s 𝔨 φ hM hRef hG
  refine ⟨?_, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocusOfFrame A) 𝔨, ⟨𝔨, hRef.idl, fun R hR => ?_, rfl⟩, ?_⟩
  · rintro z - ⟨R, hR, hc, hgd⟩ S hS hcS
    obtain ⟨sp, 𝔰, -, -, -, -, hX⟩ := hM.sp
    have hS' := hS
    rw [hX] at hS'
    obtain ⟨S₀, hS₀, -, -, -, -, -, -, hd⟩ := hS'
    have he : S₀ = L.comapSubalgebra R := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties kk).dom_eq sp.var hS₀ (sp.sub R hR) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra_isLocalSubalgebra L z)
      (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.dominates_of_dominates_of_dominates (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra_dominates_of_isLevelCenter hcS) hd) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.levelPointSubalgebra_dominates_of_isLevelCenter (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_isLevelCenter_of_hasCenter hc))
    exact hG.up S hS R ⟨hR, hgd⟩ (he ▸ hd)
  · have h := hRef.mono R hR
    unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal at h ⊢
    rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_uniformizerIdeal_eq_boundaryIdeal A hR.1]; exact h
  · intro S hS hv h1
    obtain ⟨R, hR, hvR, rfl⟩ := hG.dn S hS hv h1
    rw [← (hRef.ss R hR hvR).1]; exact hR

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
