import Desingularization.SemistableReduction.ResidueCharP.Dilatations.FrameResolution
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PointValuationSubalgebra
open scoped BigOperators NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
variable {kk : Type u} [Field kk]

theorem mem_of_mem_isCoherentIdealSheaf (g : RankOneBase kk) (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE A.K)
    (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.F.X J) : ∀ R ∈ A.F.X, ∀ f ∈ J R, f ∈ R := by
  intro R hR f hf
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := A.F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨affineChart, hA0, hRA⟩ := hR'
  have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec affineChart ⊆ A.F.X := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) hA0
  obtain ⟨S, -, hSA, -, hJS⟩ := hJ affineChart (hch affineChart hA0) hsub
  obtain ⟨p, hp, rfl⟩ := hRA
  have hSR : S ⊆ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt affineChart p : Set A.K) := fun x hx =>
    Algebra.subset_adjoin (Or.inl (hSA hx))
  rw [hJS _ ⟨p, hp, rfl⟩] at hf
  have hf' : f ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt affineChart p) S := hf
  clear hf hJS
  induction hf' using Submodule.span_induction with
  | mem x hx => exact hSR hx
  | zero => exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact Subalgebra.mul_mem _ a.2 hx

theorem normPosOfStable (g : RankOneBase kk) : NormPosOfStable g := by
  intro A J hJ z hz
  obtain ⟨⟨-, -, R, hR, hcR⟩, -⟩ := hz
  set M := A.idealNorm J z with hMdef
  have hsub := mem_of_mem_isCoherentIdealSheaf g A J hJ.1.1
  have hbdd : BddAbove {t | ∃ R' ∈ A.F.X, z.HasCenter R' ∧ ∃ f ∈ J R', t = z.v f} := by
    refine ⟨1, ?_⟩
    rintro t ⟨R', hR', hc', f, hf, rfl⟩
    exact (hc'.2 f (hsub R' hR' f hf)).1
  have hM0 : 0 ≤ M := Real.sSup_nonneg fun t ⟨_, _, _, f, _, ht⟩ => ht ▸ z.nonneg f
  have hle : ∀ f ∈ J R, z.v f ≤ M := fun f hf => le_csSup hbdd ⟨R, hR, hcR, f, hf, rfl⟩
  have hspan : ∀ x ∈ Submodule.span R (J R), x ∈ R ∧ z.v x ≤ M := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨hsub R hR x hx, hle x hx⟩
    | zero => exact ⟨Subalgebra.zero_mem _, by
        rw [(z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact hM0⟩
    | add x y _ _ hx hy =>
      refine ⟨Subalgebra.add_mem _ hx.1 hy.1, le_trans (z.add x (hcR.1 hx.1) y (hcR.1 hy.1)) (max_le hx.2 hy.2)⟩
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      refine ⟨Subalgebra.mul_mem _ a.2 hx.1, ?_⟩
      rw [z.mul _ (hcR.1 a.2) _ (hcR.1 hx.1)]
      calc z.v a * z.v x ≤ 1 * M := mul_le_mul (hcR.2 a a.2).1 hx.2 (z.nonneg x) zero_le_one
        _ = M := one_mul M
  set ϖ' : A.K := algebraMap g.Eb A.K A.F.ϖ
  have hϖ : ϖ' ∈ A.F.π R := by
    rw [A.F.const] <;> first | exact Submodule.subset_span rfl | exact hR
  obtain ⟨hϖR, n, hn⟩ := hJ.1.2.2 R hR (Submodule.subset_span ⟨R, hR, ⟨le_rfl, fun _ h => h⟩, hϖ⟩)
  have hpos : 0 < z.v ϖ' := by
    have hne : A.F.ϖ ≠ 0 := by
      intro h0; have := A.F.nrm; rw [h0, map_zero] at this; simp at this; exact (Real.exp_pos _).ne this
    rcases z.triv with h | h
    · rw [h, A.F.nrm]; exact Real.exp_pos _
    · rw [h _ hne]; exact one_pos
  have hpow : ∀ m : ℕ, z.v (ϖ' ^ m) = z.v ϖ' ^ m := by
    intro m; induction m with
    | zero => simp [z.one]
    | succ m ih =>
      rw [pow_succ, pow_succ, z.mul _ (hcR.1 (Subalgebra.pow_mem _ hϖR m)) _ (hcR.1 hϖR), ih]
  have := (hspan _ hn).2
  rw [hpow] at this
  exact lt_of_lt_of_le (pow_pos hpos n) this

theorem stableIdealUnitAtGoodCenter_of_principalizationRelation (g : RankOneBase kk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties g.vE) (hPrincipalizationRelation : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties g.vE) : StableIdealBoundsUnitAtGoodCenter g := by
  intro A s hs z hz R hRc hg
  obtain ⟨hR, hc⟩ := hRc
  have h1 : A.IsStableIdeal A.unitIdeal := (hPrincipalizationRelation A z hz s s s hs hs hs).2.2.2.2.2.2.1
  refine (hPrincipalizationRelation A z hz s s A.unitIdeal hs hs h1).2.2.2.1 R ⟨hR, hc⟩ hg ⟨1, ?_⟩
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var A.F.var hs.1.1).2.1.1 R hR
  apply Set.Subset.antisymm
  · show ((Submodule.span R _ : Submodule R A.K) : Set A.K) ⊆ (Submodule.span R {1} : Submodule R A.K)
    refine Submodule.span_le.2 ?_
    rintro f ⟨R₁, -, hd₁, hf⟩
    have hfR : f ∈ R := hd₁.1 hf
    exact Submodule.mem_span_singleton.2 ⟨⟨f, hfR⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · show ((Submodule.span R {1} : Submodule R A.K) : Set A.K) ⊆ (Submodule.span R _ : Submodule R A.K)
    refine Submodule.span_mono ?_
    rintro f rfl
    exact ⟨R₀, hR₀, hd, R₀.one_mem⟩

theorem toFun_inclusion_le_of_mem_span {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {z : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint g.vE K}
    {S : Subalgebra L.valuation.integer L.FormField} (hc : IsCenterInFunctionFieldForm L z S) {T : Set L.FormField} (hT : T ⊆ S) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ T, z.v (L.incl t) ≤ M) : ∀ x ∈ span S T, x ∈ S ∧ z.v (L.incl x) ≤ M := by
  intro x hx
  have hx' : x ∈ Submodule.span S T := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hM x hx⟩
  | zero =>
    refine ⟨Subalgebra.zero_mem _, ?_⟩
    rw [map_zero, (z.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)]; exact hM0
  | add x y _ _ hx hy =>
    refine ⟨Subalgebra.add_mem _ hx.1 hy.1, ?_⟩
    rw [map_add]
    exact le_trans (z.add _ (hc x hx.1).1 _ (hc y hy.1).1) (max_le hx.2 hy.2)
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨Subalgebra.mul_mem _ a.2 hx.1, ?_⟩
    rw [map_mul, z.mul _ (hc a a.2).1 _ (hc x hx.1).1]
    calc z.v (L.incl a) * z.v (L.incl x) ≤ 1 * M := mul_le_mul (hc a a.2).2.1 hx.2 (z.nonneg _) zero_le_one
      _ = M := one_mul M

theorem eq_span_one_of_one_mem_of_isSeparatedVariety {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {W : ModelSpace vk K} {J : IdealSheaf vk K}
    (hW : IsSeparatedVariety W) (hJ : IsCoherentIdealSheaf W J) {R : Subalgebra vk.integer K} (hR : R ∈ W) (h1 : (1 : K) ∈ J R) : J R = span R {1} := by
  obtain ⟨⟨s, -, -, hch, hX⟩, -⟩ := hW
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨affineChart, hA0, hRA⟩ := hR'
  have hsub : spec affineChart ⊆ W := by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA0
  obtain ⟨T, -, hTA, -, hJS⟩ := hJ affineChart (hch affineChart hA0) hsub
  have e := hJS R hRA
  have hAR : (affineChart : Set K) ⊆ R := by
    obtain ⟨p, -, rfl⟩ := hRA
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  rw [e] at h1 ⊢
  apply Set.Subset.antisymm
  · show ((Submodule.span R T : Submodule R K) : Set K) ⊆ (Submodule.span R {1} : Submodule R K)
    refine Submodule.span_le.2 (fun t ht => ?_)
    exact Submodule.mem_span_singleton.2 ⟨⟨t, hAR (hTA ht)⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  · show ((Submodule.span R {1} : Submodule R K) : Set K) ⊆ (Submodule.span R T : Submodule R K)
    refine Submodule.span_le.2 ?_
    rintro f rfl
    exact h1

end Desingularization.SemistableReduction.LevelIdeals
