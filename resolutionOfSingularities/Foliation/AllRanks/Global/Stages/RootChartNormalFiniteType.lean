import Foliation.AllRanks.Global.Stages.LiesOverLocal

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem fg_adjoin_union {A : Subalgebra k E} (hA : A.FG) {S : Set E} (hS : S.Finite) :
    (Algebra.adjoin k ((A : Set E) ∪ S)).FG := by
  obtain ⟨gA, hgA, rfl⟩ := Subalgebra.fg_def.1 hA
  refine Subalgebra.fg_def.2 ⟨gA ∪ S, hgA.union hS, ?_⟩
  apply le_antisymm
  · exact Algebra.adjoin_mono (Set.union_subset_union_left _ Algebra.subset_adjoin)
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · exact fun x hx => Algebra.adjoin_mono (Set.subset_union_left) hx
    · exact fun x hx => Algebra.subset_adjoin (Or.inr hx)

set_option maxHeartbeats 1600000 in
theorem rootChart_fg [Desingularization.PerfectBaseField k] {B : Subalgebra k E} (hB : B.FG) (I : Ideal B) {J : Set E} (hJ : J = idealSet I)
    {ph s : E} {e : ℕ} (he : 0 < e) (hs : s ^ e = ph) (hph : ph ∈ J) :
    (rootChart B J ph s).FG := by
  have hJB : J ⊆ B := by rw [hJ]; rintro _ ⟨y, -, rfl⟩; exact y.2
  set A1 := Algebra.adjoin k ((B : Set E) ∪ (fun f => f / ph) '' J) with hA1
  set D := Algebra.adjoin k ((A1 : Set E) ∪ {s}) with hD
  have hA1D : A1 ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsint : IsIntegral A1 s :=
    IsIntegral.of_pow he (by rw [hs]; exact isIntegral_subalgebra_of_mem (Algebra.subset_adjoin (Or.inl (hJB hph))))
  have hDint : ∀ y ∈ D, IsIntegral A1 y := by
    have hle : D ≤ (integralClosure A1 E).restrictScalars k := by
      refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · exact isIntegral_subalgebra_of_mem hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact hsint
    exact fun y hy => hle hy
  have hfield : IntermediateField.adjoin k (D : Set E) = IntermediateField.adjoin k ((B : Set E) ∪ {s}) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      have hA1L : A1 ≤ (IntermediateField.adjoin k ((B : Set E) ∪ {s})).toSubalgebra := by
        refine Algebra.adjoin_le ?_
        rintro y (hy | ⟨f, hf, rfl⟩)
        · exact IntermediateField.subset_adjoin k _ (Or.inl hy)
        · exact IntermediateField.div_mem _ (IntermediateField.subset_adjoin k _ (Or.inl (hJB hf)))
            (IntermediateField.subset_adjoin k _ (Or.inl (hJB hph)))
      have hDL : D ≤ (IntermediateField.adjoin k ((B : Set E) ∪ {s})).toSubalgebra := by
        refine Algebra.adjoin_le ?_
        rintro y (hy | hy)
        · exact hA1L hy
        · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
      exact fun y hy => hDL hy
    · refine IntermediateField.adjoin_le_iff.2 ?_
      rintro y (hy | hy)
      · exact IntermediateField.subset_adjoin k _ (hA1D (Algebra.subset_adjoin (Or.inl hy)))
      · rw [Set.mem_singleton_iff] at hy; rw [hy]
        exact IntermediateField.subset_adjoin k _ (Algebra.subset_adjoin (Or.inr rfl))
  have heq : rootChart B J ph s = normE D := by
    ext x
    constructor
    · rintro ⟨hi, hx⟩
      refine ⟨isIntegral_mono_subalgebra hA1D hi, ?_⟩
      show x ∈ IntermediateField.adjoin k (D : Set E)
      rw [hfield]; exact hx
    · rintro ⟨hi, hx⟩
      refine ⟨isIntegral_trans_subalgebra hA1D hDint hi, ?_⟩
      have hx' : x ∈ IntermediateField.adjoin k (D : Set E) := hx
      rw [hfield] at hx'; exact hx'

  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).1 hB
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  set T : Set E := (fun g : B => (g : E) / ph) '' (G : Set B) ∪ {s} with hT
  have hTfin : T.Finite := ((G.finite_toSet).image _).union (Set.finite_singleton s)
  have hD' : D = Algebra.adjoin k ((B : Set E) ∪ T) := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro y (hy | hy)
      · have hA1 : A1 ≤ Algebra.adjoin k ((B : Set E) ∪ T) := by
          refine Algebra.adjoin_le ?_
          rintro z (hz | ⟨f, hf, rfl⟩)
          · exact Algebra.subset_adjoin (Or.inl hz)
          · rw [hJ] at hf
            obtain ⟨i, hi, rfl⟩ := hf
            rw [← hG] at hi
            induction hi using Submodule.span_induction with
            | mem x hx => exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨x, hx, rfl⟩))
            | zero => simp
            | add x y _ _ hx hy =>
              show ((x : E) + (y : E)) / ph ∈ (Algebra.adjoin k ((B : Set E) ∪ T) : Set E)
              rw [add_div]; exact Subalgebra.add_mem _ hx hy
            | smul b x _ hx =>
              show ((b : E) * (x : E)) / ph ∈ (Algebra.adjoin k ((B : Set E) ∪ T) : Set E)
              rw [mul_div_assoc]
              exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl b.2)) hx
        exact hA1 hy
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))
    · refine Algebra.adjoin_le ?_
      rintro y (hy | (⟨g, hg, rfl⟩ | hy))
      · exact hA1D (Algebra.subset_adjoin (Or.inl hy))
      · refine hA1D (Algebra.subset_adjoin (Or.inr ⟨(g : E), ?_, rfl⟩))
        rw [hJ]
        exact ⟨g, hG ▸ Submodule.subset_span hg, rfl⟩
      · rw [Set.mem_singleton_iff] at hy; rw [hy]; exact Algebra.subset_adjoin (Or.inr rfl)
  rw [heq]
  exact normE_fg D (by rw [hD']; exact fg_adjoin_union hB hTfin)

theorem isNormalDomE_rootChart [Desingularization.PerfectBaseField k] {B : Subalgebra k E} (hB : B.FG) (I : Ideal B) {J : Set E} (hJ : J = idealSet I)
    {ph s : E} {e : ℕ} (he : 0 < e) (hs : s ^ e = ph) (hph : ph ∈ J) :
    IsNormalDomE (rootChart B J ph s) :=
  ⟨rootChart_fg hB I hJ he hs hph, isIntClosedInFracE_rootChart B J ph s⟩

end Foliation.AllRanks.Global.Stages

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def RootChartEtaleLocalClause (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    ∀ B, IsEtaleChart K (sys.charts K) B → IsSystemChart K (sys.charts K) B → ∀ ph ∈ j B, ph ≠ 0 → ∀ s : E, s ^ e = ph →
    ∀ Q : Ideal (rootChart B (j B) ph s), Q.IsPrime → ∃ c' : sys'.ι, ∃ σ : E ≃ₐ[K] E, ∃ B'' : Subalgebra k E,
      ∃ Q'' : Ideal B'', Q''.IsPrime ∧ rootChart B (j B) ph s ≤ B'' ∧ autImage K σ (sys'.chart K c') ≤ B'' ∧
        IsNormalDomE B'' ∧ idealSet Q'' ∩ (rootChart B (j B) ph s : Set E) = idealSet Q ∧
        IsEtaleOverAt (rootChart B (j B) ph s) B'' (idealSet Q'') ∧ IsEtaleOverAt (autImage K σ (sys'.chart K c')) B'' (idealSet Q'')

theorem rootChartsAreEtaleCharts_of_local (Good : CoverGoodness k E) (hLoc : RootChartEtaleLocalClause Good) : RootChartsAreEtaleCharts Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb B hB hSB ph hph hph0 s hs
  have hL := hLoc K F X π V Y CS P Yi sys v j e N' c hctx sys' hb B hB hSB ph hph hph0 s hs
  obtain ⟨hk, -, -, -, -, -, -, -, -, -, hj, -, -, -⟩ := hctx
  haveI := hk
  have he : 0 < e := by
    obtain ⟨w, N, hw, hN, -, he, -⟩ := hj.2
    rw [he]
    exact Nat.mul_pos hw hN
  obtain ⟨I, hI⟩ := (hj.1.1 B hB hSB).1
  exact ⟨isNormalDomE_rootChart hB.1.1 I hI he hs hph, fun a => fracE_mono_of_le (base_le_rootChart B _ ph s) (hB.2.1 a), hL⟩

end Foliation.AllRanks.Global.Stages

end
