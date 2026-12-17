import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.DominationAndSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem center_mem_spec_adjoin_div_of_idealMul_idealAdd (hL : CubeTowers.AlgebraicLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (A : LocalizedFrame vk) (s a b : IdealSheaf vk A.K) (w : A.Point)
    (y y' : Subalgebra vk.integer A.K) (f g : A.K) (hs : A.F.IsAdmissibleIdeal A.variety s) (ha : A.F.IsAdmissibleIdeal A.variety a) (hb : A.F.IsAdmissibleIdeal A.variety b)
    (hw : w ∈ A.F.tube A.variety) (hy : IsCenterOnModel A.F s w y) (hy' : IsCenterOnModel A.F (idealMul s (idealAdd a b)) w y')
    (hfa : pullback A.variety a y = span y {f}) (hgb : pullback A.variety b y = span y {g}) (hfg : w.v f ≤ w.v g) :
    y' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y : Set A.K) ∪ {f / g}))) := by
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hXo : IsOpenSubspace A.variety A.variety := isOpenSubspace_self hL.var hX
  have hab : IsCoherentIdealSheaf A.variety (idealAdd a b) := (hL.idls.ops ha.1 hb.1).2.1
  have hsab : IsCoherentIdealSheaf A.variety (idealMul s (idealAdd a b)) := (hL.idls.ops hs.1 hab).1
  have hM : A.F.IsAdmissibleBlowup A.variety := (hL.model.self A.F).1
  have hqab : A.F.IsAdmissibleIdeal A.variety (idealAdd a b) := (hL.model.qops hM hXo ha hb).2.1
  have hqs' : A.F.IsAdmissibleIdeal A.variety (idealMul s (idealAdd a b)) := (hL.model.qops hM hXo hs hqab).1
  obtain ⟨hV1, hmod1, -, -⟩ := hL.normalizedBlowup_properties.var hX hs.1
  have hOv : IsOver (normalizedBlowup A.variety s) A.variety := hmod1.1
  have hJ' : IsCoherentIdealSheaf (normalizedBlowup A.variety s) (pullback A.variety (idealAdd a b)) :=
    (hL.idls.pull_idl hX (isOpenSubspace_self hL.var hV1) hOv hab).1
  have hmul := (hL.nbl2.mul hX hs.1 hab).1
  have hy'W : y' ∈ normalizedBlowup (normalizedBlowup A.variety s) (pullback A.variety (idealAdd a b)) := hmul ▸ hy'.1
  have hpr : IsPrincipalAt (pullback A.variety (idealMul s (idealAdd a b))) y' := (hL.normalizedBlowup_properties.var hX hsab).2.2.1 y' hy'.1
  have hprs : IsPrincipalAt (pullback A.variety s) y' := ((hC.cn.pr_mul hqs' hs hqab hy'.1).1 hpr).1
  have hdom : Dominates y' y := (hC.cn.dom hs hqs' hw hy hy').2 hprs
  obtain ⟨R1, hR1, j, -, -, B, -, -, hyR1⟩ := hy.1
  have hly : IsLocalSubalgebra y := hL.valuation_point.cen_loc hy.2
  have hly' : IsLocalSubalgebra y' := hL.valuation_point.cen_loc hy'.2
  have hd1 : Dominates y' R1 := dominates_trans hdom hyR1
  have hpa : ∀ (c : IdealSheaf vk A.K) (t : A.K), pullback A.variety c y = span y {t} → pullback A.variety c y' = span y' {t} := by
    intro c t ht
    rw [hL.idls.pull_at hX hR1 hly' hd1, ← span_span_of_le hdom.1, ← hL.idls.pull_at hX hR1 hly hyR1, ht,
      span_span_of_le hdom.1]
  have hJy : pullback A.variety (idealAdd a b) y = span y {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly ⟨R1, hR1, hyR1⟩).2.1]
    show span y (pullback A.variety a y ∪ pullback A.variety b y) = _
    rw [hfa, hgb, span_union_span_singleton_eq_span_pair]
  have hJy' : pullback A.variety (idealAdd a b) y' = span y' {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly' ⟨R1, hR1, hd1⟩).2.1]
    show span y' (pullback A.variety a y' ∪ pullback A.variety b y') = _
    rw [hpa a f hfa, hpa b g hgb, span_union_span_singleton_eq_span_pair]
  have hne : ∀ (c : IdealSheaf vk A.K) (t : A.K), IsCoherentIdealSheaf A.variety c → pullback A.variety c y = span y {t} → t ≠ 0 := by
    intro c t hc ht ht0
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isCoherentIdealSheaf hL.var hL.idls hX hc hR1
    have : x ∈ span y {t} := by
      rw [← ht, hL.idls.pull_at hX hR1 hly hyR1]; exact subset_span y _ hx
    obtain ⟨r, -, rfl⟩ := mem_span_singleton_iff.1 this
    exact hx0 (by rw [ht0, mul_zero])
  have hf0 : f ≠ 0 := hne a f ha.1 hfa
  have hg0 : g ≠ 0 := hne b g hb.1 hgb
  have hfy : f ∈ y := by
    have h1 : f ∈ span y {f} := subset_span y _ rfl
    rw [← hfa, hL.idls.pull_at hX hR1 hly hyR1] at h1
    exact span_subset_of_subset (fun x hx => hyR1.1 ((hL.idls.at_pt hXo ha.1 hR1).1 hx)) h1
  have hpos : 0 < w.v f := by
    have h0 := hL.model.pos hM hXo ha.1 ha.2.2 hw
    rw [← hL.valuation_point.norm_pull hX hV1 hOv ha.1 ⟨y, hy.1, hy.2⟩] at h0
    obtain ⟨⟨t, ht, he⟩, -⟩ := hL.valuation_point.norm (J := pullback A.variety a) hV1 hy.1 hy.2 (Set.finite_singleton f)
      (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 hfy) hfa
    rw [Set.mem_singleton_iff.1 ht] at he
    rwa [he] at h0
  have hfgy' : f / g ∈ y' := by
    obtain ⟨t0, hprinc⟩ := (hL.normalizedBlowup_properties.var hV1 hJ').2.2.1 y' hy'W
    rw [hL.idls.pull_pull hX hV1 hOv hly' ⟨y, hy.1, hdom⟩, hJy'] at hprinc
    have ht00 : t0 ≠ 0 := by
      rintro rfl
      have : g ∈ span y' {(0 : A.K)} := hprinc ▸ subset_span y' _ (Or.inr rfl)
      obtain ⟨r, -, hr⟩ := mem_span_singleton_iff.1 this
      exact hg0 (by rw [hr, mul_zero])
    obtain ⟨t, ht, -, hspan⟩ := hL.base.gen_of_princ hly' ht00 hprinc
    rcases ht with rfl | rfl
    · have : g ∈ span y' {t} := hspan ▸ subset_span y' _ (Or.inr rfl)
      obtain ⟨r, hr, hre⟩ := mem_span_singleton_iff.1 this
      have hrU : IsUnitIn y' r := by
        by_contra hc
        have hlt := ((hy'.2.2 r hr).2).2 hc
        have hm := w.mul r (hy'.2.1 hr) t (hy'.2.1 (hdom.1 hfy))
        rw [← hre] at hm
        have h0 := w.nonneg r
        nlinarith
      have : t / g = r⁻¹ := by rw [hre, div_mul_cancel_right₀ hf0]
      rw [this]; exact hrU.2.2
    · have : f ∈ span y' {t} := hspan ▸ subset_span y' _ (Or.inl rfl)
      obtain ⟨r, hr, hre⟩ := mem_span_singleton_iff.1 this
      rw [hre, mul_div_cancel_right₀ _ hg0]; exact hr
  set T := GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((y : Set A.K) ∪ {f / g})) with hT
  have hn' : IsNormal y' := isNormal_of_mem_of_isSeparatedVariety hL.base hL.var ((hL.normalizedBlowup_properties.var hV1 hJ').1) hy'W
  have hTy' : T ≤ y' := normalization_le hn' (Algebra.adjoin_le (Set.union_subset hdom.1
    (Set.singleton_subset_iff.2 hfgy')))
  obtain ⟨Rs, ⟨hRsT, hRsd⟩, -⟩ := hL.base.centre hly' hTy'
  have hblc : normalizedBlowupChart y {f, g} g = T := by
    unfold normalizedBlowupChart
    congr 1
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨x', hx', rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · show x' / g ∈ _
        rcases hx' with h | h
        · rw [h]; exact Algebra.subset_adjoin (Or.inr rfl)
        · rw [h, div_self hg0]; exact Subalgebra.one_mem _
    · apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · rw [Set.mem_singleton_iff.1 hx]
        exact Algebra.subset_adjoin (Or.inr ⟨f, Or.inl rfl, rfl⟩)
  have hRsn : Rs ∈ normalizedBlowup (normalizedBlowup A.variety s) (pullback A.variety (idealAdd a b)) :=
    ((hL.normalizedBlowup_properties.at_pt hV1 hJ' hy.1 hJy).2 ⟨g, Or.inr rfl, hg0, hblc ▸ hRsT⟩).1
  have hy'Rs : y' ∈ spec Rs := (hL.var.gen (hL.normalizedBlowup_properties.var hV1 hJ').1 hRsn).2 ⟨hy'W, hRsd.1⟩
  rw [eq_of_mem_spec_of_dominates hL.base hy'Rs hRsd]
  exact hRsT

theorem boundaryIdeal_eq_span_and_center_mem_spec_of_isCube (hF : CubeTowers.CubeFamilyProperties vk) (hQ : BallFamilies.CubeBlowupLiesOverBlowup vk) (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) (s : IdealSheaf vk A.K) (hs : A.F.IsAdmissibleIdeal A.variety s) (z : B.Point)
    (hz : z ∈ B.F.tube B.variety) (w : A.Point) (y : Subalgebra vk.integer A.K) (y' : Subalgebra vk.integer B.K) (p : A.K) (hzw : IsRestriction i z w)
    (hy : IsCenterOnModel A.F s w y) (hy' : IsCenterOnModel B.F (pullbackIdeal i A.variety s) z y') (hp : A.boundaryIdeal y = span y {p}) :
    B.boundaryIdeal y' = span y' {i p} ∧ y' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a)))) := by
  have hq : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'n : y' ∈ normalizedBlowup (cubeModelSpace i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := hc.X_eq ▸ hy'.1
  obtain ⟨y0, -, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpull⟩ := hQ i ι v N A.F hq A.pp s hs y' hy'n
  obtain ⟨w', -, hzw', -, -, hcen⟩ := (hF.cube_properties A B i ι v N hc).2.2.2.2.2.2.1 z hz
  obtain rfl : w' = w := isRestriction_unique hzw' hzw
  have hdy : Dominates y' (y.map (i.restrictScalars vk.integer)) := hcen s hs y y' hy hy'
  obtain rfl : y = y0 := huniq y hy.1 hdy
  have hpg : span y {p} = span y {g} := hp.symm.trans hπg
  obtain ⟨r, hr, hpr⟩ := mem_span_singleton_iff.1 (hpg ▸ subset_span y {p} rfl)
  obtain ⟨r', hr', hgr⟩ := mem_span_singleton_iff.1 (hpg ▸ subset_span y {g} rfl)
  refine ⟨?_, ?_⟩
  · have e1 : B.boundaryIdeal y' = pullback (cubeModelSpace i A.F.X A.F.π v N) (pullbackIdeal i A.F.X A.F.π) y' := by
      show span y' _ = span y' _
      congr 1
      ext x
      constructor
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, hc.π_eq R hR ▸ hx⟩
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, (hc.π_eq R (hc.X_eq ▸ hR)).symm ▸ hx⟩
    rw [e1, hpull A.F.π]
    change span y' (i '' A.boundaryIdeal y) = _
    rw [hp]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset_span
      rintro x ⟨x0, hx0, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_span_singleton_iff.1 hx0
      rw [map_mul]
      exact mem_span_singleton_iff.2 ⟨i t, hdy.1 ⟨t, ht, rfl⟩, rfl⟩
    · apply span_subset_span_of_subset_span
      rintro x rfl
      exact subset_span y' _ ⟨p, subset_span y _ rfl, rfl⟩
  · have e2 : Algebra.adjoin vk.integer ((y.map (i.restrictScalars vk.integer) : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) =
        Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) := by
      rw [Subalgebra.coe_map]
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x ((hx | hx) | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · exact Algebra.subset_adjoin (Or.inr (Or.inl hx))
        · show i g ^ N a / v a ∈ (Algebra.adjoin vk.integer _ : Subalgebra vk.integer B.K)
          rw [hgr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r' ∈ Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inl ⟨r', hr', rfl⟩)
          have h2 : i p ^ N a / v a ∈ Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪
              (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inr (Or.inr ⟨a, rfl⟩))
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
      · apply Algebra.adjoin_le
        rintro x (hx | hx | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
        · show i p ^ N a / v a ∈ (Algebra.adjoin vk.integer _ : Subalgebra vk.integer B.K)
          rw [hpr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r ∈ Algebra.adjoin vk.integer ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, hr, rfl⟩))
          have h2 : i g ^ N a / v a ∈ Algebra.adjoin vk.integer ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
    have : cubeChartOfGenerator i y g v N = GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (y : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) := by
      unfold cubeChartOfGenerator; rw [e2]
    exact this ▸ hspec

theorem centersOnCubesAndBlowups_of_cubeFamilyProperties (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.CubeFamilyProperties vk) (hC : CubeTowers.LogTaylorCalculus vk) (hQ : BallFamilies.CubeBlowupLiesOverBlowup vk) : CenterMemSpecNormalizationOnCubeAndBlowup vk :=
  ⟨fun A B i ι _ v N hc s hs z hz w y y' p hzw hy hy' hp => boundaryIdeal_eq_span_and_center_mem_spec_of_isCube hF hQ A B i ι v N hc s hs z hz w y y' p hzw hy hy' hp,
   fun A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg => center_mem_spec_adjoin_div_of_idealMul_idealAdd hL hC A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GaussPointsOfCubes
