import Desingularization.SemistableReduction.PolydiscInvariance.CubeCentersAndBlowups
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.mulIdeal_addIdeal_center_mem_spec_adjoin_div (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (w : A.Point)
    (y y' : Subalgebra k A.K) (f g : A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (ha : A.F.IsAdmissibleIdeal A.space a) (hb : A.F.IsAdmissibleIdeal A.space b)
    (hw : w ∈ A.F.tube A.space) (hy : IsCenterOnNormalizedBlowup A.F s w y) (hy' : IsCenterOnNormalizedBlowup A.F (mulIdeal s (addIdeal a b)) w y')
    (hfa : Desingularization.LogRegularModels.pullback A.space a y = Desingularization.LogRegularModels.spanIn y {f}) (hgb : Desingularization.LogRegularModels.pullback A.space b y = Desingularization.LogRegularModels.spanIn y {g}) (hfg : w.v f ≤ w.v g) :
    y' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g}))) := by
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hXo : Desingularization.LogRegularModels.IsOpenSubspace A.space A.space := isOpenSubspace_self hL.var hX
  have hab : Desingularization.LogRegularModels.IsCoherentIdeal A.space (addIdeal a b) := (hL.idls.ops ha.1 hb.1).2.1
  have hsab : Desingularization.LogRegularModels.IsCoherentIdeal A.space (mulIdeal s (addIdeal a b)) := (hL.idls.ops hs.1 hab).1
  have hM : A.F.IsNormalizedBlowupModel A.space := (hL.model.self A.F).1
  have hqab : A.F.IsAdmissibleIdeal A.space (addIdeal a b) := (hL.model.qops hM hXo ha hb).2.1
  have hqs' : A.F.IsAdmissibleIdeal A.space (mulIdeal s (addIdeal a b)) := (hL.model.qops hM hXo hs hqab).1
  obtain ⟨hV1, hmod1, -, -⟩ := hL.normalizedBlowupChartDescription.var hX hs.1
  have hOv : LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space s) A.space := hmod1.1
  have hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space (addIdeal a b)) :=
    (hL.idls.pull_idl hX (isOpenSubspace_self hL.var hV1) hOv hab).1
  have hmul := (hL.nbl2.mul hX hs.1 hab).1
  have hy'W : y' ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space (addIdeal a b)) := hmul ▸ hy'.1
  have hpr : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (mulIdeal s (addIdeal a b))) y' := (hL.normalizedBlowupChartDescription.var hX hsab).2.2.1 y' hy'.1
  have hprs : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s) y' := ((hC.cn.pr_mul hqs' hs hqab hy'.1).1 hpr).1
  have hdom : Desingularization.LogRegularModels.Dominates y' y := (hC.cn.dom hs hqs' hw hy hy').2 hprs
  obtain ⟨R1, hR1, j, -, -, B, -, -, hyR1⟩ := hy.1
  have hly : IsLocalSubalgebra y := hL.valuation_point.cen_loc hy.2
  have hly' : IsLocalSubalgebra y' := hL.valuation_point.cen_loc hy'.2
  have hd1 : Desingularization.LogRegularModels.Dominates y' R1 := dominates_trans hdom hyR1
  have hpa : ∀ (c : Desingularization.LogRegularModels.IdealSheaf k A.K) (t : A.K), Desingularization.LogRegularModels.pullback A.space c y = Desingularization.LogRegularModels.spanIn y {t} → Desingularization.LogRegularModels.pullback A.space c y' = Desingularization.LogRegularModels.spanIn y' {t} := by
    intro c t ht
    rw [hL.idls.pull_at hX hR1 hly' hd1, ← spanIn_spanIn_of_le hdom.1, ← hL.idls.pull_at hX hR1 hly hyR1, ht,
      spanIn_spanIn_of_le hdom.1]
  have hJy : Desingularization.LogRegularModels.pullback A.space (addIdeal a b) y = Desingularization.LogRegularModels.spanIn y {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly ⟨R1, hR1, hyR1⟩).2.1]
    show Desingularization.LogRegularModels.spanIn y (Desingularization.LogRegularModels.pullback A.space a y ∪ Desingularization.LogRegularModels.pullback A.space b y) = _
    rw [hfa, hgb, spanIn_union_spanIn_singleton]
  have hJy' : Desingularization.LogRegularModels.pullback A.space (addIdeal a b) y' = Desingularization.LogRegularModels.spanIn y' {f, g} := by
    rw [(hL.idls.pull_ops (I := a) (J := b) hX hly' ⟨R1, hR1, hd1⟩).2.1]
    show Desingularization.LogRegularModels.spanIn y' (Desingularization.LogRegularModels.pullback A.space a y' ∪ Desingularization.LogRegularModels.pullback A.space b y') = _
    rw [hpa a f hfa, hpa b g hgb, spanIn_union_spanIn_singleton]
  have hne : ∀ (c : Desingularization.LogRegularModels.IdealSheaf k A.K) (t : A.K), Desingularization.LogRegularModels.IsCoherentIdeal A.space c → Desingularization.LogRegularModels.pullback A.space c y = Desingularization.LogRegularModels.spanIn y {t} → t ≠ 0 := by
    intro c t hc ht ht0
    obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isCoherentIdeal hL.var hL.idls hX hc hR1
    have : x ∈ Desingularization.LogRegularModels.spanIn y {t} := by
      rw [← ht, hL.idls.pull_at hX hR1 hly hyR1]; exact subset_spanIn y _ hx
    obtain ⟨r, -, rfl⟩ := mem_spanIn_singleton.1 this
    exact hx0 (by rw [ht0, mul_zero])
  have hf0 : f ≠ 0 := hne a f ha.1 hfa
  have hg0 : g ≠ 0 := hne b g hb.1 hgb
  have hfy : f ∈ y := by
    have h1 : f ∈ Desingularization.LogRegularModels.spanIn y {f} := subset_spanIn y _ rfl
    rw [← hfa, hL.idls.pull_at hX hR1 hly hyR1] at h1
    exact spanIn_subset_of_subset (fun x hx => hyR1.1 ((hL.idls.at_pt hXo ha.1 hR1).1 hx)) h1
  have hpos : 0 < w.v f := by
    have h0 := hL.model.pos hM hXo ha.1 ha.2.2 hw
    rw [← hL.valuation_point.norm_pull hX hV1 hOv ha.1 ⟨y, hy.1, hy.2⟩] at h0
    obtain ⟨⟨t, ht, he⟩, -⟩ := hL.valuation_point.norm (J := Desingularization.LogRegularModels.pullback A.space a) hV1 hy.1 hy.2 (Set.finite_singleton f)
      (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 hfy) hfa
    rw [Set.mem_singleton_iff.1 ht] at he
    rwa [he] at h0
  have hfgy' : f / g ∈ y' := by
    obtain ⟨t0, hprinc⟩ := (hL.normalizedBlowupChartDescription.var hV1 hJ').2.2.1 y' hy'W
    rw [hL.idls.pull_pull hX hV1 hOv hly' ⟨y, hy.1, hdom⟩, hJy'] at hprinc
    have ht00 : t0 ≠ 0 := by
      rintro rfl
      have : g ∈ Desingularization.LogRegularModels.spanIn y' {(0 : A.K)} := hprinc ▸ subset_spanIn y' _ (Or.inr rfl)
      obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.1 this
      exact hg0 (by rw [hr, mul_zero])
    obtain ⟨t, ht, -, hspan⟩ := hL.base.gen_of_princ hly' ht00 hprinc
    rcases ht with rfl | rfl
    · have : g ∈ Desingularization.LogRegularModels.spanIn y' {t} := hspan ▸ subset_spanIn y' _ (Or.inr rfl)
      obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.1 this
      have hrU : Desingularization.LogRegularModels.IsUnitIn y' r := by
        by_contra hc
        have hlt := ((hy'.2.2 r hr).2).2 hc
        have hm := w.mul r (hy'.2.1 hr) t (hy'.2.1 (hdom.1 hfy))
        rw [← hre] at hm
        have h0 := w.nonneg r
        nlinarith
      have : t / g = r⁻¹ := by rw [hre, div_mul_cancel_right₀ hf0]
      rw [this]; exact hrU.2.2
    · have : f ∈ Desingularization.LogRegularModels.spanIn y' {t} := hspan ▸ subset_spanIn y' _ (Or.inl rfl)
      obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.1 this
      rw [hre, mul_div_cancel_right₀ _ hg0]; exact hr
  set T := Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((y : Set A.K) ∪ {f / g})) with hT
  have hn' : IsNormal y' := isNormal_of_mem_isNormalVariety hL.base hL.var ((hL.normalizedBlowupChartDescription.var hV1 hJ').1) hy'W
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
  have hRsn : Rs ∈ Desingularization.LogRegularModels.normalizedBlowup (Desingularization.LogRegularModels.normalizedBlowup A.space s) (Desingularization.LogRegularModels.pullback A.space (addIdeal a b)) :=
    ((hL.normalizedBlowupChartDescription.at_pt hV1 hJ' hy.1 hJy).2 ⟨g, Or.inr rfl, hg0, hblc ▸ hRsT⟩).1
  have hy'Rs : y' ∈ Desingularization.LogRegularModels.spec Rs := (hL.var.gen (hL.normalizedBlowupChartDescription.var hV1 hJ').1 hRsn).2 ⟨hy'W, hRsd.1⟩
  rw [eq_of_mem_spec_of_dominates hL.base hy'Rs hRsd]
  exact hRsT

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isCube_center_mem_spec_adjoin (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hQ : BallFamilies.CubeBlowupLiesOverBlowup k) (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (z : B.Point)
    (hz : z ∈ B.F.tube B.space) (w : A.Point) (y : Subalgebra k A.K) (y' : Subalgebra k B.K) (p : A.K) (hzw : IsRestriction i z w)
    (hy : IsCenterOnNormalizedBlowup A.F s w y) (hy' : IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) z y') (hp : A.uniformizerIdeal y = Desingularization.LogRegularModels.spanIn y {p}) :
    B.uniformizerIdeal y' = Desingularization.LogRegularModels.spanIn y' {i p} ∧ y' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a)))) := by
  have hq : IsCubeVariables i v N := ⟨hc.pos, hc.indep, hc.gen⟩
  have hy'n : y' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i A.F.X A.F.π v N) (pullAlong i A.F.X s) := hc.X_eq ▸ hy'.1
  obtain ⟨y0, -, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpull⟩ := hQ i ι v N A.F hq A.pp s hs y' hy'n
  obtain ⟨w', -, hzw', -, -, hcen⟩ := (hF.cubeProperties A B i ι v N hc).2.2.2.2.2.2.1 z hz
  obtain rfl : w' = w := eq_of_isRestriction hzw' hzw
  have hdy : Desingularization.LogRegularModels.Dominates y' (y.map i) := hcen s hs y y' hy hy'
  obtain rfl : y = y0 := huniq y hy.1 hdy
  have hpg : Desingularization.LogRegularModels.spanIn y {p} = Desingularization.LogRegularModels.spanIn y {g} := hp.symm.trans hπg
  obtain ⟨r, hr, hpr⟩ := mem_spanIn_singleton.1 (hpg ▸ subset_spanIn y {p} rfl)
  obtain ⟨r', hr', hgr⟩ := mem_spanIn_singleton.1 (hpg ▸ subset_spanIn y {g} rfl)
  refine ⟨?_, ?_⟩
  · have e1 : B.uniformizerIdeal y' = Desingularization.LogRegularModels.pullback (cubeExtensionSpace i A.F.X A.F.π v N) (pullAlong i A.F.X A.F.π) y' := by
      show Desingularization.LogRegularModels.spanIn y' _ = Desingularization.LogRegularModels.spanIn y' _
      congr 1
      ext x
      constructor
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, hc.π_eq R hR ▸ hx⟩
      · rintro ⟨R, hR, hd, hx⟩
        exact ⟨R, hc.X_eq ▸ hR, hd, (hc.π_eq R (hc.X_eq ▸ hR)).symm ▸ hx⟩
    rw [e1, hpull A.F.π]
    change Desingularization.LogRegularModels.spanIn y' (i '' A.uniformizerIdeal y) = _
    rw [hp]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_subset
      rintro x ⟨x0, hx0, rfl⟩
      obtain ⟨t, ht, rfl⟩ := mem_spanIn_singleton.1 hx0
      rw [map_mul]
      exact mem_spanIn_singleton.2 ⟨i t, hdy.1 ⟨t, ht, rfl⟩, rfl⟩
    · apply spanIn_subset_spanIn_of_subset
      rintro x rfl
      exact subset_spanIn y' _ ⟨p, subset_spanIn y _ rfl, rfl⟩
  · have e2 : Algebra.adjoin k ((y.map i : Set B.K) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) =
        Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) := by
      rw [Subalgebra.coe_map]
      apply le_antisymm
      · apply Algebra.adjoin_le
        rintro x ((hx | hx) | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · exact Algebra.subset_adjoin (Or.inr (Or.inl hx))
        · show i g ^ N a / v a ∈ (Algebra.adjoin k _ : Subalgebra k B.K)
          rw [hgr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r' ∈ Algebra.adjoin k (i '' (y : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inl ⟨r', hr', rfl⟩)
          have h2 : i p ^ N a / v a ∈ Algebra.adjoin k (i '' (y : Set A.K) ∪
              (Set.range v ∪ Set.range fun a => i p ^ N a / v a)) :=
            Algebra.subset_adjoin (Or.inr (Or.inr ⟨a, rfl⟩))
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
      · apply Algebra.adjoin_le
        rintro x (hx | hx | ⟨a, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl (Or.inl hx))
        · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
        · show i p ^ N a / v a ∈ (Algebra.adjoin k _ : Subalgebra k B.K)
          rw [hpr, map_mul, mul_pow, mul_div_assoc]
          have h1 : i r ∈ Algebra.adjoin k ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inl (Or.inl ⟨r, hr, rfl⟩))
          have h2 : i g ^ N a / v a ∈ Algebra.adjoin k ((i '' (y : Set A.K)) ∪ Set.range v ∪
              Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
          exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _) h2
    have : cubeChartOfGenerator i y g v N = Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (y : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) := by
      unfold cubeChartOfGenerator; rw [e2]
    exact this ▸ hspec

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.centersOnCubesAndBlowups_of_normCalculus (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hQ : BallFamilies.CubeBlowupLiesOverBlowup k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k :=
  ⟨fun A B i ι _ v N hc s hs z hz w y y' p hzw hy hy' hp => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.isCube_center_mem_spec_adjoin hF hQ A B i ι v N hc s hs z hz w y y' p hzw hy hy' hp,
   fun A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints.mulIdeal_addIdeal_center_mem_spec_adjoin_div hL hC A s a b w y y' f g hs ha hb hw hy hy' hfa hgb hfg⟩

end Desingularization.SemistableReduction.CubeTranslations.CubeGaussPoints
