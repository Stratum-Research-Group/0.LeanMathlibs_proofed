import Desingularization.SemistableReduction.CubeCharts.CubeModelRadii
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.ScaledDeformations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_radii_isCubeModel_of_isGaussExtension (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hFC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hFL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (hQ : CubePointLiesOverUniquePoint k) (hG : GaussExtensionProperties k)
    (hR : RegularChartLogCoordCorrespondence k) (hCC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentersOnCubesAndBlowups k) (hMA : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.StableIdealOfPreservedIdeal k) (hTK : PreservedByTorusOfBasisTori k) (hGC : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeGaussPoints k)
    (hNormalizeLocalRingTrans : NormalizeLocalRingTrans k) (hVA : VarsMapAppend k) (hCancel : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCubeOfComp k) {n : ℕ} (hDirConclInvariantBall : DirectionConclusionOfInvariantBall k n) (hDirConclNotInvariantBall : DirectionConclusionOfNotInvariantBall k n)
    {A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point} {Ξ : Desingularization.LogRegularModels.IdealSheaf k Ac.K}
    {J₀ : Desingularization.LogRegularModels.IdealSheaf k A₀.K} {Q : Set (ι → ℝ)} (hn : A₀.effectiveDim ≤ n) (hIn : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q)
    (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q) {A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point)
    (hc₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1)) (hg₁ : IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁)
    (hD : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeTranslationData X J₀ A₁ i₁ v η₁)
    (hlift : ∀ (K' : Type u) [Field K'] [Algebra k K'] (j : A₀.K →ₐ[k] K') (w : X.Γ × ι → K'),
      AlgebraicIndependent j.fieldRange w → ∃ i : A₁.K →ₐ[k] K', (∀ f, i (i₁ f) = j f) ∧ ∀ a, i (v a) = w a) :
    ∃ (υ : Type) (_ : Fintype υ) (N : υ → ℕ) (c : υ → ℝ),
      (∀ a, 0 < N a ∧ Real.exp (-(N a : ℝ)) < c a ∧ c a < 1) ∧
      ∀ (AU : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (iU : A₀.K →ₐ[k] AU.K) (u : υ → AU.K) (η' : AU.Point), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ AU iU u N →
        IsGaussExtension iU u c η η' → _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsCubeModel X J₀ AU iU u c η' := by
  classical
  obtain ⟨s, R, p₀, j, K₀, χ, l, P, σ, α, em, κ, τ, q, hs, hRcn, hπR, hw, hlP, hJ₀, hJd, htr, hAxIn, hχ, hK₀, hκ⟩ := hD
  have hOut : DirectionConclusion η₁ R P (p₀ * ∏ a, v a) σ α (fun γ a => a ∈ Set.range (em γ)) X.D := by
    have htr' : Algebra.trdeg k K₀ ≤ n := htr.trans (by exact_mod_cast hn)
    by_cases hfix : ∃ r, 0 < r ∧ IsInvariantUnderPolydisc η₁ (fun _ => r) q
    · exact hDirConclInvariantBall K₀ χ η₁ R P _ X.Γ σ α _ X.D X.m τ q hAxIn htr' hfix
    · exact hDirConclNotInvariantBall K₀ χ η₁ R P _ X.Γ σ α _ X.D X.m τ q hAxIn htr' (fun r hr h => hfix ⟨r, hr, h⟩)
  obtain ⟨sN, M, cs, ℓ, Fz, B₀, hcs, hB₀, hFz, hAx⟩ := hOut
  choose Nr hNr using fun b => exists_pos_nat_exp_neg_lt (hcs b).1
  have hr : ∀ a : X.Γ × ι, Real.exp (-1) < X.r a.1 a.2 ∧ X.r a.1 a.2 < 1 := fun a =>
    hIn.rng _ (X.cell a.1).1 a.2
  refine ⟨(X.Γ × ι) ⊕ Fin sN, inferInstance, Sum.elim (fun _ => 1) Nr, Sum.elim (fun a => X.r a.1 a.2) cs, ?_, ?_⟩
  · rintro (a | b)
    · exact ⟨one_pos, by simpa using (hr a).1, (hr a).2⟩
    · exact ⟨(hNr b).1, (hNr b).2, (hcs b).2⟩
  intro AU iU u η' hcU hgU
  set cU : (X.Γ × ι) ⊕ Fin sN → ℝ := Sum.elim (fun a => X.r a.1 a.2) cs with hcU_def
  set NU : (X.Γ × ι) ⊕ Fin sN → ℕ := Sum.elim (fun _ => 1) Nr with hNU_def
  set v' : Fin sN → AU.K := fun b => u (Sum.inr b) with hv'_def
  obtain ⟨i, hi1, hiv⟩ := hlift AU.K iU (fun a => u (Sum.inl a)) (hcU.indep.comp Sum.inl Sum.inl_injective)
  have hiU : i.comp i₁ = iU := AlgHom.ext hi1
  have hcU' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ AU (i.comp i₁) u NU := by rw [hiU]; exact hcU
  have hc' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₁ AU i v' Nr := hCancel A₀ A₁ AU i₁ i (X.Γ × ι) (Fin sN) _ (Equiv.refl _) v u NU hc₁ hcU' hiv
  have hv₁ : IsPureTranscendentalExtension i₁ v := ⟨hc₁.indep, hc₁.gen⟩
  have hv' : IsPureTranscendentalExtension i v' := ⟨hc'.indep, hc'.gen⟩
  have hpos : ∀ a, 0 < cU a := by
    rintro (a | b)
    · exact lt_trans (Real.exp_pos _) (hr a).1
    · exact (hcs b).1
  have hg' : IsGaussExtension i v' cs η₁ η' :=
    ((hG.trans (Equiv.refl _) hv₁ hv' (fun a => (hiv a).symm) (fun a => rfl) hpos).2 hg₁).2
      (by rw [hiU]; exact hgU)
  have hη't : η' ∈ AU.F.tube AU.space := by
    refine ((hGC A₀ AU iU _ u NU hcU).2 η η' cU hIn.mem.1 (fun a => ⟨?_, ?_⟩) hgU).1
    · have hnm : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hIn.mem.2
      rw [hnm, ← Real.exp_nat_mul]
      rcases a with a | b
      · show Real.exp (((1 : ℕ) : ℝ) * -1) ≤ X.r a.1 a.2
        simpa using (hr a).1.le
      · show Real.exp (((Nr b : ℕ) : ℝ) * -1) ≤ cs b
        rw [mul_neg_one]; exact (hNr b).2.le
    · rcases a with a | b
      · exact (hr a).2.le
      · exact (hcs b).2.le
  have hCF' := hFL.cubeProperties A₁ AU i (Fin sN) v' Nr hc'
  have hCFU := hFL.cubeProperties A₀ AU iU _ u NU hcU
  have hst₁ : AU.IsStable (pullAlong i A₁.space s) := hCF'.2.2.2.1 s hs
  obtain ⟨y', hy'cn, -⟩ := hC.cn.ex hst₁.1 hη't
  obtain ⟨hπy', hy'sp⟩ := hCC.1 A₁ AU i (Fin sN) v' Nr hc' s hs.1 η' hη't η₁ R y' p₀ hg'.1 hRcn hy'cn hπR
  obtain ⟨R₀, hR₀, hy'R₀, hcR₀⟩ := exists_dominates_hasCenter_of_mem_normalizedBlowup hy'cn.1 hy'cn.2
  obtain ⟨R₁, hR₁, hRR₁, hcR₁⟩ := exists_dominates_hasCenter_of_mem_normalizedBlowup hRcn.1 hRcn.2
  obtain ⟨R₁', hR₁', -, hloc₀, hdom₀, hc₁', -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_hasCenter_under_of_isCube hL hQ hc' hg'.1 hR₀ hcR₀
  obtain rfl : R₁ = R₁' := (hL.valuation_point.cen_uniq A₁.F.var hR₁' hR₁ hc₁' hcR₁).symm
  obtain ⟨R₃, hR₃, hd₃, -, -, hc₃, hpull₃, hdiv₃⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_hasCenter_under_of_isCube hL hQ hc₁ hg₁.1 hR₁ hcR₁
  obtain ⟨g₀, hg₀⟩ := A₀.pp R₃ hR₃
  set P₁ : A₁.K := p₀ * ∏ a, v a with hP₁
  have hPR : P₁ ∈ R := hAxIn.data.p_mem.1
  have hPne : P₁ ≠ 0 := hAxIn.data.p_unit.2.1
  have hp₀ne : p₀ ≠ 0 := left_ne_zero_of_mul hPne
  have hvR : ∀ a, v a ∈ R := fun a => hRR₁.1 (hdiv₃ g₀ hg₀ a).1
  have hvne : ∀ a, v a ≠ 0 := fun a => (hdiv₃ g₀ hg₀ a).2.1
  have hRloc : BirationalAlgebra.IsLocalSubalgebra R := hL.valuation_point.cen_loc hRcn.2
  have hπR1 : A₁.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {i₁ g₀} := by
    show Desingularization.LogRegularModels.pullback A₁.F.X A₁.F.π R = _
    rw [hL.idls.pull_at A₁.F.var hR₁ hRloc hRR₁, hc₁.π_eq R₁ hR₁, hpull₃, hg₀, spanIn_spanIn_of_le hRR₁.1,
      spanIn_image_spanIn i₁ (fun x hx => hRR₁.1 (hd₃.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩))), Set.image_singleton]
  have hRcn_p₀ : p₀ ∈ R := by
    have : p₀ ∈ Desingularization.LogRegularModels.spanIn R {p₀} := mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩
    rw [← hπR] at this
    have hπsub : A₁.F.π R₁ ⊆ R := fun x hx =>
      hRR₁.1 ((hL.idls.at_pt ⟨subset_rfl, fun R hR => hL.var.pt A₁.F.var hR⟩ A₁.F.idl hR₁).1 hx)
    have e : A₁.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R (A₁.F.π R₁) := hL.idls.pull_at A₁.F.var hR₁ (hL.valuation_point.cen_loc hRcn.2) hRR₁
    rw [e] at this
    exact spanIn_subset_of_subset hπsub this
  have hp₀div : ∀ a, p₀ / v a ∈ R := by
    intro a
    have h1 : p₀ ∈ Desingularization.LogRegularModels.spanIn R {i₁ g₀} := by
      rw [← hπR1, hπR]; exact mem_spanIn_singleton_iff.2 ⟨1, R.one_mem, by simp⟩
    obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton_iff.1 h1
    have h2 := (hdiv₃ g₀ hg₀ a).2.2
    rw [pow_one] at h2
    rw [hre, mul_div_assoc]
    exact R.mul_mem hr (hRR₁.1 h2)
  have hy'sub := subset_of_mem_spec_normalization_adjoin hL.base hy'sp
  have hy'loc : BirationalAlgebra.IsLocalSubalgebra y' := hL.valuation_point.cen_loc hy'cn.2
  have hv'ne : ∀ b, v' b ≠ 0 := fun b => ((hCF'.2.2.2.2.2.1 b).2 R₀ hR₀).2.1
  set W : AU.K := ∏ a : X.Γ × ι, u (Sum.inl a) with hW
  have hiP : i P₁ = i p₀ * W := by
    rw [hP₁, map_mul, map_prod]; simp only [hiv]; rfl
  set bI : Desingularization.LogRegularModels.IdealSheaf k AU.K := powIdeal (mulIdeal AU.F.π (principalIdeal (k := k) W)) M with hbI_def
  have hbI : AU.IsStable bI := by
    have h1 : AU.IsStable (principalIdeal (k := k) W) := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.isStable_principalIdeal_prod hC AU Finset.univ (fun a => u (Sum.inl a))
      (fun a => (hCFU.2.2.2.2.2.1 (Sum.inl a)).1)
    exact ((hC.see.st AU).2.2 _ _ ((hC.see.st AU).2.2 _ _ (hC.see.st AU).2.1 h1).1 (hC.see.st AU).2.1).2.2 M
  have hbg : ∀ S : Subalgebra k AU.K, BirationalAlgebra.IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R₀ → y' ≤ S → Desingularization.LogRegularModels.pullback AU.space bI S = Desingularization.LogRegularModels.spanIn S {(i P₁) ^ M} := by
    intro S hS hd hle
    have hops := hL.idls.pull_ops (I := mulIdeal AU.F.π (principalIdeal (k := k) W)) (J := AU.F.π) AU.F.var hS ⟨R₀, hR₀, hd⟩
    have hops2 := hL.idls.pull_ops (I := AU.F.π) (J := principalIdeal W) AU.F.var hS ⟨R₀, hR₀, hd⟩
    have hpπ : Desingularization.LogRegularModels.pullback AU.space AU.F.π S = Desingularization.LogRegularModels.spanIn S {i p₀} := by
      rw [pullback_eq_spanIn_pullback_of_le hL.idls AU.F.var AU.F.π hR₀ hy'loc hS hy'R₀ hd hle]
      have : Desingularization.LogRegularModels.pullback AU.space AU.F.π y' = Desingularization.LogRegularModels.spanIn y' {i p₀} := hπy'
      rw [this, spanIn_spanIn_of_le hle]
    have hpW : Desingularization.LogRegularModels.pullback AU.space (principalIdeal (k := k) W) S = Desingularization.LogRegularModels.spanIn S {W} := pullback_principalIdeal hL.idls AU.F.var W hR₀ hS hd
    have hPi : Desingularization.LogRegularModels.pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W)) S = Desingularization.LogRegularModels.spanIn S {i P₁} := by
      rw [hops2.1]
      have e : mulIdeal (Desingularization.LogRegularModels.pullback AU.space AU.F.π) (Desingularization.LogRegularModels.pullback AU.space (principalIdeal (k := k) W)) S =
          Desingularization.LogRegularModels.spanIn S {f | ∃ a ∈ Desingularization.LogRegularModels.pullback AU.space AU.F.π S, ∃ b ∈ Desingularization.LogRegularModels.pullback AU.space (principalIdeal (k := k) W) S, f = a * b} := rfl
      rw [e, hpπ, hpW, spanIn_mul_spanIn_singleton, ← hiP]
    rw [hbI_def, hops.2.2 M]
    have e : powIdeal (Desingularization.LogRegularModels.pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W))) M S =
        ((Submodule.span S (Desingularization.LogRegularModels.pullback AU.space (mulIdeal AU.F.π (principalIdeal (k := k) W)) S) ^ M : Submodule S AU.K) : Set AU.K) := rfl
    rw [e, hPi, spanIn_singleton_pow]
  have hiPη : i P₁ ∈ η'.R := by
    have : P₁ ∈ η₁.R := hRcn.2.1 hPR
    rw [hg'.1.1] at this; exact this
  have hvle : ∀ b : {b // b ∈ B₀}, η'.v (v' b.1) ≤ η'.v ((i P₁) ^ M) := by
    rintro ⟨b, hb⟩
    rw [hg'.2.2.1 b, seminormPoint_apply_pow η' hiPη M, ← hg'.1.2]
    exact hB₀ b hb
  obtain ⟨s', R', hs', hR'cn, hy'R', hR'sp⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_isStable_isModelCenter_mem_spec_adjoin_div hC hL hCC hNormalizeLocalRingTrans AU hη't hR₀ hcR₀ bI _ hbI hbg
    (fun b : {b // b ∈ B₀} => principalIdeal (v' b.1)) (fun b => v' b.1) (fun b => (hCF'.2.2.2.2.2.1 b.1).1)
    (fun b S hS hd => pullback_principalIdeal hL.idls AU.F.var _ hR₀ hS hd) hvle
    (Finset.univ : Finset {b // b ∈ B₀}).toList _ y' _ hst₁ hy'cn le_rfl hy'sp
  set L := (Finset.univ : Finset {b // b ∈ B₀}).toList with hL_def
  set E : Set AU.K := (Set.range v' ∪ Set.range fun b => i p₀ ^ Nr b / v' b) ∪
    {x | ∃ b ∈ L, x = v' b.1 / (i P₁) ^ M} with hE_def
  have hR'sp' : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k (i '' (R : Set A₁.K) ∪ E))) := by
    rw [hE_def, ← Set.union_assoc]; exact hR'sp
  have hR'sub := subset_of_mem_spec_normalization_adjoin hL.base hR'sp'
  have hEfin : E.Finite := by
    refine ((Set.finite_range _).union (Set.finite_range _)).union ?_
    refine (Set.finite_range fun b : {b // b ∈ B₀} => v' b.1 / (i P₁) ^ M).subset ?_
    rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  have hmono1 : (1 : A₁.K) ∈ Desingularization.LogRegularModels.monomials (principalIdeal P₁) R :=
    (mem_monomials_principalIdeal_iff hPR).2 ⟨R.one_mem, one_ne_zero, mem_radical_singleton_iff.2 ⟨hPR, 1, P₁, hPR, by simp⟩⟩
  have hform : ∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials (principalIdeal P₁) R, ∃ b ∈ Desingularization.LogRegularModels.monomials (principalIdeal P₁) R, ∃ n : Fin sN → ℤ,
      e = i a / i b * ∏ t, v' t ^ n t := by
    rintro e ((⟨b, rfl⟩ | ⟨b, rfl⟩) | ⟨b, -, rfl⟩)
    · exact ⟨1, hmono1, 1, hmono1, Pi.single b 1, by rw [prod_zpow_pi_single]; simp⟩
    · refine ⟨p₀ ^ Nr b, (mem_monomials_principalIdeal_iff hPR).2 ⟨R.pow_mem hRcn_p₀ _, pow_ne_zero _ hp₀ne, ?_⟩, 1, hmono1,
        Pi.single b (-1), by rw [prod_zpow_pi_single]; simp [div_eq_mul_inv]⟩
      refine mem_radical_singleton_iff.2 ⟨hPR, Nr b, (∏ a, v a) ^ Nr b, R.pow_mem (R.prod_mem fun a _ => hvR a) _, ?_⟩
      rw [hP₁, mul_pow, mul_comm]
    · refine ⟨1, hmono1, P₁ ^ M, (mem_monomials_principalIdeal_iff hPR).2 ⟨R.pow_mem hPR _, pow_ne_zero _ hPne, ?_⟩,
        Pi.single b.1 1, by rw [prod_zpow_pi_single]; simp [map_pow, div_eq_mul_inv, mul_comm]⟩
      exact mem_radical_singleton_iff.2 ⟨hPR, M, 1, R.one_mem, by simp⟩
  have hR'pt : IsPoint R' := by
    obtain ⟨A, hA, hRA, -⟩ := hL.var.pt (hL.normalizedBlowupChartDescription.var AU.F.var hs'.1.1).1 hR'cn.1
    exact ⟨A, hA, hRA⟩
  have hB₀R' : ∀ b ∈ B₀, v' b / i P₁ ^ M ∈ R' := fun b hb =>
    hR'sub (Or.inr (Or.inr ⟨⟨b, hb⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩))
  obtain ⟨T, jj, C, hTfin, hTR', hjT, hj0, ⟨nP, hnP⟩, hCsp, hmono, hkP, hkV, hax⟩ :=
    hAx AU.K i v' η' R' E hv' hg' hEfin (Set.subset_union_left.trans Set.subset_union_left) hform hR'pt hR'sp'
      hR'cn.2 hB₀R'
  have hR'loc : BirationalAlgebra.IsLocalSubalgebra R' := hL.valuation_point.cen_loc hR'cn.2
  have hR'z : R' ≤ C.R := fun x hx =>
    le_of_mem_spec hL.base hCsp (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
  have hzR' : Desingularization.LogRegularModels.Dominates C.R R' := dominates_of_hasCenter_of_le hR'cn.2 C.cen hR'z
  obtain ⟨R₀'', hR₀'', hR'R₀, hc₀''⟩ := exists_dominates_hasCenter_of_mem_normalizedBlowup hR'cn.1 hR'cn.2
  obtain rfl : R₀ = R₀'' := hL.valuation_point.cen_uniq AU.F.var hR₀ hR₀'' hcR₀ hc₀''
  have hzR₀ : Desingularization.LogRegularModels.Dominates C.R R₀ := dominates_trans hR'R₀ hzR'
  have hzloc : BirationalAlgebra.IsLocalSubalgebra C.R := hL.valuation_point.cen_loc C.cen
  have hy'z : y' ≤ C.R := hy'R'.trans hR'z
  have hπ_at : ∀ S : Subalgebra k AU.K, BirationalAlgebra.IsLocalSubalgebra S → Desingularization.LogRegularModels.Dominates S R₀ → y' ≤ S → AU.uniformizerIdeal S = Desingularization.LogRegularModels.spanIn S {i p₀} := by
    intro S hS hd hle
    show Desingularization.LogRegularModels.pullback AU.space AU.F.π S = _
    rw [pullback_eq_spanIn_pullback_of_le hL.idls AU.F.var AU.F.π hR₀ hy'loc hS hy'R₀ hd hle]
    have : Desingularization.LogRegularModels.pullback AU.space AU.F.π y' = Desingularization.LogRegularModels.spanIn y' {i p₀} := hπy'
    rw [this, spanIn_spanIn_of_le hle]
  have hπR' := hπ_at R' hR'loc hR'R₀ hy'R'
  have hπz := hπ_at C.R hzloc hzR₀ hy'z
  set Pf : AU.K := i P₁ * ∏ t, v' t with hPf
  have hiR : ∀ x ∈ R, i x ∈ R' := fun x hx => hR'sub (Or.inl ⟨x, hx, rfl⟩)
  have hv'R' : ∀ b, v' b ∈ R' := fun b => hR'sub (Or.inr (Or.inl (Or.inl ⟨b, rfl⟩)))
  have hdivR' : ∀ b, i p₀ ^ Nr b / v' b ∈ R' := fun b => hR'sub (Or.inr (Or.inl (Or.inr ⟨b, rfl⟩)))
  have hPfR' : Pf ∈ R' := R'.mul_mem (hiR _ hPR) (R'.prod_mem fun b _ => hv'R' b)
  have hivne : ∀ a, i (v a) ≠ 0 := fun a => (map_ne_zero i).2 (hvne a)
  set r₀ : AU.K := (∏ a, i (p₀ / v a)) * ∏ b, (i p₀ ^ Nr b / v' b) with hr₀
  have hr₀R' : r₀ ∈ R' :=
    R'.mul_mem (R'.prod_mem fun a _ => hiR _ (hp₀div a)) (R'.prod_mem fun b _ => hdivR' b)
  set mm : ℕ := 1 + Fintype.card (X.Γ × ι) + ∑ b, Nr b with hmm
  have hpow : i p₀ ^ mm = r₀ * Pf := by
    have h1 : (∏ a, i (p₀ / v a)) * ∏ a, i (v a) = i p₀ ^ Fintype.card (X.Γ × ι) := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [map_div₀, div_mul_cancel₀ _ (hivne _)]
      rw [Finset.prod_const, Finset.card_univ]
    have h2 : (∏ b, (i p₀ ^ Nr b / v' b)) * ∏ b, v' b = i p₀ ^ ∑ b, Nr b := by
      rw [← Finset.prod_mul_distrib]
      simp_rw [div_mul_cancel₀ _ (hv'ne _)]
      rw [Finset.prod_pow_eq_pow_sum]
    have h3 : i P₁ = i p₀ * ∏ a, i (v a) := by rw [hP₁, map_mul, map_prod]
    rw [hr₀, hPf, h3, hmm, pow_add, pow_add, pow_one, ← h1, ← h2]
    ring
  have hPfz : Pf ∈ C.R := hR'z hPfR'
  have hPfne : Pf ≠ 0 := mul_ne_zero ((map_ne_zero i).2 hPne) (Finset.prod_ne_zero_iff.2 fun b _ => hv'ne b)
  have hgz : i p₀ ∈ C.R := hR'z (hiR _ hRcn_p₀)
  have hxR := prod_monomialCoord_mem_ring hR C
  have hg1 : i p₀ ∈ Desingularization.LogRegularModels.radical C.R {∏ t, C.x t} := by
    have hxm : ∏ t, C.x t ∈ Desingularization.LogRegularModels.monomials (principalIdeal Pf) C.R := (hmono _ hxR).2 (by simpa using isMonomial_prod_monomialCoord_pow hR C (fun _ => 1))
    have h1 := ((mem_monomials_principalIdeal_iff hPfz).1 hxm).2.2
    exact mem_radical_singleton_trans (mem_radical_singleton_iff.2 ⟨hgz, mm, r₀, hR'z hr₀R', hpow⟩) h1
  have hg2 : ∏ t, C.x t ∈ Desingularization.LogRegularModels.radical C.R {i p₀} := by
    have hPm : Pf ∈ Desingularization.LogRegularModels.monomials (principalIdeal Pf) C.R := (mem_monomials_principalIdeal_iff hPfz).2 ⟨hPfz, hPfne, self_mem_radical_singleton hPfz⟩
    have h1 := ((hR.mon C).2.1 _ hPfz).1 ((hmono _ hPfz).1 hPm)
    have h2 := ((mem_monomials_principalIdeal_iff hxR).1 h1).2.2
    refine mem_radical_singleton_trans h2 (mem_radical_singleton_iff.2 ⟨hPfz, 1, (∏ a, i (v a)) * ∏ t, v' t, ?_, ?_⟩)
    · exact hR'z (R'.mul_mem (R'.prod_mem fun a _ => hiR _ (hvR a)) (R'.prod_mem fun b _ => hv'R' b))
    · rw [pow_one, hPf, hP₁, map_mul, map_prod]; ring
  obtain ⟨l', hw', hind⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.exists_isPresentationWordAt_of_isCube hFC.chainProperties hc' hw hR₁ hRloc hRR₁ hR₀ hloc₀ hdom₀ hR'loc hR'R₀
  have hkeeps : ∀ q' ∈ AU.c.tor :: l', PreservesCoeffs q'.τ (Desingularization.LogRegularModels.spanIn R' T) := by
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.preservesCoeffs_torus_of_isCube hTK hVA hG hFC.hDeformationExtension hc' K₀ χ hAxIn.data.vars hK₀ hχ P hAxIn.data.exists_torus R' T
        (fun q hq τ' h => (hkP q hq τ' h).1) (fun b τ' h => (hkV b τ' h).1)
    · obtain ⟨q, hq, hi⟩ := forall₂_exists_mem_left_of_mem_right hind hq'
      obtain ⟨τ', hext, hk⟩ := exists_extendsFixing_of_inducesFixing hi
      exact hk _ (hkP q (hlP q hq) τ' hext).1
  have hpowT : ∃ n : ℕ, i p₀ ^ n ∈ Desingularization.LogRegularModels.spanIn R' T := by
    refine ⟨mm * nP, ?_⟩
    rw [pow_mul, hpow, mul_pow]
    exact Submodule.smul_mem (Submodule.span R' T) (⟨r₀ ^ nP, R'.pow_mem hr₀R' nP⟩ : R')
      (Submodule.subset_span hnP)
  obtain ⟨I, hI, hzI⟩ := hMA AU s' R' C.R (AU.c.tor :: l') T jj (i p₀) hs' hR'cn.1 hw' hTfin hTR' hπR' hpowT
    hkeeps hjT hj0 hCsp hzR'
  have hRz : ∀ x ∈ R, i x ∈ C.R := fun x hx => hR'z (hiR x hx)
  unfold _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsCubeModel
  refine ⟨I, C.R, hI, ⟨hzI, C.cen⟩, isLogRegular_of_eq_spanIn hR C hπz hg1 hg2,
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.principal_pullback_of_principal_pullback hL hQ hi1 hc₁ hcU hg₁.1 hgU.1 hR₁ hRR₁ hRcn.2 hR₀ hzR₀ C.cen hRz J₀ hJ₀,
    fun d hd => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.principal_pullback_of_principal_pullback hL hQ hi1 hc₁ hcU hg₁.1 hgU.1 hR₁ hRR₁ hRcn.2 hR₀ hzR₀ C.cen hRz _ (hJd d hd),
    fun γ => ?_⟩
  exact _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeModel.preservesChart_movesVisibly_of_cellDecomposition hFC.hDeformationExtension hR X i₁ v hc₁.gen iU u hcU.gen i hi1 hiv cs σ α em κ hκ ℓ Fz hFz C (i p₀) hπz hgz
    hg1 hg2 hax γ
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubeModel
