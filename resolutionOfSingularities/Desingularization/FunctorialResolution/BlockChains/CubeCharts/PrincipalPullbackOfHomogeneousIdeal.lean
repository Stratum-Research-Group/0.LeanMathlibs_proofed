import Desingularization.SemistableReduction.CubeCharts.PrincipalPullbackOfHomogeneousIdeal
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.CubeChartOfGenerator
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPoint_of_mem (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hL.var.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_of_isPrincipalAt_pullback_homogeneousIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k)
    {A₀ Ac A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K}
    (hcc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ Ac ic μ (fun _ => 1)) {i₁ : A₀.K →ₐ[k] A₁.K} {υ : Type} [Fintype υ] {w : υ → A₁.K}
    (hc1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ w (fun _ => 1)) (κ : Ac.K →ₐ[k] A₁.K) (u : ι → A₁.K) (hκ1 : ∀ f, κ (ic f) = i₁ f)
    (hκ2 : ∀ b, κ (μ b) = u b) (hu : ∀ b, ∃ a, u b = w a)
    {η : A₀.Point} {ζ : Ac.Point} {η₁ : A₁.Point} (hrc : IsRestriction ic ζ η) (hr1 : IsRestriction i₁ η₁ η) (hrk : IsRestriction κ η₁ ζ)
    (hη : η ∈ A₀.F.tube A₀.space) (hζ : ζ ∈ Ac.F.tube Ac.space) (hμpos : ∀ b, 0 < ζ.v (μ b))
    {s : Desingularization.LogRegularModels.IdealSheaf k A₁.K} {R : Subalgebra k A₁.K} (hR : IsCenterOnNormalizedBlowup A₁.F s η₁ R) (hRn : IsNormal R)
    {Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k Ac.K} (hΞ : Ac.F.IsAdmissibleIdeal Ac.space Ξ₁) {y : Subalgebra k Ac.K} (hy : IsCenterOnNormalizedBlowup Ac.F Ξ₁ ζ y)
    (S : Finset (ι → ℕ)) (J : (ι → ℕ) → Desingularization.LogRegularModels.IdealSheaf k A₀.K) (n : ℕ)
    (hhom : ∀ R ∈ Ac.space, Desingularization.LogRegularModels.integralClosureIdeal R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J R) = Desingularization.LogRegularModels.integralClosureIdeal R (mulIdeal Ξ₁ (principalIdeal ((∏ b, μ b) ^ n)) R))
    (hP : IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ u S J)) R) :
    ∀ f ∈ y, κ f ∈ R := by
  obtain ⟨R₁, RX, px, hR₁, hdR, hc₁, hRX, hcX, -, -, hπ, -, hRXR₁, hw, hlocR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_chart_data_of_isModelCenter hL hQ hc1 hr1 hη hR
  have hu' : ∀ b, u b ∈ R₁ ∧ i₁ px / u b ∈ R₁ := by
    intro b
    obtain ⟨a, ha⟩ := hu b
    obtain ⟨h1, -, h3⟩ := hw a
    rw [ha]; exact ⟨h1, by simpa using h3⟩
  obtain ⟨Rc, hRc, j, hj, hj0, B, hB, hyspec, hdy⟩ := hy.1
  subst hB
  have hcRc : ζ.HasCenter Rc := hasCenter_of_dominates hy.2 hdy
  have hRcm : Rc ∈ cubeExtensionSpace ic A₀.F.X A₀.F.π μ (fun _ => 1) := by rw [← hcc.X_eq]; exact hRc
  obtain ⟨R₀, hR₀, -, hsp, -, -, hdom, hpull, hg, -⟩ :=
    hQ ic ι μ (fun _ => 1) A₀.F.X A₀.F.π (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isCubeVariables_of_isCube hcc) A₀.F.var A₀.F.idl A₀.pp Rc hRcm
  have hc₀ : η.HasCenter R₀ := hasCenter_of_dominates (hasCenter_comap_of_isRestriction ic hrc hcRc) hdom
  have e : R₀ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₀ hRX hc₀ hcX
  rw [e] at hsp hpull hg
  have hspec : Rc ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator ic RX px μ (fun _ => 1)) := by rw [← (hg px hπ).1]; exact hsp
  have hμRc : ∀ b, μ b ∈ Rc := fun b => ((hg px hπ).2 b).1
  have hRcR := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_of_mem_spec_cubeChartOfGenerator hL.base κ u hκ1 hκ2 hrk hdR.1 hRn hR.2 hcRc hspec hRXR₁ hu'
  obtain ⟨R₃, hR₃, -, -, hc₃, hpull1, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_lies_over_of_isCube hL hQ hc1 hr1 hR₁ hc₁
  have e3 : R₃ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₃ hRX hc₃ hcX
  rw [e3] at hpull1
  have hpc : ∀ d, pullAlong ic A₀.space (J d) Rc = Desingularization.LogRegularModels.spanIn Rc (ic '' J d RX) := fun d => hpull (J d)
  have hp1 : ∀ d, pullAlong i₁ A₀.space (J d) R₁ = Desingularization.LogRegularModels.spanIn R₁ (i₁ '' J d RX) := fun d => hpull1 (J d)
  obtain ⟨h, hh⟩ := hP
  have hpullR : Desingularization.LogRegularModels.pullback A₁.space (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ u S J) R = Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ u S J R₁) :=
    hL.idls.pull_at A₁.F.var hR₁ hlocR hdR
  have hk := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_spanIn_homogeneousIdeal κ u hκ1 hκ2 S J hdR.1 hRcR hpc hp1
  have hk' : ∀ x ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J Rc, κ x ∈ Desingularization.LogRegularModels.spanIn R {h} := fun x hx => by
    rw [← hh, hpullR]; exact hk x hx
  have hRcn : IsNormal Rc := (hL.base.pt (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPoint_of_mem hL Ac.F.var hRc)).2.1
  have hicl := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_spanIn_singleton_of_mem_integralClosureIdeal hL κ hRn hRcR hk'
  set m : Ac.K := (∏ b, μ b) ^ n with hmdef
  have hmRc : m ∈ Rc := Rc.pow_mem (Rc.prod_mem fun b _ => hμRc b) n
  have hΞsub : Ξ₁ Rc ⊆ Rc := (hL.idls.at_pt (isOpenSubspace_self Ac.F.var) hΞ.1 hRc).1
  have hmem : ∀ a ∈ Ξ₁ Rc, a * m ∈ Desingularization.LogRegularModels.integralClosureIdeal Rc (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J Rc) := by
    intro a ha
    rw [hhom Rc hRc]
    apply hL.icl.span.2.2.1
    exact Submodule.subset_span (Submodule.subset_span
      ⟨a, ha, m, mem_spanIn_singleton_iff.2 ⟨1, Rc.one_mem, by simp⟩, rfl⟩)
  have hrep : ∀ a ∈ Ξ₁ Rc, ∃ r ∈ R, κ (a * m) = r * h := fun a ha =>
    mem_spanIn_singleton_iff.1 (hicl _ (hmem a ha))
  have hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y := fun a ha =>
    le_of_mem_spec hyspec (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)))
  have hjRc : j ∈ Rc := hΞsub hj
  have hbd := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.toFun_le_mul_of_mem_integralClosureIdeal hL hRcn hcRc hy.2 hjRc hj0 hmRc hΞsub hyj
  set t := ζ.v j * ζ.v m with htdef
  have ht0 : 0 ≤ t := mul_nonneg (ζ.nonneg _) (ζ.nonneg _)
  have bnd : ∀ T : Set A₁.K, (∀ x ∈ T, x ∈ R ∧ η₁.v x ≤ t) → ∀ x ∈ Desingularization.LogRegularModels.spanIn R T, x ∈ R ∧ η₁.v x ≤ t :=
    fun T hT => mem_and_toFun_le_of_mem_spanIn η₁ hR.2 (fun x hx => (hT x hx).1) ht0 (fun x hx => (hT x hx).2)
  have hgens : ∀ d ∈ S, ∀ g' ∈ J d RX, i₁ g' * ∏ b, u b ^ d b ∈ R ∧ η₁.v (i₁ g' * ∏ b, u b ^ d b) ≤ t := by
    intro d hd g' hg'
    have ex : i₁ g' * ∏ b, u b ^ d b = κ (ic g' * ∏ b, μ b ^ d b) := by
      rw [map_mul, map_prod, hκ1]; simp [map_pow, hκ2]
    have hx : ic g' * ∏ b, μ b ^ d b ∈ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ Ac ic μ S J Rc := by
      show _ ∈ Desingularization.LogRegularModels.spanIn Rc _
      refine Submodule.subset_span ?_
      simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
      exact ⟨d, hd, ic g', by rw [hpc d]; exact Submodule.subset_span ⟨g', hg', rfl⟩, rfl⟩
    have hx' : ic g' * ∏ b, μ b ^ d b ∈ Desingularization.LogRegularModels.integralClosureIdeal Rc (mulIdeal Ξ₁ (principalIdeal m) Rc) := by
      rw [← hhom Rc hRc]; exact hL.icl.span.2.2.1 (Submodule.subset_span hx)
    obtain ⟨hxR, hxv⟩ := hbd _ hx'
    rw [ex, ← hrk.2]
    exact ⟨hRcR _ hxR, hxv⟩
  have hhR : h ∈ R ∧ η₁.v h ≤ t := by
    have hh' : h ∈ Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.homogeneousIdeal A₀ A₁ i₁ u S J R₁) := by
      rw [← hpullR, hh]; exact Submodule.subset_span rfl
    refine bnd _ (fun z hz => ?_) h hh'
    have hz' : z ∈ Desingularization.LogRegularModels.spanIn R (⋃ d ∈ S, (fun g => g * ∏ b, u b ^ d b) '' pullAlong i₁ A₀.space (J d) R₁) :=
      spanIn_subset_spanIn_of_le hdR.1 hz
    refine bnd _ (fun x hx => ?_) z hz'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hx
    obtain ⟨d, hd, g, hg, rfl⟩ := hx
    rw [hp1 d] at hg
    have hg2 := mul_mem_spanIn_image_mul (spanIn_subset_spanIn_of_le hdR.1 hg) (∏ b, u b ^ d b)
    refine bnd _ (fun x hx => ?_) _ hg2
    obtain ⟨_, ⟨g', hg', rfl⟩, rfl⟩ := hx
    exact hgens d hd g' hg'
  obtain ⟨rj, hrj, hrjh⟩ := hrep j hj
  have hmpos : 0 < ζ.v m := toFun_prod_pow_pos ζ μ (fun b => hcRc.1 (hμRc b)) hμpos n
  have hjpos : 0 < ζ.v j := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.toFun_pos_of_forall_div_mem hL Ac hΞ hζ hRc hcRc hy.2 hjRc hj0 hyj
  have htpos : 0 < t := mul_pos hjpos hmpos
  have ht_eq : t = η₁.v rj * η₁.v h := by
    rw [htdef, ← ζ.mul _ (hcRc.1 hjRc) _ (hcRc.1 hmRc), hrk.2, hrjh, η₁.mul _ (hR.2.1 hrj) _ (hR.2.1 hhR.1)]
  have hrj1le : η₁.v rj ≤ 1 := (hR.2.2 rj hrj).1
  have hrj1 : η₁.v rj = 1 := by
    have hh0 : 0 ≤ η₁.v h := η₁.nonneg _
    by_contra hne
    have hlt : η₁.v rj < 1 := lt_of_le_of_ne hrj1le hne
    have : η₁.v rj * η₁.v h < t := by
      calc η₁.v rj * η₁.v h ≤ η₁.v rj * t := mul_le_mul_of_nonneg_left hhR.2 (η₁.nonneg _)
        _ < 1 * t := mul_lt_mul_of_pos_right hlt htpos
        _ = t := one_mul t
    linarith
  have hunit := isUnitIn_of_toFun_eq_one hR.2 hrj hrj1
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [toFun_zero, mul_zero] at ht_eq
    linarith
  have hm0 : m ≠ 0 := fun h0 => by rw [h0, toFun_zero] at hmpos; exact lt_irrefl _ hmpos
  have hkj : ∀ a ∈ Ξ₁ Rc, κ (a / j) ∈ R := by
    intro a ha
    obtain ⟨ra, hra, hrah⟩ := hrep a ha
    have e1 : a / j = (a * m) / (j * m) := by field_simp
    have e2 : κ (a / j) = ra * rj⁻¹ := by
      rw [e1, map_div₀, hrah, hrjh]
      field_simp [hh0, hunit.2.1]
    rw [e2]; exact R.mul_mem hra hunit.2.2
  have hgen : ∀ x ∈ Algebra.adjoin k ((Rc : Set Ac.K) ∪ (fun f => f / j) '' Ξ₁ Rc), κ x ∈ R := by
    have : Algebra.adjoin k ((Rc : Set Ac.K) ∪ (fun f => f / j) '' Ξ₁ Rc) ≤ R.comap κ := by
      rw [Algebra.adjoin_le_iff]
      rintro x (hx | ⟨a, ha, rfl⟩)
      · exact hRcR x hx
      · exact hkj a ha
    exact fun x hx => this hx
  refine map_mem_of_mem_spec hL.base κ hyspec (map_mem_of_mem_normalize κ hRn hgen) (fun b hb hub => ?_)
  have hbR := map_mem_of_mem_normalize κ hRn hgen b hb
  refine isUnitIn_of_toFun_eq_one hR.2 hbR ?_
  rw [← hrk.2 b]
  exact toFun_eq_one_of_isUnitIn hy.2 hub
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
