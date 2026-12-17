import Desingularization.SemistableReduction.CubeCharts.CubeTranslationData
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.LogCoordinateTranslations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations.ExistsCubeTranslationData
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.existsCubeTranslationData_of_existsCubePointChart (hRS : RegularChartLogCoordCorrespondence k) (hGE : GaussExtensionProperties k) (hB : DeformationExtensionProperties k) (hA : CoeffSpanProperties k) (hGrad : GradingProperties k) (hBase : SubalgebraSpectrumProperties k)
    (hKeep : CoeffPreservationProperties k) (hVar : NormalVarietyProperties k) (hTS : TorusSplitsIntoCoordinateTori k) (hCentredPointDataAtGaussPoint : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CentredPointDataAtGaussPoint k) (hFixesSeminorm : FixesSeminormOfScalesHomogeneous k) (hRM : IsMonomialOfRadicalEqBoundary k)
    (hPt : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart k) (hCK : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ChainPreservesAdjoinCube k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hLC hns X A₁ i₁ v η₁ h1 hG
  classical
  have hvc : IsPureTranscendentalExtension ic μ := ⟨hLC.cube.indep, hLC.cube.gen⟩
  have hsub : ∀ γ, AlgebraicIndependent i₁.fieldRange (fun b => v (γ, b)) := fun γ =>
    h1.indep.comp _ (fun b b' h => by simpa using h)
  choose κ hκ1 hκ2 using fun γ => exists_algHom_comp_eq_and_apply_eq ic μ i₁ (fun b => v (γ, b)) hvc (hsub γ)
  obtain ⟨s, R, px, l, hs, hCn, hπ, hword, hJ0, hJd, hIsG, hnm, hlT, hpxhom, hvR, ⟨Ainv, -, hAinv, hRA⟩, hγ⟩ :=
    hPt A₀ Ac ι ic μ η Ξ J₀ Q hLC hns X A₁ i₁ v η₁ κ h1 hG hκ1 hκ2
  obtain ⟨hRpt, hRloc, hp0nu, hp0u, ⟨hfixtor, -, S, hSR, hSinv, hSfrac⟩, hlfam⟩ :=
    hCentredPointDataAtGaussPoint A₁ s η₁ R l (i₁ px) hs hIsG hnm hCn hword hπ (fun q hq => (hlT q hq).1)
  obtain ⟨r, χ, t, hχvars, hχhom, ht, -⟩ := hTS A₁.F.G A₁.c.tor A₁.c.isTor
  have hrng : ∀ γ b, 0 < X.r γ b ∧ X.r γ b < 1 := fun γ b =>
    ⟨(Real.exp_pos _).trans (hLC.rng _ (X.cell γ).1 b).1, (hLC.rng _ (X.cell γ).1 b).2⟩
  have hpx0 : px ≠ 0 := by
    intro h; apply hp0u.2.1; rw [h, map_zero]
  have hgd := fun γ => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData.exists_logCoordinateSystem_coordinateTranslations hRS hGE hB hRM X hLC.cube h1 hG hrng γ (κ γ) (hκ1 γ) (hκ2 γ) R px hCn.2
    (hγ γ).1 hvR (hγ γ).2.2.1 (hγ γ).2.2.2.1 (hγ γ).2.2.2.2.1 hpx0 (hγ γ).2.2.2.2.2
  choose σ α em hbelow haxis hnon hwit hext hlocσ hxc hdiv using hgd
  obtain ⟨γ₀⟩ : Nonempty X.Γ := by
    obtain ⟨r', hr'⟩ := hLC.ne
    have hηR : SpansFractionField η.R := by
      obtain ⟨A, hA, hRA', -⟩ := hVar.pt A₀.F.var hLC.mem.1.1
      exact (hBase.pt ⟨A, hA, hRA'⟩).2.2.1
    obtain ⟨ζ', hζ', -⟩ := hGE.ex ic μ r' η hvc hηR (fun b => (Real.exp_pos _).trans (hLC.rng _ hr' b).1)
    obtain ⟨γ, -⟩ := X.cover r' hr' ζ' hζ'
    exact ⟨γ⟩
  obtain ⟨⟨qb, hqb, -⟩, -, -⟩ := hRS.ball (σ γ₀)
  set K₀ := IntermediateField.adjoin k (A₁.F.G.pc 0 : Set A₁.K) with hK₀
  refine ⟨s, R, i₁ px, r, K₀, χ, l, List.ofFn (fun a => t a) ++ l, σ, α, em, κ, σ γ₀, qb, hs, hCn, hπ, hword,
    fun x hx => List.mem_append_right _ hx, hJ0, hJd, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData.trdeg_adjoin_component_zero_le_effectiveDim h1, ?_, hχhom, adjoin_component_zero_eq _,
    fun γ => ⟨hκ1 γ, hκ2 γ, hext γ⟩⟩
  obtain ⟨σ₁, hw₁⟩ := h1.wt
  have hv0 : ∀ a, v a ≠ 0 := fun a => h1.indep.ne_zero a
  have hvhom : ∀ x, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G (v x) := by
    intro x
    have := hw₁ 0 (Pi.single x 1) 1 A₀.F.G.one
    rw [map_one, one_mul, Finset.prod_eq_single x (fun b _ hb => by simp [hb]) (by simp)] at this
    simp only [Pi.single_eq_same, zpow_one] at this
    exact ⟨_, this⟩
  obtain ⟨l0, hl0⟩ := hpxhom
  have hp0hom : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G (i₁ px) := by
    have := hw₁ l0 0 px hl0
    simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, mul_one] at this
    exact ⟨_, this⟩
  have hphom : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G (i₁ px * ∏ a, v a) := by
    have := hw₁ l0 (fun _ => 1) px hl0
    simp only [zpow_one] at this
    exact ⟨_, this⟩
  have htsc : ∀ a f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₁.F.G f → MapsToUnitMultiple ((⊥ : Subalgebra k A₁.K) : Set A₁.K) (t a).τ f :=
    fun a => (ht a).2.2.2.2.2
  have hpos : ∀ a : X.Γ × ι, 0 < X.r a.1 a.2 := fun a => (hrng a.1 a.2).1
  have hunit : ∀ a, Desingularization.LogRegularModels.IsUnitIn η₁.R (v a) := (hGE.top ⟨h1.indep, h1.gen⟩ hG hpos).2
  have hp0R : i₁ px ∈ R := hp0nu.1
  have hpR : i₁ px * ∏ a, v a ∈ R := R.mul_mem hp0R (Subalgebra.prod_mem _ fun x _ => hvR x)
  have hdivR : ∀ x, i₁ px / v x ∈ R := by
    intro x
    have h := (hγ x.1).1 _ ((hγ x.1).2.2.2.1 x.2).2
    rwa [map_div₀, hκ1, hκ2] at h
  have hp0 : i₁ px * ∏ a, v a ≠ 0 :=
    mul_ne_zero hp0u.2.1 (Finset.prod_ne_zero_iff.2 fun x _ => hv0 x)
  have hpMono : i₁ px * ∏ a, v a ∈ Desingularization.LogRegularModels.monomials A₁.uniformizerIdeal R := by
    refine ⟨hpR, hp0, ?_⟩
    rw [hπ]
    intro f hf
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
    refine ⟨R.mul_mem a.2 hp0R, Fintype.card (X.Γ × ι) + 1, ?_⟩
    have e1 : (a • i₁ px) ^ (Fintype.card (X.Γ × ι) + 1) =
        ((a : A₁.K) ^ (Fintype.card (X.Γ × ι) + 1) * ∏ x, (i₁ px / v x)) * (i₁ px * ∏ x, v x) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
      show ((a : A₁.K) * i₁ px) ^ _ = _
      field_simp [Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ Finset.univ) => hv0 x]
      ring
    rw [e1]
    exact Submodule.smul_mem _ (⟨_, R.mul_mem (R.pow_mem a.2 _) (Subalgebra.prod_mem _ fun x _ => hdivR x)⟩ : R)
      (Submodule.subset_span rfl)
  have hmemP : ∀ q ∈ List.ofFn (fun a => t a) ++ l, (∃ a, q = t a) ∨ q ∈ l := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hq; exact Or.inl ⟨a, rfl⟩
    · exact Or.inr hq
  obtain ⟨Acinv, -, hAcinv, hCA⟩ := (hγ γ₀).2.1
  set E := Algebra.adjoin k (κ γ₀ '' ((X.C γ₀).R : Set Ac.K) ∪ Set.range v) with hE
  have hEσ : (E : Set A₁.K) ⊆ ((σ γ₀).R : Set A₁.K) := fun z hz => (hlocσ γ₀).1 hz
  have hp0σ : i₁ px ∈ (σ γ₀).R := hEσ (Algebra.subset_adjoin (Or.inl ⟨ic px, (hγ γ₀).2.2.1, hκ1 γ₀ px⟩))
  have hxσ : ∀ i, (σ γ₀).x i ∈ (σ γ₀).R := fun i => ((hRS.mon (σ γ₀)).1 i).1
  have hkept : ∀ q ∈ List.ofFn (fun a => t a) ++ l, (σ γ₀).PreservesChart q.τ := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · have hkE := preservesCoeffs_adjoin_image_union_range hA hGrad hBase hKeep Ac.F.G A₁.F.G (κ γ₀)
        (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubeTranslationData.isHomogeneous_map_of_mem_component hLC.cube h1 (κ γ₀) γ₀ (hκ1 γ₀) (hκ2 γ₀)) (t a).τ (t a).id0 (htsc a) Acinv (X.C γ₀).R
        hAcinv hCA v hvhom
      have hkσ : PreservesCoeffs (t a).τ (σ γ₀).R := hKeep.kloc (t a).τ (t a).id0 hkE (hlocσ γ₀)
      refine preservesChart_of_isLocalizationOf hKeep (σ γ₀) (t a).τ (t a).id0 E (hlocσ γ₀) hkE fun i => ?_
      rcases hxc γ₀ i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]
        have hm := hxσ i; rw [hj] at hm
        have hm0 := (σ γ₀).x_ne i; rw [hj] at hm0
        have hd := hdiv γ₀ j; rw [hκ1] at hd
        exact mapsToUnitMultiple_of_div_mem hKeep (σ γ₀) (t a).τ (t a).id0 hkσ hp0σ hp0u.2.1 (htsc a _ hp0hom) hm hm0 hd
      · rw [hx]; exact mapsToUnitMultiple_of_bot (htsc a _ (hvhom x))
    · obtain ⟨hkE, hscE, hfixv⟩ := hCK A₀ Ac ι ic μ η Ξ J₀ Q hLC X A₁ i₁ v η₁ κ h1 hG hκ1 hκ2 s R l hs hCn hword
        (fun γ => (hγ γ).1) γ₀ q hq
      refine preservesChart_of_isLocalizationOf hKeep (σ γ₀) q.τ q.id0 E (hlocσ γ₀) hkE fun i => ?_
      rcases hxc γ₀ i with ⟨j, hj⟩ | ⟨x, hx⟩
      · rw [hj]; exact mapsToUnitMultiple_mono (k := k) hEσ (hscE j)
      · rw [hx]; exact mapsToUnitMultiple_of_eq_C (hfixv x)
  have hpU : ¬ Desingularization.LogRegularModels.IsUnitIn R (i₁ px * ∏ a, v a) := by
    intro hU
    apply hp0nu.2
    refine ⟨hp0R, hp0u.2.1, ?_⟩
    have : (i₁ px)⁻¹ = (∏ a, v a) * (i₁ px * ∏ a, v a)⁻¹ := by
      field_simp [hp0u.2.1, Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ Finset.univ) => hv0 x]
    rw [this]; exact R.mul_mem (Subalgebra.prod_mem _ fun x _ => hvR x) hU.2.2
  have hfam : ∀ q ∈ List.ofFn (fun a => t a) ++ l, ∃ S, IsFamilyAt η₁ R S q := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · have hT : η₁.v (t a).T ≤ 1 := by rw [(ht a).2.2.1, η₁.one]
      exact ⟨S, IsFamilyAt.mk (ht a).2.1 hT
        (hFixesSeminorm A₁.F.G A₁.c.tor (t a).τ η₁ Ainv R A₁.c.isTor (t a).id0 (htsc a) hfixtor hAinv hRA hCn.2 hRloc)
        hSfrac ((ht a).2.2.2.2.1 S R hSinv hSR (hBase.pt hRpt).1)⟩
    · exact (hlfam q hq).1
  have hkeeps : ∀ q ∈ List.ofFn (fun a => t a) ++ l, PreservesCoeffs q.τ R ∧ MapsToUnitMultiple (R : Set A₁.K) q.τ (i₁ px * ∏ a, v a) := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · exact ⟨preservesCoeffs_of_mem_spec hGrad hBase hKeep A₁.F.G (t a).τ (t a).id0 (htsc a) hAinv hRA,
        mapsToUnitMultiple_of_bot (htsc a _ hphom)⟩
    · exact ⟨(hlfam q hq).2.1, (hlfam q hq).2.2 _ hpMono⟩
  have hdata : CentredPointData K₀ χ η₁ R (List.ofFn (fun a => t a) ++ l) (i₁ px * ∏ a, v a) :=
    { pt := hRpt, cen := hCn.2, loc := hRloc, p_mem := ⟨hpR, hpU⟩,
      p_unit := isUnitIn_mul hp0u (isUnitIn_prod _ _ fun x _ => hunit x), vars := hχvars,
      exists_torus := fun i => ⟨t i, List.mem_append_left _ (List.mem_ofFn.2 ⟨i, rfl⟩), (ht i).1⟩,
      fam := hfam, keeps := hkeeps }
  have htor : ∀ γ l, ¬ (l ∈ Set.range (em γ)) → (∀ f ∈ K₀, α γ l f = C f) ∧
      ∀ i, MapsToUnitMultiple ((⊥ : Subalgebra k A₁.K) : Set A₁.K) (α γ l) (χ i) := by
    intro γ l hl
    refine ⟨fun f hf => ?_, fun i => ?_⟩
    · have hf' : f ∈ A₁.F.G.pc 0 := by
        rw [← SetLike.mem_coe, ← adjoin_component_zero_eq A₁.F.G]; exact hf
      obtain ⟨g, -, rfl⟩ := exists_eq_of_mem_component_zero A₀.F.G A₁.F.G σ₁ i₁ v hv0 ⟨h1.indep, h1.gen⟩ hw₁ hf'
      exact (hnon γ l hl).1 g
    · obtain ⟨w, hwχ⟩ := hχhom i
      by_cases h0 : χ i = 0
      · rw [h0]; exact mapsToUnitMultiple_of_eq_C (by simp)
      obtain ⟨l', e, g, -, heq, -⟩ := exists_eq_mul_monomial_of_mem_component A₀.F.G A₁.F.G σ₁ i₁ v hv0 ⟨h1.indep, h1.gen⟩ hw₁ hwχ h0
      rw [heq]
      exact mapsToUnitMultiple_mul (mapsToUnitMultiple_of_eq_C ((hnon γ l hl).1 g))
        (mapsToUnitMultiple_prod hA _ _ fun x _ => mapsToUnitMultiple_zpow hA (hv0 x) ((hnon γ l hl).2 x) (e x))
  have hTmem : ∀ q ∈ List.ofFn (fun a => t a) ++ l, q.T ∈ R := by
    intro q hq
    rcases hmemP q hq with ⟨a, rfl⟩ | hq
    · rw [(ht a).2.2.1]; exact R.one_mem
    · exact (hlT q hq).2
  exact
    { data := hdata, below := hbelow, axis := haxis, tor := htor,
      D_ge := X.D_ge, m_pos := X.m_pos, m_lt := X.m_lt, wit := hwit, belowτ := hbelow γ₀, ball := hqb,
      kept := hkept, T_mem := hTmem }
end Desingularization.SemistableReduction.CubeTranslations
