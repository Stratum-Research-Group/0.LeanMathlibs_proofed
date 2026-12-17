import Desingularization.SemistableReduction.CubeCharts.FiniteLocalizationOfAdjoin
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.PrincipalPullbackOfHomogeneousIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isIntegral_of_le (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {A B : Subalgebra k K} (h : A ≤ B) {z : K}
    (hz : IsIntegral A z) : IsIntegral B z := by
  rw [hL.base.normal_val] at hz ⊢
  exact fun O hO hBO => hz O hO (h.trans hBO)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.exists_finite_isLocalizationOf_adjoin_union (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hQ : CubePointLiesOverUniquePoint k) {A₀ A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i₁ : A₀.K →ₐ[k] A₁.K} {υ : Type} [Fintype υ]
    {w : υ → A₁.K} (hc1 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ w (fun _ => 1)) {η : A₀.Point} {η₁ : A₁.Point} (hr1 : IsRestriction i₁ η₁ η)
    {RX : Subalgebra k A₀.K} {px : A₀.K} (hRX : RX ∈ A₀.space) (hcX : η.HasCenter RX)
    (hπ : A₀.F.π RX = Desingularization.LogRegularModels.spanIn RX {px}) {s : Desingularization.LogRegularModels.IdealSheaf k A₁.K} {R : Subalgebra k A₁.K} (hs : A₁.F.IsAdmissibleIdeal A₁.space s)
    (hR : IsCenterOnNormalizedBlowup A₁.F s η₁ R) (G : Set A₁.K) (D : Subalgebra k A₁.K) (hwE : ∀ a, w a ∈ Algebra.adjoin k G)
    (hRXE : ∀ x ∈ RX, i₁ x ∈ Algebra.adjoin k G) (hER : Algebra.adjoin k G ≤ R) (hED : Algebra.adjoin k G ≤ D)
    (hD : IsNormal D) (hDloc : ∀ x ∈ D, ∃ a ∈ Algebra.adjoin k G, ∃ b ∈ Algebra.adjoin k G, Desingularization.LogRegularModels.IsUnitIn R b ∧ x = a / b) :
    ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧ j ∈ Algebra.adjoin k G ∧ j ≠ 0 ∧
      (i₁ px * ∏ a, w a) ^ N / j ∈ R ∧ (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k G) ∧
      IsLocalizationOf (Algebra.adjoin k (G ∪ T)) R := by
  classical
  set E := Algebra.adjoin k G with hE
  set P := i₁ px * ∏ a, w a with hP
  let M : Set A₁.K := {j | j ∈ E ∧ j ≠ 0 ∧ ∃ N : ℕ, P ^ N / j ∈ R}
  have hM : IsMultiplicativeNonzeroSet E M := by
    refine ⟨fun j hj => hj.1, fun j hj => hj.2.1, ⟨E.one_mem, one_ne_zero, 0, by simp [R.one_mem]⟩, ?_⟩
    rintro a ⟨ha, ha0, Na, hNa⟩ b ⟨hb, hb0, Nb, hNb⟩
    refine ⟨E.mul_mem ha hb, mul_ne_zero ha0 hb0, Na + Nb, ?_⟩
    have : P ^ (Na + Nb) / (a * b) = (P ^ Na / a) * (P ^ Nb / b) := by
      rw [pow_add]; field_simp
    rw [this]; exact R.mul_mem hNa hNb
  set Lc := localizationSubalgebra E M hM
  have hnv : ∀ {A B : Subalgebra k A₁.K} {z : A₁.K}, A ≤ B → IsIntegral A z → IsIntegral B z :=
    fun h hz => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isIntegral_of_le hL h hz
  have hDL : D ≤ Lc := by
    intro x hx
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hDloc x hx
    refine ⟨b, ⟨hb, hbu.2.1, 0, by rw [pow_zero, one_div]; exact hbu.2.2⟩, ?_⟩
    rw [mul_div_cancel₀ _ hbu.2.1]; exact ha
  have hLn : IsNormal Lc := isNormal_localizationSubalgebra hnv hM hED hD hDL
  have hEL : E ≤ Lc := le_localizationSubalgebra hM
  have hinv : ∀ x ∈ Lc, Desingularization.LogRegularModels.IsUnitIn R x → x⁻¹ ∈ Lc := by
    rintro x ⟨j, ⟨hjE, hj0, N, hN⟩, hjx⟩ hxu
    have hx0 := hxu.2.1
    have heM : j * x ∈ M := by
      refine ⟨hjx, mul_ne_zero hj0 hx0, N, ?_⟩
      have : P ^ N / (j * x) = P ^ N / j * x⁻¹ := by field_simp
      rw [this]; exact R.mul_mem hN hxu.2.2
    have : x⁻¹ = j * (j * x)⁻¹ := by field_simp
    rw [this]; exact Lc.mul_mem (hEL hjE) (inv_mem_localizationSubalgebra hM heM)
  have hloc : ∀ {B R' : Subalgebra k A₁.K}, R' ∈ Desingularization.LogRegularModels.spec B → B ≤ Lc → Desingularization.LogRegularModels.Dominates R R' → R' ≤ Lc := by
    intro B R' hR' hB hd x hx
    obtain ⟨-, -, hl⟩ := hL.base.spec_iff.1 hR'
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl x hx
    rw [div_eq_mul_inv]
    exact Lc.mul_mem (hB ha) (hinv b (hB hb) (isUnitIn_of_le hd.1 hbu))
  have hnorm : ∀ {B : Subalgebra k A₁.K}, B ≤ Lc → Desingularization.LogRegularModels.normalization B ≤ Lc := by
    intro B hB
    unfold Desingularization.LogRegularModels.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    exact hLn x (hnv hB hx)
  obtain ⟨R₁, hR₁, j₀, hj₀, hj₀0, B₂, hB₂, hRspec, hdR⟩ := hR.1
  subst hB₂
  have hc₁ : η₁.HasCenter R₁ := hasCenter_of_dominates hR.2 hdR
  have hR₁m : R₁ ∈ cubeExtensionSpace i₁ A₀.F.X A₀.F.π w (fun _ => 1) := by rw [← hc1.X_eq]; exact hR₁
  obtain ⟨R₀, hR₀, hd₀, hsp, -, -, hdom, -, hg, -⟩ :=
    hQ i₁ υ w (fun _ => 1) A₀.F.X A₀.F.π (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isCubeVariables_of_isCube hc1) A₀.F.var A₀.F.idl A₀.pp R₁ hR₁m
  have hc₀ : η.HasCenter R₀ := hasCenter_of_dominates (hasCenter_comap_of_isRestriction i₁ hr1 hc₁) hdom
  have e : R₀ = RX := hL.valuation_point.cen_uniq A₀.F.var hR₀ hRX hc₀ hcX
  rw [e] at hsp hg hd₀
  have hspec : R₁ ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i₁ RX px w (fun _ => 1)) := by rw [← (hg px hπ).1]; exact hsp
  have hpxRX : px ∈ RX := (hL.idls.at_pt (isOpenSubspace_self A₀.F.var) A₀.F.idl hRX).1
    (by rw [hπ]; exact Submodule.subset_span rfl)
  have hwR : ∀ a, w a ∈ R := fun a => hdR.1 ((hg px hπ).2 a).1
  have hwM : ∀ a, w a ∈ M := by
    intro a
    refine ⟨hwE a, ((hg px hπ).2 a).2.1, 1, ?_⟩
    have e1 : P ^ 1 / w a = i₁ px * ∏ b ∈ Finset.univ.erase a, w b := by
      rw [pow_one, hP, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ a)]
      field_simp [((hg px hπ).2 a).2.1]
    rw [e1]
    exact R.mul_mem (hER (hRXE px hpxRX)) (R.prod_mem fun b _ => hwR b)
  have hq : cubeChartOfGenerator i₁ RX px w (fun _ => 1) ≤ Lc := by
    apply hnorm
    rw [Algebra.adjoin_le_iff]
    rintro x ((⟨y, hy, rfl⟩ | ⟨b, rfl⟩) | ⟨b, rfl⟩)
    · exact hEL (hRXE y hy)
    · exact hEL (hwE b)
    · show i₁ px ^ 1 / w b ∈ Lc
      rw [pow_one, div_eq_mul_inv]
      exact Lc.mul_mem (hEL (hRXE px hpxRX)) (inv_mem_localizationSubalgebra hM (hwM b))
  have hR₁L : R₁ ≤ Lc := hloc hspec hq hdR
  have hsR₁ : s R₁ ⊆ R₁ := (hL.idls.at_pt (isOpenSubspace_self A₁.F.var) hs.1 hR₁).1
  have hfj : ∀ f ∈ s R₁, f / j₀ ∈ R := fun f hf =>
    le_of_mem_spec hRspec (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hπR₁ : A₁.uniformizerIdeal R₁ = Desingularization.LogRegularModels.spanIn R₁ {i₁ px} :=
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.uniformizerIdeal_eq_spanIn_image_of_isCube hL hQ hc1 hr1 hRX hcX hπ hR₁ hc₁ (hL.valuation_point.cen_loc hc₁) (dominates_refl R₁)
  obtain ⟨-, N₁, hN₁⟩ : i₁ px ∈ Desingularization.LogRegularModels.radical R₁ (s R₁) :=
    hs.2.2 R₁ hR₁ (by show i₁ px ∈ A₁.uniformizerIdeal R₁; rw [hπR₁]; exact Submodule.subset_span rfl)
  have hspan : Desingularization.LogRegularModels.spanIn R₁ (s R₁) = s R₁ := (hL.idls.at_pt (isOpenSubspace_self A₁.F.var) hs.1 hR₁).2.1
  rw [hspan] at hN₁
  have hdiv : (i₁ px) ^ N₁ / j₀ ∈ R := hfj _ hN₁
  have hj₀inv : j₀⁻¹ ∈ Lc := by
    obtain ⟨j, ⟨hjE, hj0, N, hN⟩, hjx⟩ := hR₁L (hsR₁ hj₀)
    have heM : j * j₀ ∈ M := by
      refine ⟨hjx, mul_ne_zero hj0 hj₀0, N₁ + N, ?_⟩
      have : P ^ (N₁ + N) / (j * j₀) = ((i₁ px) ^ N₁ / j₀) * (∏ a, w a) ^ N₁ * (P ^ N / j) := by
        rw [hP, pow_add, mul_pow]; field_simp
      rw [this]
      exact R.mul_mem (R.mul_mem hdiv (R.pow_mem (R.prod_mem fun b _ => hwR b) _)) hN
    have : j₀⁻¹ = j * (j * j₀)⁻¹ := by field_simp
    rw [this]; exact Lc.mul_mem (hEL hjE) (inv_mem_localizationSubalgebra hM heM)
  have hB : Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R₁ : Set A₁.K) ∪ (fun f => f / j₀) '' s R₁)) ≤ Lc := by
    apply hnorm
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hR₁L hx
    · show f / j₀ ∈ Lc
      rw [div_eq_mul_inv]; exact Lc.mul_mem (hR₁L (hsR₁ hf)) hj₀inv
  have hRL : R ≤ Lc := hloc hRspec hB (dominates_refl R)
  obtain ⟨A, hA, hRA⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.isPoint_of_mem hL (hL.normalizedBlowupChartDescription.var A₁.F.var hs.1).1 hR.1
  obtain ⟨T₀, hT₀⟩ := hA.1
  have hT₀R : ∀ t ∈ T₀, t ∈ R := fun t ht =>
    le_of_mem_spec hRA (by rw [← hT₀]; exact Algebra.subset_adjoin ht)
  obtain ⟨J, ⟨hJE, hJ0, N, hN⟩, hJc⟩ := exists_mul_mem_of_mem_localizationSubalgebra hM T₀ id (fun t ht => hRL (hT₀R t ht))
  refine ⟨(T₀ : Set A₁.K), J, N, T₀.finite_toSet, hJE, hJ0, hN, fun g hg => ⟨1, by rw [pow_one]; exact hJc g hg⟩, ?_⟩
  obtain ⟨-, -, hl⟩ := hL.base.spec_iff.1 hRA
  have hle : A ≤ Algebra.adjoin k (G ∪ (T₀ : Set A₁.K)) := by
    rw [← hT₀]; exact Algebra.adjoin_mono Set.subset_union_right
  refine ⟨?_, fun x hx => ?_⟩
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hER (Algebra.subset_adjoin hx)
    · exact hT₀R x hx
  · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hl x hx
    exact ⟨a, hle ha, b, hle hb, hbu, rfl⟩
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
