import Desingularization.WeakFactorization.WallCharts.OrbitChartData.OrbitChartDefinitions
import Desingularization.SemistableReduction.LogChartAlgebra.FacetThresholds
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.WeakFactorization
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem chartWeight_single {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}
    {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o) (j : Fin cd.numCoords) : cd.chart.weight (Pi.single j 1) = cd.weights j := by
  show ∑ i, cd.weights i * (Pi.single j (1 : ℤ) : Fin cd.numCoords → ℤ) i = cd.weights j
  simp [Pi.single_apply]

theorem unit_monomial_single_one {n : ℕ} (g : Fin n → Lˣ) (j : Fin n) : generatorMonomial g (Pi.single j 1) = g j := by
  unfold generatorMonomial
  rw [Fintype.prod_eq_single j (fun i hi => by rw [Pi.single_eq_of_ne hi, zpow_zero])]
  simp

private theorem cb_le_of_mem_spec {M : Type u} [Field M] [Algebra k M] {B R : Subalgebra k M}
    (h : R ∈ LogRegularModels.spec B) : B ≤ R := by
  unfold LogRegularModels.spec at h
  obtain ⟨p, -, rfl⟩ := h
  intro x hx
  unfold LogRegularModels.localizationAt
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem cb_isUnitIn_loc {M : Type u} [Field M] [Algebra k M] {B : Subalgebra k M} {p : Ideal B}
    {b : B} (hb : b ∉ p) : LogRegularModels.IsUnitIn (LogRegularModels.localizationAt B p) (b : M) := by
  have hb0 : (b : M) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  unfold LogRegularModels.IsUnitIn LogRegularModels.localizationAt
  exact ⟨Algebra.subset_adjoin (Or.inl b.2), hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

private theorem cb_exists_mul_eq {M : Type u} [Field M] [Algebra k M] {B : Subalgebra k M} {p : Ideal B}
    (hp : p.IsPrime) {x : M} (hx : x ∈ LogRegularModels.localizationAt B p) :
    ∃ a b : B, b ∉ p ∧ x * b = a := by
  have one_nm : (1 : B) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).2 h)
  unfold LogRegularModels.localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, one_nm, by simp⟩
    · have hb0 : (b : M) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
      exact ⟨1, b, hb, by simp [hb0]⟩
  | algebraMap r => exact ⟨algebraMap k B r, 1, one_nm, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * b' + a' * b, b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [← e, ← e']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, e⟩ := hx
    obtain ⟨a', b', hb', e'⟩ := hy
    refine ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [← e, ← e']
    ring

private theorem cb_hw_mul {i : K →ₐ[k] L} {μ : L} (hμ : μ ≠ 0) {a b : ℤ} {x y : L}
    (hx : HasMuWeight i μ a x) (hy : HasMuWeight i μ b y) : HasMuWeight i μ (a + b) (x * y) := by
  unfold HasMuWeight at *
  obtain ⟨g, rfl⟩ := hx
  obtain ⟨g', rfl⟩ := hy
  exact ⟨g * g', by rw [map_mul, zpow_add₀ hμ]; ring⟩

private theorem cb_hw_inv {i : K →ₐ[k] L} {μ : L} {a : ℤ} {x : L}
    (hx : HasMuWeight i μ a x) : HasMuWeight i μ (-a) x⁻¹ := by
  unfold HasMuWeight at *
  obtain ⟨g, rfl⟩ := hx
  exact ⟨g⁻¹, by rw [map_inv₀, zpow_neg, mul_inv]⟩

private theorem cb_hw_pow {i : K →ₐ[k] L} {μ : L} (hμ : μ ≠ 0) {a : ℤ} {x : L}
    (hx : HasMuWeight i μ a x) (n : ℕ) : HasMuWeight i μ (n * a) (x ^ n) := by
  induction n with
  | zero => unfold HasMuWeight; exact ⟨1, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    have h := cb_hw_mul hμ ih hx
    convert h using 1
    push_cast
    ring

private theorem cb_hw_prod {i : K →ₐ[k] L} {μ : L} (hμ : μ ≠ 0) {ι : Type} (s : Finset ι) (w : ι → ℤ)
    (f : ι → L) (h : ∀ j ∈ s, HasMuWeight i μ (w j) (f j)) :
    HasMuWeight i μ (∑ j ∈ s, w j) (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold HasMuWeight; exact ⟨1, by simp⟩
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact cb_hw_mul hμ (h j (Finset.mem_insert_self j s))
      (ih fun j' hj' => h j' (Finset.mem_insert_of_mem hj'))

theorem chart_boundedAt [Desingularization.PerfectBaseField k] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I}
    {R0 : Subalgebra k K} {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o) : cd.chart.BoundaryMonomialAt F Wd R0 := by
  unfold ToricChart.BoundaryMonomialAt
  intro A hA hR0 R hR hle
  have hμ : F.gradingElement ≠ 0 := fun h => F.transcendental (h ▸ isAlgebraic_zero)
  have hgen : ∀ j : Fin cd.numCoords, F.embedding (cd.chart.monomial (Pi.single j 1)) *
      F.gradingElement ^ cd.chart.coordWeight j = (cd.coordGenerators j : L) := by
    intro j
    have h2 : cd.chart.coordWeight j = cd.chart.weight (Pi.single j 1) := (chartWeight_single cd j).symm
    rw [h2]
    exact (chartOfWeights_monomial F cd.weights cd.coordGenerators cd.hasWeight_coordGenerators R0
      cd.numBoundaryCoords cd.numNonunitCoords cd.numBoundaryCoords_le cd.numNonunitCoords_le
      (Pi.single j 1)).trans (congrArg Units.val (unit_monomial_single_one cd.coordGenerators j))
  have hprod : (∏ j ∈ Finset.univ.filter (fun j : Fin cd.numCoords => (j : ℕ) < cd.chart.numBoundaryCoords),
      F.embedding (cd.chart.monomial (Pi.single j 1)) * F.gradingElement ^ cd.chart.coordWeight j) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin cd.numCoords => (j : ℕ) < cd.chart.numBoundaryCoords), (cd.coordGenerators j : L) :=
    Finset.prod_congr rfl fun j _ => hgen j
  show LogRegularModels.radical R (Wd.boundary R) = LogRegularModels.radical R {(∏ j ∈ Finset.univ.filter (fun j : Fin cd.numCoords => (j : ℕ) < cd.chart.numBoundaryCoords),
      F.embedding (cd.chart.monomial (Pi.single j 1)) * F.gradingElement ^ cd.chart.coordWeight j)}
  rw [hprod]
  generalize hg : (∏ j ∈ Finset.univ.filter (fun j : Fin cd.numCoords => (j : ℕ) < cd.chart.numBoundaryCoords),
    (cd.coordGenerators j : L)) = g
  have hgLo : g ∈ o.localAlgebra := by
    rw [← hg]; exact prod_mem fun j _ => cd.coordGenerators_mem j
  have hgw : HasMuWeight F.embedding F.gradingElement
      (∑ j ∈ Finset.univ.filter (fun j : Fin cd.numCoords => (j : ℕ) < cd.chart.numBoundaryCoords), cd.weights j) g := by
    rw [← hg]; exact cb_hw_prod hμ _ _ _ fun j _ => cd.hasWeight_coordGenerators j
  have hg0 : g ≠ 0 := by
    rw [← hg]; exact Finset.prod_ne_zero_iff.2 fun j _ => Units.ne_zero _
  have hrad : LogRegularModels.radical o.localAlgebra (Wd.boundary o.localAlgebra) =
      LogRegularModels.radical o.localAlgebra {g} := by
    rw [← hg]; exact cd.radical_divisor_eq
  have hcov := Wd.cover
  unfold GradedExtension.IsCover at hcov
  obtain ⟨-, hcharts, hX, -, -, hlast⟩ := hcov
  have hsub : ∀ B ∈ Wd.charts, LogRegularModels.spec B ⊆ Wd.base := fun B hB => by
    rw [hX]; exact Set.subset_biUnion_of_mem (u := fun B => LogRegularModels.spec B) hB
  have hAoR0 : F.degreeZero o.chartAlgebra ≤ R0 := cb_le_of_mem_spec o.base_mem_spec
  have hRAo : R ∈ LogRegularModels.spec o.chartAlgebra :=
    hlast _ o.chartAlgebra_mem_charts R (hsub A hA hR) (hAoR0.trans hle)
  have hAoR : o.chartAlgebra ≤ R := cb_le_of_mem_spec hRAo
  have hAoLo : o.chartAlgebra ≤ o.localAlgebra := cb_le_of_mem_spec o.localAlgebra_mem_spec
  obtain ⟨hAch, hAinv, -⟩ := hcharts _ o.chartAlgebra_mem_charts
  have hib := Wd.invariant_boundary
  unfold LogRegularModels.TorusGrading.IsInvariantIdeal at hib
  obtain ⟨S, hSA, hShom, hSB⟩ := hib _ hAch hAinv (hsub _ o.chartAlgebra_mem_charts)
  have hBR := hSB R hRAo
  have hBo := hSB _ o.localAlgebra_mem_spec
  have hF1 : ∀ {w : ℤ} {x : L}, x ∈ o.localAlgebra → HasMuWeight F.embedding F.gradingElement w x → x ∈ R := by
    intro w x hx hw
    obtain ⟨u, hu, a, ha, -, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hx hw
    exact R.mul_mem (hle hu.1) (hAoR ha)
  have hgR : g ∈ R := hF1 hgLo hgw
  have hSw : ∀ s ∈ S, ∃ l : ℤ, HasMuWeight F.embedding F.gradingElement l s := by
    intro s hs
    obtain ⟨l, hl⟩ := hShom s hs
    refine ⟨l 0, (GradedExtension.mem_grading_iff ..).1 ?_⟩
    have hl0 : l = fun _ => l 0 := funext fun x => by rw [Subsingleton.elim x 0]
    rw [← hl0]; exact hl
  have hb : ∀ s ∈ S, s ∈ LogRegularModels.radical R {g} := by
    intro s hs
    obtain ⟨l, hl⟩ := hSw s hs
    have hsLo : s ∈ o.localAlgebra := hAoLo (hSA hs)
    have h1 : s ∈ LogRegularModels.radical o.localAlgebra (Wd.boundary o.localAlgebra) := by
      rw [hBo]
      exact ToricResolution.StarCharts.mem_rad_of_mem hsLo (Submodule.subset_span hs)
    rw [hrad] at h1
    simp only [LogRegularModels.radical, LogRegularModels.spanIn, Set.mem_ofPred_eq, SetLike.mem_coe] at h1 ⊢
    obtain ⟨-, n, hn⟩ := h1
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hn
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    have hr' : (r : L) = s ^ n * g⁻¹ := by
      rw [← hr, mul_inv_cancel_right₀ hg0]
    have hrw := cb_hw_mul hμ (cb_hw_pow hμ hl n) (cb_hw_inv hgw)
    rw [← hr'] at hrw
    have hrR : (r : L) ∈ R := hF1 r.2 hrw
    refine ⟨hAoR (hSA hs), n, Submodule.mem_span_singleton.2 ⟨⟨r, hrR⟩, ?_⟩⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hr
  have hTAo : ∀ y ∈ Submodule.span o.chartAlgebra S, y ∈ o.chartAlgebra := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hSA hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem a.2 hx
  have hTR : ∀ y ∈ Submodule.span o.chartAlgebra S, y ∈ Submodule.span R S := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx =>
      have h := Submodule.smul_mem (Submodule.span R S) (⟨a, hAoR a.2⟩ : R) hx
      rw [Subalgebra.smul_def, smul_eq_mul] at h ⊢
      exact h
  have hspanR : ∀ y ∈ Submodule.span R S, y ∈ R := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hAoR (hSA hx)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul a x _ hx => rw [Subalgebra.smul_def, smul_eq_mul]; exact mul_mem a.2 hx
  have ht := F.transcendental
  have hinvA := o.chartAlgebra_invariant
  have hproj : ∀ y : o.chartAlgebra, (y : L) ∈ Submodule.span o.chartAlgebra S → ∀ m : ℤ,
      weightProjection F.embedding ht o.chartAlgebra hinvA m y ∈ Submodule.span o.chartAlgebra S := by
    have key : ∀ x (hx : x ∈ Submodule.span o.chartAlgebra S) (c : o.chartAlgebra) (m : ℤ),
        weightProjection F.embedding ht o.chartAlgebra hinvA m (c * ⟨x, hTAo x hx⟩) ∈
          Submodule.span o.chartAlgebra S := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro c m
        obtain ⟨l, hl⟩ := hSw x hx
        have h := weightProjection_mul_homogeneous F.embedding ht o.chartAlgebra hinvA (n := m - l) c
          (b := ⟨x, hSA hx⟩) hl
        rw [sub_add_cancel] at h
        rw [h]
        have hmem := Submodule.smul_mem (Submodule.span o.chartAlgebra S)
          (⟨_, weightProjection_mem F.embedding ht o.chartAlgebra hinvA (m - l) c⟩ : o.chartAlgebra)
          (Submodule.subset_span hx)
        rw [Subalgebra.smul_def, smul_eq_mul] at hmem
        exact hmem
      | zero =>
        intro c m
        have h0 : (c * ⟨0, hTAo 0 (zero_mem _)⟩ : o.chartAlgebra) = 0 := by ext; simp
        rw [h0, weightProjection_zero]
        exact zero_mem _
      | add x y hx' hy' hx hy =>
        intro c m
        have h0 : (c * ⟨x + y, hTAo _ (add_mem hx' hy')⟩ : o.chartAlgebra) =
            c * ⟨x, hTAo x hx'⟩ + c * ⟨y, hTAo y hy'⟩ := by ext; simp [mul_add]
        rw [h0, weightProjection_add]
        exact add_mem (hx c m) (hy c m)
      | smul a x hx' hx =>
        intro c m
        have h0 : (c * ⟨a • x, hTAo _ (Submodule.smul_mem _ a hx')⟩ : o.chartAlgebra) =
            (c * a) * ⟨x, hTAo x hx'⟩ := by ext; simp [Subalgebra.smul_def, mul_assoc]
        rw [h0]
        exact hx (c * a) m
    intro y hy m
    have h := key y hy 1 m
    simpa using h
  obtain ⟨Q, hQ, hLoQ⟩ : ∃ Q, Q.IsPrime ∧ o.localAlgebra = LogRegularModels.localizationAt o.chartAlgebra Q := by
    have h := o.localAlgebra_mem_spec
    unfold LogRegularModels.spec at h
    exact h
  have one_nm : (1 : o.chartAlgebra) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).2 h)
  have hden : ∀ x ∈ Submodule.span o.localAlgebra S, ∃ b : o.chartAlgebra, b ∉ Q ∧
      (b : L) * x ∈ Submodule.span o.chartAlgebra S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact ⟨1, one_nm, by simpa using Submodule.subset_span hx⟩
    | zero => exact ⟨1, one_nm, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, hbx⟩ := hx
      obtain ⟨b', hb', hby⟩ := hy
      refine ⟨b * b', fun h => (hQ.mem_or_mem h).elim hb hb', ?_⟩
      have e : ((b * b' : o.chartAlgebra) : L) * (x + y) =
          b' • ((b : L) * x) + b • ((b' : L) * y) := by
        simp only [Subalgebra.smul_def, smul_eq_mul]; push_cast; ring
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ hbx) (Submodule.smul_mem _ _ hby)
    | smul r x _ hx =>
      obtain ⟨b, hb, hbx⟩ := hx
      have hr : (r : L) ∈ LogRegularModels.localizationAt o.chartAlgebra Q := by rw [← hLoQ]; exact r.2
      obtain ⟨a, d, hd, e⟩ := cb_exists_mul_eq hQ hr
      refine ⟨d * b, fun h => (hQ.mem_or_mem h).elim hd hb, ?_⟩
      have e2 : ((d * b : o.chartAlgebra) : L) * (r • x) = a • ((b : L) * x) := by
        simp only [Subalgebra.smul_def, smul_eq_mul]; push_cast; rw [← e]; ring
      rw [e2]
      exact Submodule.smul_mem _ _ hbx
  have hc : ∀ {w : ℤ} {h : L}, h ∈ o.localAlgebra → HasMuWeight F.embedding F.gradingElement w h →
      h ∈ Submodule.span o.localAlgebra S → h ∈ Submodule.span R S := by
    intro w h hhLo hhw hhS
    obtain ⟨u, hu, a, haA, haw, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hhLo hhw
    have hu0 : u ≠ 0 := hu.2.1
    have huinvLo : F.embedding u⁻¹ ∈ o.localAlgebra := by
      have h1 : u⁻¹ ∈ o.localAlgebra.comap F.embedding := by rw [o.comap_localAlgebra]; exact hu.2.2
      exact h1
    have haS : a ∈ Submodule.span o.localAlgebra S := by
      have h1 := Submodule.smul_mem _ (⟨_, huinvLo⟩ : o.localAlgebra) hhS
      rw [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one,
        one_mul] at h1
      exact h1
    obtain ⟨b, hbQ, hbT⟩ := hden a haS
    obtain ⟨l, hl⟩ : ∃ l : ℤ, (⟨weightProjection F.embedding ht o.chartAlgebra hinvA l b,
        weightProjection_mem F.embedding ht o.chartAlgebra hinvA l b⟩ : o.chartAlgebra) ∉ Q := by
      by_contra hall
      push Not at hall
      obtain ⟨s, hs⟩ := sum_weightProjection F.embedding ht o.chartAlgebra hinvA b
      apply hbQ
      have hsum : b = ∑ m ∈ s, (⟨weightProjection F.embedding ht o.chartAlgebra hinvA m b,
          weightProjection_mem F.embedding ht o.chartAlgebra hinvA m b⟩ : o.chartAlgebra) := by
        apply Subtype.ext
        rw [AddSubmonoidClass.coe_finsetSum]
        exact (hs s le_rfl).symm
      rw [hsum]
      exact Q.sum_mem fun m _ => hall m
    have hblw := weightProjection_weight F.embedding ht o.chartAlgebra hinvA l b
    have hblA := weightProjection_mem F.embedding ht o.chartAlgebra hinvA l b
    have hblaT : weightProjection F.embedding ht o.chartAlgebra hinvA l b * a ∈
        Submodule.span o.chartAlgebra S := by
      have h1 := hproj (b * ⟨a, haA⟩) (by simpa using hbT) (l + w)
      rw [weightProjection_mul_homogeneous F.embedding ht o.chartAlgebra hinvA b (b := ⟨a, haA⟩) haw] at h1
      exact h1
    have hunit : LogRegularModels.IsUnitIn o.localAlgebra
        (weightProjection F.embedding ht o.chartAlgebra hinvA l b) := by
      rw [hLoQ]; exact cb_isUnitIn_loc hl
    obtain ⟨c, hcA, -, u', hu', hbc⟩ := (o.isU hblA hblw).1 hunit
    have hu'0 : u' ≠ 0 := hu'.2.1
    have hinvR : F.embedding u'⁻¹ ∈ R := hle hu'.2.2
    have hkey : a = (c * F.embedding u'⁻¹) * (weightProjection F.embedding ht o.chartAlgebra hinvA l b * a) := by
      calc a = (weightProjection F.embedding ht o.chartAlgebra hinvA l b * c) * F.embedding u'⁻¹ * a := by
            rw [hbc, ← map_mul, mul_inv_cancel₀ hu'0, map_one, one_mul]
        _ = _ := by ring
    have haR : a ∈ Submodule.span R S := by
      rw [hkey]
      have h1 := Submodule.smul_mem (Submodule.span R S)
        (⟨c * F.embedding u'⁻¹, R.mul_mem (hAoR hcA) hinvR⟩ : R) (hTR _ hblaT)
      rw [Subalgebra.smul_def, smul_eq_mul] at h1
      exact h1
    have h1 := Submodule.smul_mem (Submodule.span R S) (⟨F.embedding u, hle hu.1⟩ : R) haR
    rw [Subalgebra.smul_def, smul_eq_mul] at h1
    exact h1
  rw [hBR]
  apply LogCharts.EtaleLogCharts.rad_eq_of_mem_rad
  · intro y hy
    exact hspanR y hy
  · exact Set.singleton_subset_iff.2 hgR
  · intro t ht
    exact ToricResolution.StarCharts.rad_spanIn_subset hb
      (ToricResolution.StarCharts.mem_rad_of_mem (hspanR t ht) ht)
  · intro t ht
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    have h1 : g ∈ LogRegularModels.radical o.localAlgebra (Wd.boundary o.localAlgebra) := by
      rw [hrad]
      exact ToricResolution.StarCharts.mem_rad_of_mem hgLo rfl
    rw [hBo] at h1
    simp only [LogRegularModels.radical, LogRegularModels.spanIn, Set.mem_ofPred_eq, SetLike.mem_coe,
      Submodule.span_eq] at h1 ⊢
    obtain ⟨-, n, hn⟩ := h1
    exact ⟨hgR, n, hc (pow_mem hgLo n) (cb_hw_pow hμ hgw n) hn⟩

end Desingularization.WeakFactorization.WallCharts
