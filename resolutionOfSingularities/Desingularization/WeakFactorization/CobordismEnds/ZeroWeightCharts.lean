import Desingularization.WeakFactorization.CobordismEnds.IdealChartsOverPoints
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.CobordismEnds
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

section
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {a₀ b₀ : ℕ} {J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k L}

private theorem zw_mem_localizationAt {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {A : Subalgebra k' K'}
    {p : Ideal A} [hp : p.IsPrime] {x : K'} (hx : x ∈ _root_.Desingularization.LogRegularModels.localizationAt A p) :
    ∃ a ∈ A, ∃ b : A, b ∉ p ∧ x = a / (b : K') := by
  unfold _root_.Desingularization.LogRegularModels.localizationAt at hx
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one p).mpr h)
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hA | ⟨b, hb, rfl⟩
    · exact ⟨x, hA, 1, h1, by simp⟩
    · exact ⟨1, A.one_mem, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k' K' r, A.algebraMap_mem r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    have hb0 : (b : K') ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
    have hb0' : (b' : K') ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact p.zero_mem)
    refine ⟨a * b' + a' * b, A.add_mem (A.mul_mem ha b'.2) (A.mul_mem ha' b.2), b * b',
      fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    field_simp
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨a', ha', b', hb', rfl⟩ := hy
    refine ⟨a * a', A.mul_mem ha ha', b * b', fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    push_cast
    rw [div_mul_div_comm]

private theorem zw_mem_of_mem_spanIn_one {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {A : Subalgebra k' K'}
    {y : K'} (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn A {1}) : y ∈ A := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hy
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  simp [Subalgebra.smul_def]

private theorem zw_mem_spanIn_one {k' K' : Type u} [Field k'] [Field K'] [Algebra k' K'] {A : Subalgebra k' K'}
    {y : K'} (hy : y ∈ A) : y ∈ _root_.Desingularization.LogRegularModels.spanIn A {1} := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact Submodule.mem_span_singleton.mpr ⟨⟨y, hy⟩, by simp [Subalgebra.smul_def]⟩

private theorem zw_mul_constantTerm (G : GradedExtension k K L) (V' : Subalgebra k K) {A : Subalgebra k L}
    (hInv : G.grading.IsInvariant A)
    (hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter G.embedding V' G.gradingElement)
    {x b : L} {m : ℤ} (hx : x ∈ G.homogeneousPart m) (hb : b ∈ A) (hxb : x * b ∈ A) :
    x * G.embedding (constantTerm G V' ⟨b, hAC hb⟩) ∈ A ∧
      (m = 0 → G.embedding (constantTerm G V' ⟨x * b, hAC hxb⟩) = x * G.embedding (constantTerm G V' ⟨b, hAC hb⟩)) := by
  obtain ⟨s, c, hc, hbs⟩ := (grading_properties (k := k)).decomp hInv hb
  subst hbs
  have hsum := map_constantTerm_sum G V' hAC s c hc hb
  set M : Fin 1 → ℤ := fun _ => m with hM
  have hxM : x ∈ G.grading.pc M := by
    rw [Desingularization.WeakFactorization.InvariantCharts.component_eq_deg]; exact hx
  let c' : (Fin 1 → ℤ) → L := fun l => if l - M ∈ s then x * c (l - M) else 0
  have hc'pc : ∀ l, c' l ∈ G.grading.pc l := by
    intro l
    by_cases hl : l - M ∈ s
    · have := G.grading.mul M (l - M) x (c (l - M)) hxM (hc _).1
      simp only [c', if_pos hl]
      simpa using this
    · simp only [c', if_neg hl]; exact Submodule.zero_mem _
  have hsum' : ∑ l ∈ s.map (Equiv.addRight M).toEmbedding, c' l = x * ∑ l ∈ s, c l := by
    rw [Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [c', hl]
  have hcomp := (grading_properties (k := k)).comp (S := {1}) (s.map (Equiv.addRight M).toEmbedding) c' hInv
    (fun f hf => ⟨0, by rw [Set.mem_singleton_iff.mp hf]; exact G.grading.one⟩) hc'pc
    (by rw [hsum']; exact zw_mem_spanIn_one hxb)
  have hmem : ∀ l ∈ s, x * c l ∈ A := by
    intro l hl
    have := zw_mem_of_mem_spanIn_one (hcomp (l + M) (by simp only [Finset.mem_map_equiv]; simpa using hl))
    simpa [c', hl] using this
  refine ⟨?_, ?_⟩
  · rw [hsum]
    split_ifs with h0
    · exact hmem _ h0
    · rw [mul_zero]; exact A.zero_mem
  · intro hm0
    let d : (Fin 1 → ℤ) → L := fun l => if l ∈ s then x * c l else 0
    have hd : ∀ l, d l ∈ G.grading.pc l ∧ d l ∈ A := by
      intro l
      by_cases hl : l ∈ s
      · refine ⟨?_, by simp only [d, if_pos hl]; exact hmem l hl⟩
        have := G.grading.mul M l x (c l) hxM (hc l).1
        have hM0 : M = 0 := by funext j; simp [hM, hm0]
        simp only [d, if_pos hl]
        simpa [hM0] using this
      · simp only [d, if_neg hl]; exact ⟨Submodule.zero_mem _, A.zero_mem⟩
    have e : x * ∑ l ∈ s, c l = ∑ l ∈ s, d l := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl => by simp [d, hl]
    have hdA : ∑ l ∈ s, d l ∈ A := e ▸ hxb
    have key : (⟨x * ∑ l ∈ s, c l, hAC hxb⟩ :
        Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter G.embedding V' G.gradingElement) =
        ⟨∑ l ∈ s, d l, hAC hdA⟩ := Subtype.ext e
    rw [key, map_constantTerm_sum G V' hAC s d hd hdA, hsum]
    split_ifs with h0
    · simp [d, h0]
    · rw [mul_zero]

theorem liesOverIdealChart_of_zero_weight (hH : CobordismConditions k F Y I a₀ b₀ J0 Jinf D) (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) {R : Subalgebra k L}
    (hRB : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf))
    (h0 : 0 ∈ weightSet F.embedding F.gradingElement Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1)) (a₀ + b₀ + 1) R) : LiesOverIdealChart F Y I R := by
  classical
  obtain ⟨-, R0, hR0Y, hRR0, g, hgE, hg0, hext⟩ := h0
  have hRloc := Desingularization.WeakFactorization.InvariantCharts.isLocal_of_mem_normalizedBlowup hRB
  obtain ⟨V, hV, hR0V, hVY⟩ := (variety_properties (k := k)).pt hH.is_variety hR0Y
  have hcoh : ∀ a, _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y (interpolatedIdeals J0 Jinf (a₀ + b₀ + 1) a) := by
    intro a
    exact Desingularization.WeakFactorization.BirationalCobordism.Saturation.isCoherentIdeal_inter
      (subalgebraSpectrum_properties (k := k)) (variety_properties (k := k)) (idealSheaf_properties (k := k))
      hH.is_variety (hH.ideal_at_zero a) (hH.ideal_at_infinity _)
  obtain ⟨s, hsS, hs0, hextS⟩ :=
    Desingularization.WeakFactorization.BirationalCobordism.Saturation.exists_section_generator_of_mem_weights k F
      hH.is_variety hcoh hV hVY hRloc hR0V hRR0 (a := 0) ⟨Nat.zero_le _, R0, hR0Y, hRR0, g, hgE, hg0, hext⟩
  set i := F.embedding with hi
  set z := F.gradingElement with hz
  set n := a₀ + b₀ + 1 with hn
  set E := interpolatedIdeals J0 Jinf n with hE
  set h : L := i s * z ^ 0 with hh
  have hP : IsProductOfSections i z V E n 1 0 h :=
    ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp, fun _ => s, fun _ => hsS, fun _ => hs0, by simp [hh]⟩
  obtain ⟨hAch, hAinv, hspec⟩ := hD hH V hV hVY 1 0 one_pos h hP
  set A := chartAlgebra i z V E n 1 h with hA
  have hsV : s ∈ V := hsS.1
  have hRA : R ∈ _root_.Desingularization.LogRegularModels.spec A := by
    rw [hspec]
    refine ⟨hRB, ⟨R0, hR0V, hRR0⟩, ?_⟩
    rw [Desingularization.WeakFactorization.InvariantCharts.homogenizedIdeal_pow_eq_span F hextS 1, pow_one]
  
  have hs1 : s ∈ sections V (coefficientPower E n 1 1) := by
    refine ⟨hsV, fun R' hR' => ?_⟩
    have hR'Y := hVY hR'
    have hsE0 := hsS.2 R' hR'
    have hsE1 : s ∈ E 1 R' := by
      refine ⟨hH.monomial_at_zero 0 R' hR'Y hsE0.1, ?_⟩
      have h1 := hH.generates_at_infinity n (by omega) R' hR'Y
      have h2 := hH.generates_at_infinity (n - 1) (by omega) R' hR'Y
      have : Jinf (n - 1) R' = Jinf n R' := by rw [h1, h2]
      rw [this]; exact hsE0.2
    unfold coefficientPower
    refine Submodule.subset_span ⟨fun _ => 1, fun _ => Nat.le_add_left 1 _, by simp, fun _ => s, fun _ => hsE1, by simp⟩
  have hzA : z ∈ A := by
    have := Desingularization.WeakFactorization.BirationalCobordism.Saturation.homogeneous_div_mem_chartAlgebra
      (i := i) (z := z) (V := V) (E := E) (n := n) (d := 1) (h := h) (e' := 1) (by omega) hs1
    have hs0' : i s ≠ 0 := by simpa using hs0
    have e : i s * z ^ 1 / h = z := by rw [hh]; field_simp
    rwa [e] at this
  have hawd := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k hV hsV hs0
  set V' := Desingularization.SemistableReduction.BirationalAlgebra.away V s with hV'
  have hVV' : V ≤ V' := fun x hx => by
    rw [hV']; unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    exact Algebra.subset_adjoin (Or.inl hx)
  have hsinv : s⁻¹ ∈ V' := by
    rw [hV']; unfold Desingularization.SemistableReduction.BirationalAlgebra.away
    exact Algebra.subset_adjoin (Or.inr rfl)
  have hC := Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.isChart_adjoinParameter i hawd.1
    F.transcendental F.adjoin_eq_top
  have hAC : A ≤ Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i V' z := by
    rw [hA]; unfold chartAlgebra
    apply Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.normalize_le_of_le_of_isNormal
    · rw [Algebra.adjoin_le_iff]
      rintro x (⟨v, hv, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_mem_adjoinParameter i z (hVV' hv)
      · obtain ⟨e, -, g', hg', rfl⟩ := hy
        have hs0' : i s ≠ 0 := by simpa using hs0
        have e1 : i g' * z ^ e / h = i (g' * s⁻¹) * z ^ e := by
          rw [hh, map_mul, map_inv₀]; field_simp
        beta_reduce
        rw [e1]
        exact Subalgebra.mul_mem _
          (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_mem_adjoinParameter i z
            (V'.mul_mem (hVV' hg'.1) hsinv))
          (Subalgebra.pow_mem _ (Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter i V' z) e)
    · exact fun x hx => hC.2.2 x hx
  set φ : A →+* A := constantTermEndomorphism F V' hAinv hAC with hφ
  have hφv : ∀ a : A, (φ a : L) = i (constantTerm F V' ⟨a, hAC a.2⟩) := fun a =>
    coe_constantTermEndomorphism F V' hAinv hAC a
  have hAR : A ≤ R := by
    obtain ⟨p', _, hRp'⟩ := hRA
    rw [hRp']; unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨p, hp, hpiff, -, -⟩ := (subalgebraSpectrum_properties (k := k)).atPrime hAR hRA
  set p₀ : Ideal A := Ideal.comap φ p with hp₀
  haveI : p₀.IsPrime := Ideal.comap_isPrime φ p
  set R₀ := _root_.Desingularization.LogRegularModels.localizationAt A p₀ with hR₀
  have hR₀A : R₀ ∈ _root_.Desingularization.LogRegularModels.spec A := ⟨p₀, inferInstance, rfl⟩
  have hR₀B : R₀ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine i z Y)
      (gradedIdeal i z Y J0 Jinf) := by
    have := hR₀A; rw [hspec] at this; exact this.1
  have hR₀loc := Desingularization.WeakFactorization.InvariantCharts.isLocal_of_mem_normalizedBlowup hR₀B
  have hne : ∀ {P : Ideal A} [P.IsPrime] (b : A), b ∉ P → (b : L) ≠ 0 := by
    intro P _ b hb h0
    exact hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
  have hRmem : ∀ a ∈ A, ∀ b : A, b ∉ p → a / (b : L) ∈ R := by
    intro a ha b hb
    have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R (b : L) := by
      by_contra hcon; exact hb ((hpiff b).mpr hcon)
    rw [div_eq_mul_inv]; exact R.mul_mem (hAR ha) hu.2.2
  have hR₀mem : ∀ a ∈ A, ∀ b : A, b ∉ p₀ → a / (b : L) ∈ R₀ := by
    intro a ha b hb
    rw [div_eq_mul_inv, hR₀]; unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))
  have hT : ∀ (x : L) (m : ℤ), x ∈ F.homogeneousPart m → x ∈ R₀ → x ∈ R := by
    intro x m hxm hx
    obtain ⟨a, ha, b, hb, rfl⟩ := zw_mem_localizationAt hx
    have hb0 := hne b hb
    have hxb : a / (b : L) * b ∈ A := by rw [div_mul_cancel₀ _ hb0]; exact ha
    obtain ⟨h1, -⟩ := zw_mul_constantTerm F V' hAinv hAC hxm b.2 hxb
    have hc : φ b ∉ p := hb
    have hc0 := hne (φ b) hc
    rw [← hφv b] at h1
    have : a / (b : L) = (a / (b : L) * (φ b : L)) / (φ b : L) := by field_simp
    rw [this]
    exact hRmem _ h1 _ hc
  have hφz : φ ⟨z, hzA⟩ = 0 := by
    apply Subtype.ext
    rw [hφv]
    have := constantTerm_parameter F V'
    simp only [ZeroMemClass.coe_zero]
    rw [show (⟨(⟨z, hzA⟩ : A), hAC hzA⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i V' z) =
      ⟨F.gradingElement, Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.parameter_mem_adjoinParameter F.embedding V' F.gradingElement⟩ from rfl, this]
    simp
  
  have hVR0 : V ≤ R0 := by
    obtain ⟨q', _, hq'⟩ := hR0V
    rw [hq']; unfold _root_.Desingularization.LogRegularModels.localizationAt
    exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨q, hq, hqiff, hR0eq, -⟩ := (subalgebraSpectrum_properties (k := k)).atPrime hVR0 hR0V
  have hmapA : ∀ {c : K}, c ∈ V → i c ∈ A := fun hc =>
    Desingularization.WeakFactorization.BirationalCobordism.Saturation.map_mem_chartAlgebra hc
  have hφmap : ∀ {c : K} (hc : c ∈ V), (φ ⟨i c, hmapA hc⟩ : L) = i c := by
    intro c hc
    rw [hφv]
    have := constantTerm_map F V' (hVV' hc)
    rw [show (⟨((⟨i c, hmapA hc⟩ : A) : L), hAC (hmapA hc)⟩ : Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.adjoinParameter i V' z) =
      ⟨F.embedding c, Desingularization.WeakFactorization.CobordismExistence.ParameterCharts.map_mem_adjoinParameter F.embedding F.gradingElement (hVV' hc)⟩ from rfl, this]
  have hR0R₀le : R0.map i ≤ R₀ := by
    rintro x ⟨y, hy, rfl⟩
    rw [hR0eq] at hy
    obtain ⟨v, hv, w, hw, rfl⟩ := zw_mem_localizationAt hy
    have hw0 : (w : K) ≠ 0 := fun h0 => hw (by rw [show w = 0 from Subtype.ext h0]; exact q.zero_mem)
    have hwu : _root_.Desingularization.LogRegularModels.IsUnitIn R0 (w : K) := by
      by_contra hcon; exact hw ((hqiff w).mpr hcon)
    have hiwu : _root_.Desingularization.LogRegularModels.IsUnitIn R (i w) := by
      refine ⟨hAR (hmapA w.2), by simpa using hw0, ?_⟩
      rw [← map_inv₀]; exact hRR0.1 ⟨_, hwu.2.2, rfl⟩
    have hwp : (⟨i w, hmapA w.2⟩ : A) ∉ p₀ := by
      intro hcon
      have h2 : φ ⟨i w, hmapA w.2⟩ ∈ p := hcon
      have h3 : φ ⟨i w, hmapA w.2⟩ = ⟨i w, hmapA w.2⟩ := Subtype.ext (hφmap w.2)
      rw [h3] at h2
      exact (hpiff _).mp h2 hiwu
    have := hR₀mem (i v) (hmapA hv) ⟨i w, hmapA w.2⟩ hwp
    simpa [map_div₀] using this
  have hR₀R0 : LiesOver i R₀ R0 := by
    refine ⟨hR0R₀le, fun x hx => ⟨hR0R₀le hx.1, fun hu => ?_⟩⟩
    obtain ⟨y, -, rfl⟩ := hx.1
    have hinv : (i y)⁻¹ ∈ R := by
      refine hT _ 0 ?_ hu.2.2
      rw [← map_inv₀]
      exact Desingularization.WeakFactorization.InvariantCharts.map_mem_deg_zero F _
    exact (hRR0.2 hx).2 ⟨(hRR0.2 hx).1, hu.2.1, hinv⟩
  
  obtain ⟨R₁, hR₁, hdom⟩ := hH.dominates R₀ hR₀B
  obtain ⟨-, RY, hRY, hR₁RY, hcases⟩ :=
    Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.mem_cobordismBlowup_cases F I hH.is_variety hR₁
  have hR₀RY : LiesOver i R₀ RY :=
    Desingularization.WeakFactorization.CobordismExistence.CobordismBlowup.liesOver_of_dominates i hdom hR₁RY
  have hRYeq : RY = R0 :=
    Desingularization.WeakFactorization.InvariantCharts.center_unique hH.is_variety hR₀loc hRY hR0Y hR₀RY hR₀R0
  subst hRYeq
  have hz0 : z ≠ 0 := parameter_ne_zero F
  rcases hcases with hc1 | ⟨-, hc2⟩ | ⟨t, ht, ht0, hzt, hft⟩
  · exfalso
    obtain ⟨a, ha, b, hb, hab⟩ := zw_mem_localizationAt (hdom.1 hc1)
    have hb0 := hne b hb
    have hb' : b = ⟨z, hzA⟩ * ⟨a, ha⟩ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul]
      rw [← hz] at hab
      try rw [← hi] at hab
      field_simp at hab
      linear_combination hab
    apply hb
    show φ b ∈ p
    rw [hb', map_mul, hφz, zero_mul]; exact p.zero_mem
  · exfalso
    obtain ⟨t, ht, ht0⟩ := exists_ne_zero_mem_ideal hH.is_variety hH.is_ideal hRY
    obtain ⟨a, ha, b, hb, hab⟩ := zw_mem_localizationAt (hdom.1 (hc2 t ht))
    have hb0 := hne b hb
    have hit0 : i t ≠ 0 := by simpa using ht0
    have hprod : i t * (b : L) = z * a := by
      rw [← hz] at hab
      try rw [← hi] at hab
      field_simp at hab
      linear_combination hab
    have hxb : i t * (b : L) ∈ A := by rw [hprod]; exact A.mul_mem hzA ha
    obtain ⟨-, h2⟩ := zw_mul_constantTerm F V' hAinv hAC
      (Desingularization.WeakFactorization.InvariantCharts.map_mem_deg_zero F t) b.2 hxb
    have h3 := h2 rfl
    have h4 : (φ ⟨i t * b, hxb⟩ : L) = 0 := by
      have e : (⟨i t * b, hxb⟩ : A) = ⟨z, hzA⟩ * ⟨a, ha⟩ := Subtype.ext (by simpa using hprod)
      rw [e, map_mul, hφz, zero_mul]; rfl
    rw [hφv] at h4
    rw [h4, ← hφv b] at h3
    have h5 : (φ b : L) = 0 := by
      rcases mul_eq_zero.mp h3.symm with h | h
      · exact absurd h hit0
      · exact h
    apply hb
    show φ b ∈ p
    rw [show φ b = 0 from Subtype.ext h5]; exact p.zero_mem
  · refine ⟨RY, hRY, hRR0, t, ht, ht0, ?_, fun f hf => ?_⟩
    · refine hT _ 1 ?_ (hdom.1 hzt)
      have e : z / i t = i t⁻¹ * z ^ (1 : ℤ) := by rw [map_inv₀, zpow_one]; ring
      rw [e]
      exact Desingularization.WeakFactorization.InvariantCharts.monomial_mem_deg F _ _
    · refine hT _ 0 ?_ (hdom.1 (hft f hf))
      rw [← map_div₀]
      exact Desingularization.WeakFactorization.InvariantCharts.map_mem_deg_zero F _

end

theorem zeroWeightLiesOverIdealChart : ZeroWeightLiesOverIdealChart k := by
  intro K L _ _ _ _ F Y I a₀ b₀ J0 Jinf D hH hD R hRB h0
  exact liesOverIdealChart_of_zero_weight hH hD hRB h0

end Desingularization.WeakFactorization.CobordismEnds
