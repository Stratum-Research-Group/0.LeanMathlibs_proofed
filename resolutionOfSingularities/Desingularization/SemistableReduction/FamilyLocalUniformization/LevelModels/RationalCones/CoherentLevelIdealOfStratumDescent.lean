import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CoherentLevelIdealOfSpreadOut
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.VerticalBaseChange
open scoped NNReal BigOperators

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_isStratumPoint_of_isUnitIn_of_le (hT : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k) {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K} {V : Desingularization.LogRegularModels.Model k K} (hG : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsGoodModelOver X π₀ V)
    (hup : ∀ S ∈ V, ∀ S' ∈ V, S ≤ S' → Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) S ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) S')
    {R η η' : Subalgebra k K} (hR : R ∈ V) (hη : η ∈ V) (hη' : η' ∈ V) (hRη : R ≤ η) (hRη' : R ≤ η')
    (hs : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η) (hs' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η')
    (hu : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R, Desingularization.LogRegularModels.IsUnitIn η m → Desingularization.LogRegularModels.IsUnitIn R m) : η ≤ η' := by
  have hA : ∀ ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) R, η ≤ ξ := by
    intro ξ hξ
    obtain ⟨⟨m, hm, hmu, hz⟩, -⟩ := hT.gen K X π₀ V hG R hR η hη hRη
    refine (hz ξ hξ).2 ?_
    have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ := Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem hG.2.2.1 hξ.1
    have hmξ := hup R hR ξ hξ.1 hξ.2.1 hm
    have hUR := hu m hm hmu
    have hUξ : Desingularization.LogRegularModels.IsUnitIn ξ m := ⟨hξ.2.1 hUR.1, hUR.2.1, hξ.2.1 hUR.2.2⟩
    exact ((hT.ordF K (Desingularization.LogRegularModels.pullback X π₀) ξ hpt hξ.2.2).1 m hmξ m hmξ).2.2.2.2 hUξ
  obtain ⟨⟨m, hm, -, hz'⟩, -⟩ := hT.gen K X π₀ V hG R hR η' hη' hRη'
  obtain ⟨ρ, hρV, hηρ, hρs, -, hρz⟩ := hT.face K X π₀ V hG η hη m (hup R hR η hη hRη hm)
  have hcomps : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) ρ = Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) η' := by
    ext ξ
    constructor
    · rintro ⟨hξV, hρξ, hξc⟩
      have hξη : ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) η := ⟨hξV, le_trans hηρ hρξ, hξc⟩
      have h0 := (hρz ξ hξη).1 hρξ
      have hξR : ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξV, le_trans hRη (le_trans hηρ hρξ), hξc⟩
      exact ⟨hξV, (hz' ξ hξR).2 h0, hξc⟩
    · rintro ⟨hξV, hη'ξ, hξc⟩
      have hξR : ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξV, le_trans hRη' hη'ξ, hξc⟩
      have h0 := (hz' ξ hξR).1 hη'ξ
      have hξη : ξ ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.components V (Desingularization.LogRegularModels.pullback X π₀) η := ⟨hξV, hA ξ hξR, hξc⟩
      exact ⟨hξV, (hρz ξ hξη).2 h0, hξc⟩
  have := hT.uniq K X π₀ V hG R hR ρ hρV η' hη' (le_trans hRη hηρ) hRη' hρs hs' hcomps
  rw [← this]
  exact hηρ

theorem mem_and_spanIn_subset_radical_of_le {S S' : Subalgebra k K} (h : S ≤ S') {t m : K} (ht : t ∈ S)
    (hm : m ∈ S ∧ m ≠ 0 ∧ Desingularization.LogRegularModels.spanIn S {t} ⊆ Desingularization.LogRegularModels.radical S {m}) : m ∈ S' ∧ m ≠ 0 ∧ Desingularization.LogRegularModels.spanIn S' {t} ⊆ Desingularization.LogRegularModels.radical S' {m} := by
  obtain ⟨hmS, hm0, hrad⟩ := hm
  obtain ⟨-, n, hn⟩ := hrad (Submodule.subset_span rfl : t ∈ Desingularization.LogRegularModels.spanIn S {t})
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
  refine ⟨h hmS, hm0, fun x hx => ?_⟩
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨by rw [Subalgebra.smul_def, smul_eq_mul]; exact S'.mul_mem b.2 (h ht), n, ?_⟩
  refine Submodule.mem_span_singleton.2 ⟨b ^ n * ⟨a, h a.2⟩, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Subalgebra.coe_mul, SubmonoidClass.coe_pow] at ha ⊢
  rw [mul_pow, mul_assoc, ha]

theorem monomials_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} (h : π S = π' S) : Desingularization.LogRegularModels.monomials π S = Desingularization.LogRegularModels.monomials π' S := by
  unfold Desingularization.LogRegularModels.monomials
  rw [h]

theorem isStratumPoint_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {S : Subalgebra k K} (h : π S = π' S) :
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint π S ↔ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint π' S := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint Desingularization.LogRegularModels.IsLogRegular
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_congr h, h]

theorem isUnitIn_prod {ι : Type*} (s : Finset ι) (f : ι → K) {S : Subalgebra k K} (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn S (f i)) :
    Desingularization.LogRegularModels.IsUnitIn S (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact ⟨S.one_mem, one_ne_zero, by rw [inv_one]; exact S.one_mem⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_mul_of_subalgebra (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end

theorem existsChartStrataGeneralize_of_stratumDescends (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsChartStrataGeneralize.{u} := by
  intro p _ kk _ _ _ g K _ _ L V s R hF hV hG hGLs hRV hRv
  classical
  have hB := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.chartSpectrumProperties kk p
  have hVar := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.varietyProperties kk p
  have hI := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.idealSheafProperties kk p
  have hT := Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.localToricStructure kk p
  have hGL : ∀ R' ∈ V, Desingularization.SemistableReduction.LevelSubrings.IsVertical g R' → Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.HasLogCoordinatesAtLevel L R' := fun R' h1 h2 => (hGLs R' h1 h2).1
  obtain ⟨hvert, hGS, -, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus_isGoodModelOver_of_hasLogCoordinatesAtLevel p L V s hF hGL ⟨R, hRV, hRv⟩
  have hpull : ∀ S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal S = L.uniformizerIdeal S :=
    fun S hS => hI.pull_self hGS.1 hGS.2.1 hS
  have hup : ∀ S ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, ∀ S' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s, S ≤ S' →
      Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) S ⊆ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) S' := by
    intro S hS S' hS' hle m hm
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_congr (hpull S hS)] at hm
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_congr (hpull S' hS')]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_and_spanIn_subset_radical_of_le hle (s.pin S hS.1) hm
  have hPt : ∀ R' ∈ V, ∀ L' : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, L ≤ L' → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint (L'.comapSubalgebra R') := fun R' hR' L' hL' =>
    Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.OrderLattices.isPoint_of_mem (hSp kk g K L' V hV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' s.cov)).some.var
      ((hSp kk g K L' V hV (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.spaceIsOfLevel_mono hL' s.cov)).some.sub R' hR')
  obtain ⟨η, hηsp, hηs, hηu, hηup, -, -⟩ :=
    hSD p kk g K L R hF hRv (s.lev R hRV hRv) (hGL R hRV hRv) (hPt R hRV)
  have hR𝒱 : L.comapSubalgebra R ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s := hvert _ (s.sub R hRV) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.formUniformizer_mem_nonUnits_of_isVertical L hRv)
  obtain ⟨A, hA, hRA, hA𝒱⟩ := hVar.pt hGS.1 hR𝒱
  have hη𝒱 : η ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s := hA𝒱 (hB.trans hRA hηsp)
  have hRη : L.comapSubalgebra R ≤ η := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hηsp
  have hηs' : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.IsStratumPoint (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) η := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStratumPoint_congr (hpull η hη𝒱)).2 hηs
  have hu : ∀ m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) (L.comapSubalgebra R), Desingularization.LogRegularModels.IsUnitIn η m → Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) m := by
    intro m hm hmu
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomials_congr (hpull _ hR𝒱)] at hm
    exact (hηu m hm).1 hmu
  set Bd : Set (Subalgebra kk L.formField) :=
    {η' | η' ∈ Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.strata (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) (Desingularization.LogRegularModels.pullback (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal) ∧ η' ∈ Desingularization.LogRegularModels.spec A ∧ ¬ η ≤ η'} with hBd
  have hBfin : Bd.Finite := (hT.strata L.formField (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) L.uniformizerIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.goodLocus s) hGS).subset fun _ h => h.1
  have hex : ∀ η' ∈ Bd, ∃ a ∈ A, Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) a ∧ ¬ Desingularization.LogRegularModels.IsUnitIn η' a := by
    rintro η' ⟨hs', hsp', hn⟩
    by_contra hcon
    push_neg at hcon
    apply hn
    have hRη' : L.comapSubalgebra R ≤ η' := by
      obtain ⟨q, hq, hRq⟩ := id hRA
      have hRq' := hRq
      rw [hRq]
      apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hsp' hx
      · have hb0 : (b : L.formField) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact q.zero_mem)
        have hbinv : (b : L.formField)⁻¹ ∈ L.comapSubalgebra R := by
          rw [hRq']
          exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
        have hbU : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) b := ⟨Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hRA b.2, hb0, hbinv⟩
        exact (hcon b b.2 hbU).2.2
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.le_of_isStratumPoint_of_isUnitIn_of_le hT hGS hup hR𝒱 hη𝒱 hs'.1 hRη hRη' hηs' hs'.2 hu
  choose! a ha using hex
  set f : L.formField := ∏ η' ∈ hBfin.toFinset, a η' with hfdef
  have hfA : f ∈ A := A.prod_mem fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).1
  have hfU : Desingularization.LogRegularModels.IsUnitIn (L.comapSubalgebra R) f := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_prod _ _ fun η' h => (ha η' (hBfin.mem_toFinset.1 h)).2.1
  have hfn : ∀ η' ∈ Bd, ¬ Desingularization.LogRegularModels.IsUnitIn η' f := by
    intro η' hη' hU
    have hmem : η' ∈ hBfin.toFinset := hBfin.mem_toFinset.2 hη'
    have hAη' : A ≤ η' := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.le_of_mem_spec hB hη'.2.1
    rw [hfdef, ← Finset.mul_prod_erase _ _ hmem] at hU
    exact (ha η' hη').2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_left_of_mul (hAη' (ha η' hη').1)
      (hAη' (A.prod_mem fun x hx => (ha x (hBfin.mem_toFinset.1 (Finset.mem_of_mem_erase hx))).1)) hU)
  obtain ⟨hA', hspec⟩ := hB.away_chart hA hfA hfU.2.1
  refine ⟨_, hA', by rw [hspec]; exact ⟨hRA, hfU⟩,
    fun S hS => (hA𝒱 (by rw [hspec] at hS; exact hS.1)).1, ?_⟩
  intro R₁ hR₁V hR₁v hR₁A
  obtain ⟨η₁, hη₁sp, hη₁s, -, -, hη₁dn, hη₁v⟩ :=
    hSD p kk g K L R₁ hF hR₁v (s.lev R₁ hR₁V hR₁v) (hGL R₁ hR₁V hR₁v) (hPt R₁ hR₁V)
  have hη₁A' := hB.trans hR₁A hη₁sp
  rw [hspec] at hη₁A'
  have hη₁𝒱 := hA𝒱 hη₁A'.1
  have hle : η ≤ η₁ := by
    by_contra hn
    exact hfn η₁ ⟨⟨hη₁𝒱, (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isStratumPoint_congr (hpull η₁ hη₁𝒱)).2 hη₁s⟩, hη₁A'.1, hn⟩ hη₁A'.2
  rw [hηup]
  obtain ⟨C₁⟩ := hG _ (hGLs R₁ hR₁V hR₁v).2
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.baseChangeLocalization_le_of_isVertical L η (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) (fun x hx => ?_) hη₁v ⟨_, C₁.maxl.symm⟩
  have hx' : x ∈ L.comapSubalgebra (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratum g R₁) := by
    rw [hη₁dn]
    exact hle hx
  exact hx'

theorem existsCoherentLevelIdeal_of_stratumDescendsOfGoodLevel (hSp : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.SpreadOutExistsAtLevel.{u}) (hSD : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.StratumDescendsOfGoodLevel.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsCoherentLevelIdeal.{u} :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCoherentLevelIdeal_of_existsChartStrataGeneralize hSp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsCellChart_of_stratumDescends hSp hSD) hSD (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.existsChartStrataGeneralize_of_stratumDescends hSp hSD)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
