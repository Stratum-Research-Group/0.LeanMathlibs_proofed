import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchDataExistenceProperty
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

private theorem subalgebra_le_normalization (B : Subalgebra k K) : B ≤ Desingularization.LogRegularModels.normalization B := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral B x from isIntegral_algebraMap (x := (⟨x, hx⟩ : B)))

private theorem spanIn_eq_of_subset_spanIn {B : Subalgebra k K} {X Y : Set K}
    (h1 : X ⊆ (Submodule.span B Y : Set K)) (h2 : Y ⊆ (Submodule.span B X : Set K)) : _root_.Desingularization.LogRegularModels.spanIn B X = _root_.Desingularization.LogRegularModels.spanIn B Y := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  exact congrArg SetLike.coe (le_antisymm (Submodule.span_le.mpr h1) (Submodule.span_le.mpr h2))

private theorem adjoin_div_le_of_subset_spanIn {B : Subalgebra k K} {X Y : Set K} (s : K)
    (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn B Y) :
    Algebra.adjoin k ((B : Set K) ∪ (fun f => f / s) '' X) ≤ Algebra.adjoin k ((B : Set K) ∪ (fun f => f / s) '' Y) := by
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨f, hf, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · have hf' : f ∈ Submodule.span B Y := h hf
    clear hf
    show f / s ∈ _
    induction hf' using Submodule.span_induction with
    | mem g hg => exact Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)
    | zero => rw [zero_div]; exact zero_mem _
    | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact mul_mem (Algebra.subset_adjoin (Or.inl a.2)) hx

private theorem normalizedBlowupChart_congr_spanIn {B : Subalgebra k K} {X Y : Set K} (s : K)
    (h : _root_.Desingularization.LogRegularModels.spanIn B X = _root_.Desingularization.LogRegularModels.spanIn B Y) :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart B X s =
      Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart B Y s := by
  have hXY : X ⊆ _root_.Desingularization.LogRegularModels.spanIn B Y := by rw [← h]; exact Submodule.subset_span
  have hYX : Y ⊆ _root_.Desingularization.LogRegularModels.spanIn B X := by rw [h]; exact Submodule.subset_span
  unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  rw [le_antisymm (adjoin_div_le_of_subset_spanIn s hXY) (adjoin_div_le_of_subset_spanIn s hYX)]

private theorem exists_finite_subset_spanIn_eq {B : Subalgebra k K} (hB : B.FG) {T : Set K} (hT : T ⊆ B) :
    ∃ G ⊆ T, G.Finite ∧ _root_.Desingularization.LogRegularModels.spanIn B G = _root_.Desingularization.LogRegularModels.spanIn B T := by
  haveI : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType B).mp hB
  haveI : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have hle : Submodule.span B T ≤ Submodule.span B {(1 : K)} := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨x, hT hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩
  haveI : IsNoetherian B (Submodule.span B {(1 : K)}) :=
    isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton 1)
  obtain ⟨t, ht⟩ := (isNoetherian_submodule.mp this) _ hle
  obtain ⟨T0, hT0, htT0⟩ := Submodule.subset_span_finite_of_subset_span (R := B) (s := T) (t := t)
    (by rw [← ht]; exact Submodule.subset_span)
  refine ⟨T0, hT0, T0.finite_toSet, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm (Submodule.span_mono hT0)
  rw [← ht, Submodule.span_le]
  exact htT0

theorem span_insert_congr {A : Subalgebra k K} {X Y : Set K} (x : K) (h : _root_.Desingularization.LogRegularModels.spanIn A X = _root_.Desingularization.LogRegularModels.spanIn A Y) :
    _root_.Desingularization.LogRegularModels.spanIn A (insert x X) = _root_.Desingularization.LogRegularModels.spanIn A (insert x Y) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at *
  rw [Submodule.span_insert, Submodule.span_insert, SetLike.coe_injective h]

end

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem embed_injective : Function.Injective S.baseEmbedding := by
  have h1 : Function.Injective (MvPolynomial.rename (R := k) (Sum.inl : Fin S.L → Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank)) :=
    MvPolynomial.rename_injective _ Sum.inl_injective
  have h2 : Function.Injective (algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField) :=
    IsFractionRing.injective _ _
  intro x y hxy
  apply h1
  apply h2
  exact hxy

theorem embed_ne_zero {h : MvPolynomial (Fin S.L) k} (h0 : h ≠ 0) : S.baseEmbedding h ≠ 0 := by
  intro h'
  exact h0 (embed_injective (h'.trans (map_zero S.baseEmbedding).symm))

theorem base_le_localizedAmbient (h : MvPolynomial (Fin S.L) k) : localizedAmbient (S := S) h ≤ Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h) := by
  unfold JetSetup.localizedAmbient JetSetup.normalizedBaseAlgebra Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.adjoin_mono (Set.union_subset_union_left _ (fun y hy => subalgebra_le_normalization _ hy))

theorem embed_mem_base (h : MvPolynomial (Fin S.L) k) : S.baseEmbedding h ∈ S.normalizedBaseAlgebra := by
  have he : S.baseEmbedding h = algebraMap (MvPolynomial (Fin S.L ⊕ Unit ⊕ Fin S.jetData.rank) k) S.AmbientFunctionField (MvPolynomial.rename Sum.inl h) := rfl
  rw [he]
  exact subalgebra_le_normalization _ (algebraMap_mem_ambient S _)

theorem toField_mem_away {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (z : S.DilatationPolynomialRing h) :
    toField hh z ∈ Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra (S.baseEmbedding h) := by
  exact base_le_localizedAmbient h (toField_mem_localizedAmbient hh z)

theorem parameter_mem_localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) : S.tCoordinate ∈ localizedChart hh b := by
  have h1 : S.tCoordinate ∈ S.normalizedBaseAlgebra := coordinate_mem_base S (Sum.inr (Sum.inl ()))
  unfold localizedChart Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl h1)))

theorem insert_parameter_pow_image_subset {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) ⊆ localizedChart hh b := by
  intro x hx
  rcases hx with rfl | ⟨z, -, rfl⟩
  · exact pow_mem (parameter_mem_localizedChart hh b) _
  · exact toField_mem_localizedChart hh b z

section

variable [Desingularization.PerfectBaseField k]

theorem isChart_localizedChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0) :
    Desingularization.LogRegularModels.IsAffineChart (localizedChart hh b) := by
  have h1 := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k
    (isChart_base S) (embed_mem_base h) hh).1
  exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isChart_away_and_spec_away_eq k
    h1 (toField_mem_away hh b) hb).1

theorem exists_finite_center_generators {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : ∃ G : Set S.AmbientFunctionField, G ⊆ toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)) ∧ G.Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (localizedChart hh b) G = _root_.Desingularization.LogRegularModels.spanIn (localizedChart hh b) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) := by
  refine exists_finite_subset_spanIn_eq (isChart_localizedChart hh b hb).1 ?_
  rintro _ ⟨z, -, rfl⟩
  exact toField_mem_localizedChart hh b z

def centerGenerators {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : Set S.AmbientFunctionField := Classical.choose (exists_finite_center_generators hh 𝔞 b hb)

theorem centerGenerators_spec {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : centerGenerators hh 𝔞 b hb ⊆ toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)) ∧ (centerGenerators hh 𝔞 b hb).Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (localizedChart hh b) (centerGenerators hh 𝔞 b hb) = _root_.Desingularization.LogRegularModels.spanIn (localizedChart hh b) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) := by
  exact Classical.choose_spec (exists_finite_center_generators hh 𝔞 b hb)

theorem isChart_idealBlowupChart {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) : Desingularization.LogRegularModels.IsAffineChart (idealBlowupChart hh 𝔞 b) := by
  obtain ⟨G, -, hGfin, hGspan⟩ := exists_finite_center_generators hh 𝔞 b hb
  unfold idealBlowupChart
  rw [normalizedBlowupChart_congr_spanIn _ (span_insert_congr (S.tCoordinate ^ S.innerBound) hGspan).symm]
  exact ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).blc_chart
    (isChart_localizedChart hh b hb) (hGfin.insert _)).1

theorem exists_finite_ideal_generators {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (jj : Ideal (S.normalizedChart h 𝔞 b)) :
    ∃ G : Set S.AmbientFunctionField, G ⊆ blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b)) ∧ G.Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) G = _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) := by
  refine exists_finite_subset_spanIn_eq (isChart_idealBlowupChart hh 𝔞 b hb).1 ?_
  rintro _ ⟨z, -, rfl⟩
  exact blowupRingToField_mem hh 𝔞 b hb z

def idealGenerators {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (jj : Ideal (S.normalizedChart h 𝔞 b)) : Set S.AmbientFunctionField := Classical.choose (exists_finite_ideal_generators hh 𝔞 b hb jj)

theorem idealGenerators_spec {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (jj : Ideal (S.normalizedChart h 𝔞 b)) :
    idealGenerators hh 𝔞 b hb jj ⊆ blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b)) ∧ (idealGenerators hh 𝔞 b hb jj).Finite ∧
      _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) (idealGenerators hh 𝔞 b hb jj) = _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) := by
  exact Classical.choose_spec (exists_finite_ideal_generators hh 𝔞 b hb jj)

open Classical in
def generatorList {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (n : ℕ) (jj : Ideal (S.normalizedChart h 𝔞 b)) : List S.AmbientFunctionField :=
  S.tCoordinate ^ n :: ((idealGenerators_spec hh 𝔞 b hb jj).2.1.toFinset.filter (· ≠ 0)).toList

open Classical in
theorem mem_generatorList {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0} {𝔞 : Ideal (S.DilatationPolynomialRing h)} {b : S.DilatationPolynomialRing h}
    {hb : toField hh b ≠ 0} {n : ℕ} {jj : Ideal (S.normalizedChart h 𝔞 b)} (x : S.AmbientFunctionField) :
    x ∈ generatorList hh 𝔞 b hb n jj ↔ x = S.tCoordinate ^ n ∨ (x ∈ idealGenerators hh 𝔞 b hb jj ∧ x ≠ 0) := by
  unfold generatorList
  simp only [List.mem_cons, Finset.mem_toList, Finset.mem_filter, Set.Finite.mem_toFinset]

theorem parameter_pow_mem_image {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (n : ℕ) (jj : Ideal (S.normalizedChart h 𝔞 b)) (hn : S.normalizedChartParameter h 𝔞 b ^ n ∈ jj) :
    S.tCoordinate ^ n ∈ blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b)) := by
  have hpar : blowupRingToField hh 𝔞 b hb (S.normalizedChartParameter h 𝔞 b) = S.tCoordinate := by
    show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = _
    rw [localizedRingToField_algebraMap, toField_parameter]
  exact ⟨_, hn, by rw [map_pow, hpar]⟩

theorem span_generatorList {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (hb : toField hh b ≠ 0) (n : ℕ) (jj : Ideal (S.normalizedChart h 𝔞 b)) (hn : S.normalizedChartParameter h 𝔞 b ^ n ∈ jj) :
    _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) {x | x ∈ generatorList hh 𝔞 b hb n jj} =
      _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) := by
  have hspec := idealGenerators_spec hh 𝔞 b hb jj
  have hGsub := hspec.1
  have hGspan := hspec.2.2
  have hpow := parameter_pow_mem_image hh 𝔞 b hb n jj hn
  have hpow' : S.tCoordinate ^ n ∈ (Submodule.span (idealBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) : Set S.AmbientFunctionField) := Submodule.subset_span hpow
  refine spanIn_eq_of_subset_spanIn ?_ ?_
  · intro x hx
    have hx' : x ∈ generatorList hh 𝔞 b hb n jj := hx
    have h1 := (mem_generatorList (hh := hh) (𝔞 := 𝔞) (b := b) (hb := hb) (n := n) (jj := jj) x).mp hx'
    cases h1 with
    | inl hx1 => subst hx1; exact hpow'
    | inr hx2 => exact Submodule.subset_span (hGsub hx2.1)
  · intro y hy
    have hy1 : y ∈ _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart hh 𝔞 b) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) := Submodule.subset_span hy
    rw [← hGspan] at hy1
    have hy' : y ∈ (Submodule.span (idealBlowupChart hh 𝔞 b) (idealGenerators hh 𝔞 b hb jj) : Set S.AmbientFunctionField) := hy1
    refine (Submodule.span_le.mpr ?_) hy'
    intro g hg
    by_cases hg0 : g = 0
    · rw [hg0]; exact zero_mem _
    · have hgl : g ∈ generatorList hh 𝔞 b hb n jj := (mem_generatorList (hh := hh) (𝔞 := 𝔞) (b := b) (hb := hb) (n := n) (jj := jj) g).mpr (Or.inr ⟨hg, hg0⟩)
      exact Submodule.subset_span (show g ∈ {x | x ∈ generatorList hh 𝔞 b hb n jj} from hgl)

theorem generatorList_mem {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0} {𝔞 : Ideal (S.DilatationPolynomialRing h)} {b : S.DilatationPolynomialRing h}
    {hb : toField hh b ≠ 0} {n : ℕ} {jj : Ideal (S.normalizedChart h 𝔞 b)} {x : S.AmbientFunctionField} (hx : x ∈ generatorList hh 𝔞 b hb n jj) :
    x ∈ idealBlowupChart hh 𝔞 b ∧ x ≠ 0 := by
  obtain ⟨hGsub, -, -⟩ := idealGenerators_spec hh 𝔞 b hb jj
  rcases (mem_generatorList x).mp hx with rfl | ⟨hxG, hx0⟩
  · have ht : S.tCoordinate ∈ idealBlowupChart hh 𝔞 b := by
      unfold idealBlowupChart Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
      exact subalgebra_le_normalization _ (Algebra.subset_adjoin (Or.inl (parameter_mem_localizedChart hh b)))
    exact ⟨pow_mem ht n, pow_ne_zero n S.parameter_ne_zero⟩
  · obtain ⟨z, -, rfl⟩ := hGsub hxG
    exact ⟨blowupRingToField_mem hh 𝔞 b hb z, hx0⟩

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
