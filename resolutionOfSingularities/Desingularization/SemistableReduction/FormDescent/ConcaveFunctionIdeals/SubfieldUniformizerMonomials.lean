import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.UniformizerCoordinateExtension
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SimplexLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.ToricVerticalPoints.LogCoordinatesSimplex
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableFormLevel
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.ChangeOfCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogBlowupChartPoints
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.DiscreteLevelProperties
open scoped BigOperators NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SaturatedExponents

theorem exists_sub_mem_of_smul_sub_sum_mem {r M : ℕ} (N : AddSubmonoid (Fin r → ℤ)) (a : Fin r → ℤ) (b : Fin M → Fin r → ℤ) (w : Fin M → ℕ)
    (hb : ∀ i, b i - a ∈ N) (hw : 0 < ∑ i, w i) (hq : (∑ i, w i) • a - ∑ i, w i • b i ∈ N) : ∃ i, a - b i ∈ N := by
  classical
  obtain ⟨i0, -, hi0⟩ : ∃ i ∈ Finset.univ, 0 < w i := by
    by_contra hcon; push_neg at hcon
    have : ∑ i, w i = 0 := Finset.sum_eq_zero fun i hi => Nat.le_zero.1 (hcon i hi)
    omega
  refine ⟨i0, ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, w i0 = n + 1 := ⟨w i0 - 1, by omega⟩
  have key : a - b i0 = ((∑ i, w i) • a - ∑ i, w i • b i) +
      (n • (b i0 - a) + ∑ i ∈ Finset.univ.erase i0, w i • (b i - a)) := by
    have h1 : ∑ i, w i • (b i - a) = ∑ i, w i • b i - (∑ i, w i) • a := by
      simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
    have h2 : ∑ i, w i • (b i - a) = w i0 • (b i0 - a) + ∑ i ∈ Finset.univ.erase i0, w i • (b i - a) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i0)).symm
    rw [hn, succ_nsmul] at h2
    have h3 : ∑ i ∈ Finset.univ.erase i0, w i • (b i - a) =
        ∑ i, w i • b i - (∑ i, w i) • a - (n • (b i0 - a) + (b i0 - a)) := by
      rw [← h1, h2]; abel
    rw [h3]; abel
  rw [key]
  exact N.add_mem hq (N.add_mem (N.nsmul_mem (hb i0) n) (N.sum_mem fun i _ => N.nsmul_mem (hb i) _))

section
variable {r : ℕ}

def snocZeroHom (r : ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun a := Fin.snoc a 0
  map_zero' := by funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp
  map_add' a b := by funext j; refine Fin.lastCases ?_ (fun i => ?_) j <;> simp

@[simp] theorem snocZeroHom_castSucc (a : Fin r → ℤ) (i : Fin r) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a i.castSucc = a i := by simp [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom]
@[simp] theorem snocZeroHom_last (a : Fin r → ℤ) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a (Fin.last r) = 0 := by simp [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom]

theorem snocZeroHom_single (i : Fin r) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r (Pi.single i 1) = Pi.single i.castSucc 1 := by
  funext j; refine Fin.lastCases ?_ (fun l => ?_) j
  · rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom_last, Pi.single_apply, if_neg (Fin.castSucc_lt_last i).ne']
  · rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom_castSucc, Pi.single_apply, Pi.single_apply]; simp

theorem eq_snocZeroHom_add_smul_single_last (z : Fin (r + 1) → ℤ) : z = _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r (fun j => z j.castSucc) + z (Fin.last r) • Pi.single (Fin.last r) 1 := by
  funext j; refine Fin.lastCases ?_ (fun l => ?_) j
  · simp
  · simp [Pi.single_apply, (Fin.castSucc_lt_last l).ne]

variable (f : (Fin (r + 1) → ℤ) ≃+ (Fin (r + 1) → ℤ)) (hfa : f (Pi.single (Fin.last r) 1) = fun _ => 1)

def vertexExponents : Fin (r + 1) → Fin r → ℤ := fun s j => f (Pi.single j.castSucc 1) s

include hfa in
theorem levelForm_vertexExponents (s : Fin (r + 1)) (x : Fin (r + 1) → ℤ) : levelForm (vertexExponents f) s x = f x s := by
  rw [show f x = f.toAddMonoidHom x from rfl, addMonoidHom_apply_eq_sum_single f.toAddMonoidHom x, Finset.sum_apply, Fin.sum_univ_castSucc]
  have : f.toAddMonoidHom (Pi.single (Fin.last r) 1) = fun _ => 1 := hfa
  simp only [levelForm, vertexExponents, Pi.smul_apply, this, smul_eq_mul, mul_one]
  rw [add_comm]; rfl

def addEquivModDiagonal : (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun a := fun j => f.symm (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) j.castSucc
  invFun a := fun i => f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) i.castSucc - f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) (Fin.last r)
  left_inv a := by
    have h1 := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.eq_snocZeroHom_add_smul_single_last (f.symm (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a))
    have h2 : f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r fun j => f.symm (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) j.castSucc) = _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a - f.symm (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) (Fin.last r) • fun _ => 1 := by
      rw [← hfa, ← map_zsmul, ← f.apply_symm_apply (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a), ← map_sub, f.symm_apply_apply]
      congr 1
      exact eq_sub_of_add_eq h1.symm
    funext i
    simp only [h2]
    simp
  right_inv a := by
    have h1 : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r (fun i => f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) i.castSucc - f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) (Fin.last r)) = f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a - f (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r a) (Fin.last r) • Pi.single (Fin.last r) 1) := by
      rw [map_sub, map_zsmul, hfa]
      funext j; refine Fin.lastCases ?_ (fun l => ?_) j <;> simp
    funext j
    simp only [h1, f.symm_apply_apply]
    simp [(Fin.castSucc_lt_last j).ne]
  map_add' a b := by funext j; simp

theorem addEquivModDiagonal_single (i : Fin r) (j : Fin r) : addEquivModDiagonal f hfa (Pi.single i 1) j = f.symm (Pi.single i.castSucc 1) j.castSucc := by
  show f.symm (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom r (Pi.single i 1)) j.castSucc = _
  rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.snocZeroHom_single]
end
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] {r : ℕ}

def unitsSnocUniformizer (ϖ : kˣ) (e : Fin r → Kˣ) : Fin (r + 1) → Kˣ := Fin.snoc (α := fun _ => Kˣ) e (Units.map (algebraMap k K : k →* K) ϖ)

theorem laurentMonomial_unitsSnocUniformizer_eq_monomialTerm (ϖ : kˣ) (e : Fin r → Kˣ) (z : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.unitsSnocUniformizer ϖ e) z = monomialTerm e (((ϖ ^ z (Fin.last r) : kˣ) : k), fun j => z j.castSucc) := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial monomialTerm _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.unitsSnocUniformizer
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Units.val_mul, mul_comm]
  congr 1
  rw [← map_zpow]; rfl

theorem prod_zpow_eq_zpow_sum (ϖ : kˣ) {ι : Type*} (s : Finset ι) (h : ι → ℤ) : ∏ j ∈ s, ϖ ^ h j = ϖ ^ ∑ j ∈ s, h j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]

theorem changeCoordVertices_vertexExponents_eq_simplex (ϖ : kˣ) (f : (Fin (r + 1) → ℤ) ≃+ (Fin (r + 1) → ℤ)) (hfa : f (Pi.single (Fin.last r) 1) = fun _ => 1) :
    changeCoordVertices (fun i : Fin r => ϖ ^ f.symm (Pi.single i.castSucc 1) (Fin.last r)) (addEquivModDiagonal f hfa) (fun s j => ϖ ^ vertexExponents f s j) =
      fun (s : Fin (r + 1)) (i : Fin r) => ϖ ^ (Pi.single i.castSucc 1 : Fin (r + 1) → ℤ) s := by
  funext s i
  have h := levelForm_vertexExponents f hfa s (f.symm (Pi.single i.castSucc 1))
  rw [f.apply_symm_apply] at h
  rw [← h]
  show ϖ ^ _ * ∏ j, (ϖ ^ vertexExponents f s j) ^ (addEquivModDiagonal f hfa (Pi.single i 1) j) = _
  simp only [← zpow_mul, addEquivModDiagonal_single]
  rw [_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.prod_zpow_eq_zpow_sum, ← zpow_add, levelForm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem polytopeMonoid_single_eq_simplexOMonoid (ϖ : kˣ) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (fun (s : Fin (r + 1)) (i : Fin r) => ϖ ^ (Pi.single i.castSucc 1 : Fin (r + 1) → ℤ) s) = simplexOMonoid vk (ϖ : k) r := by
  classical
  ext q
  show (∀ s : Fin (r + 1), vk (q.1 * ((∏ i, (ϖ ^ (Pi.single i.castSucc 1 : Fin (r + 1) → ℤ) s) ^ q.2 i : kˣ) : k)) ≤ 1) ↔
    vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * (ϖ : k) ^ q.2 i) ≤ 1
  rw [Fin.forall_fin_succ', and_comm]
  refine and_congr ?_ (forall_congr' fun i => ?_)
  · have : (∏ i : Fin r, (ϖ ^ (Pi.single i.castSucc 1 : Fin (r + 1) → ℤ) (Fin.last r)) ^ q.2 i : kˣ) = 1 :=
      Finset.prod_eq_one fun i _ => by rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last i).ne']; simp
    rw [this]; simp
  · have : (∏ l : Fin r, (ϖ ^ (Pi.single l.castSucc 1 : Fin (r + 1) → ℤ) i.castSucc) ^ q.2 l : kˣ) = ϖ ^ q.2 i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro l _ hl
        rw [Pi.single_apply, if_neg (fun h => hl (Fin.castSucc_injective _ h).symm)]; simp
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [this, Units.val_zpow_eq_zpow_val]
end
section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

noncomputable def subfieldUniformizerUnit (L : FunctionFieldForm g K) : L.Eˣ := Units.mk0 L.subfieldUniformizer (subfieldUniformizer_ne_zero L)

noncomputable def monomialSubfieldUniformizer (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (a : Fin (r + 1) → ℤ) : L.FormField := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.unitsSnocUniformizer (subfieldUniformizerUnit L) e) a

theorem monomialSubfieldUniformizer_eq_monomialTerm (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (a : Fin (r + 1) → ℤ) :
    monomialSubfieldUniformizer L e a = monomialTerm e (L.subfieldUniformizer ^ a (Fin.last r), fun j => a j.castSucc) := by
  rw [monomialSubfieldUniformizer, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_unitsSnocUniformizer_eq_monomialTerm, Units.val_zpow_eq_zpow_val]; rfl

theorem monomialTerm_eq_algebraMap_mul_monomialSubfieldUniformizer (L : FunctionFieldForm g K) {r : ℕ} (e : Fin r → L.FormFieldˣ) (c : L.E) (a : Fin r → ℤ) (n : ℤ) :
    monomialTerm e (c, a) = algebraMap L.E L.FormField (c / L.subfieldUniformizer ^ n) * monomialSubfieldUniformizer L e (Fin.snoc a n) := by
  rw [monomialSubfieldUniformizer_eq_monomialTerm]
  simp only [monomialTerm, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ (zpow_ne_zero _ (subfieldUniformizer_ne_zero L))]

theorem valuation_subfieldUniformizer_zpow (L : FunctionFieldForm g K) (n : ℤ) : L.valuation (L.subfieldUniformizer ^ n) = L.valuation L.subfieldUniformizer ^ n := map_zpow₀ _ _ _

theorem mem_polytopeMonoid_of_mem_levelMonoid (L : FunctionFieldForm g K) {r m : ℕ} {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
    (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i) {x : Fin (r + 1) → ℤ} (hx : x ∈ levelMonoid τ) :
    (L.subfieldUniformizer ^ x (Fin.last r), fun j => x j.castSucc) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' := by
  rw [mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.valuation_subfieldUniformizer_zpow L _), snoc_init_last_eq_self]; exact hx

theorem monomialTerm_mem_of_mem_polytopeMonoid (L : FunctionFieldForm g K) {r m : ℕ} {τ : Fin m → Fin r → ℤ} {t' : Fin m → Fin r → L.Eˣ}
    (ht : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i) (e : Fin r → L.FormFieldˣ) (R : Subalgebra L.valuation.integer L.FormField)
    (hR : ∀ x ∈ levelMonoid τ, monomialSubfieldUniformizer L e x ∈ R) {q : L.E × (Fin r → ℤ)} (hq : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t') : monomialTerm e q ∈ R := by
  obtain ⟨c, a⟩ := q
  by_cases hc : c = 0
  · subst hc; simp [monomialTerm]
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  rw [monomialTerm_eq_algebraMap_mul_monomialSubfieldUniformizer L e c a n]
  exact R.mul_mem (isUnitIn_algebraMap_div_uniformizer_zpow L R hn).1 (hR _ ((mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht hn a).1 hq))

theorem polytopeMonoid_subset_of_levelMonoid_le (L : FunctionFieldForm g K) {r m m' : ℕ} {τ : Fin m → Fin r → ℤ} {t : Fin m → Fin r → L.Eˣ} {τ' : Fin m' → Fin r → ℤ} {t' : Fin m' → Fin r → L.Eˣ}
    (ht : ∀ s i, L.valuation (t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i) (ht' : ∀ s i, L.valuation (t' s i : L.E) = L.valuation L.subfieldUniformizer ^ τ' s i)
    (h : levelMonoid τ ≤ levelMonoid τ') : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation t' := by
  rintro ⟨c, a⟩ hq
  by_cases hc : c = 0
  · subst hc; intro s; simp
  obtain ⟨n, hn⟩ := exists_valuation_eq_uniformizer_zpow L hc
  exact (mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht' hn a).2 (h ((mem_polytopeMonoid_iff_snoc_mem_levelMonoid L ht hn a).1 hq))

theorem radical_uniformizerIdeal_eq_of_le (L : FunctionFieldForm g K) (hB : SpecLocalizationProperties L.valuation) {A A' : Subalgebra L.valuation.integer L.FormField} (hAA' : A ≤ A') {m : L.FormField} (hm : m ∈ A)
    (h : ∀ R ∈ spec A, radical R (L.uniformizerIdeal R) = radical R {m}) : ∀ R ∈ spec A', radical R (L.uniformizerIdeal R) = radical R {m} := by
  intro R hR
  obtain ⟨R₀, ⟨hR₀A, hdom⟩, -⟩ := hB.centre (hB.spec_iff.1 hR).1 (hAA'.trans (le_of_mem_spec hB hR))
  have hp : ∀ R' : Subalgebra L.valuation.integer L.FormField, L.uniformizerForm ∈ R' := fun R' => algebraMap_subfield_mem_subalgebra_formField L R' L.lt.le
  refine radical_eq_radical_singleton_of_le (π := L.uniformizerIdeal) hdom.1 (span_subset_of_subset R₀ (Set.singleton_subset_iff.2 (hp R₀))) ?_ ?_ (le_of_mem_spec hB hR₀A hm) (h R₀ hR₀A)
  · intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact Submodule.mem_span_singleton.2 ⟨⟨c.1, hdom.1 c.2⟩, rfl⟩
  · exact Submodule.span_le.2 (Set.singleton_subset_iff.2 (Submodule.subset_span (Submodule.subset_span rfl)))

theorem isSemistableAtLevel_normalizedBlowup_of_chartAxioms {L : FunctionFieldForm g K} (hB : SpecLocalizationProperties L.valuation) (hN : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.NormalizedBlowupCharts L.valuation L.FormField) (hGC : LogChartNearGoodPoint L.valuation) (hCG : Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.LogChartGoodAtVerticalPoints L.valuation) (hCS : LogChartBaseChange L.valuation)
    (hChartExponentMemUnitFaceGroup : ChartExponentMemUnitFaceGroup L.valuation) {W' : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hW : IsSeparatedVariety W') (hJ : IsCoherentIdealSheaf W' J)
    {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W') (hSpt : IsPoint S) (C' : LogCoordinates S (L.uniformizerIdeal S))
    (τ : Fin C'.m → Fin C'.r → ℤ) (hτ : ∀ s i, L.valuation (C'.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
    (I Im : Set (Fin (C'.r + 1) → ℤ)) (hIm : Im ⊆ I) (hJS : J S = span S {f | ∃ a ∈ I, f = monomialSubfieldUniformizer L C'.e a})
    (H1 : ∀ a ∈ I, ∃ (M : ℕ) (b : Fin M → (Fin (C'.r + 1) → ℤ)) (w : Fin M → ℕ), (∀ i, b i ∈ Im) ∧ 0 < ∑ i, w i ∧
      (∑ i, w i) • a - ∑ i, w i • b i ∈ levelMonoid τ)
    (H2 : ∀ b ∈ Im, ∃ f : (Fin (C'.r + 1) → ℤ) ≃+ (Fin (C'.r + 1) → ℤ), (∀ a ∈ levelMonoid τ, ∀ i, 0 ≤ f a i) ∧ (∀ a ∈ I, ∀ i, 0 ≤ f (a - b) i) ∧
      f (Pi.single (Fin.last C'.r) 1) = (fun _ => 1) ∧
      ∀ x, (∀ i, 0 ≤ f x i) → ∃ n : ℕ, 0 < n ∧ n • x ∈ levelMonoid τ ⊔ AddSubmonoid.closure ((fun a => a - b) '' I)) :
    ∀ S' ∈ normalizedBlowup W' J, IsPoint S' → S ≤ S' → L.uniformizerForm ∈ nonunitsIn S' → IsSemistableAtLevel L S' := by
  intro S' hS' hS'pt hSS' hv
  classical
  obtain ⟨hSl, hSN, -⟩ := hB.pt hS'pt
  obtain ⟨s0, ⟨a, haI, rfl⟩, -, hSb⟩ := (hN.at_pt hW hJ hS hJS).1 ⟨hS', hSS'⟩
  set E : Fin (C'.r + 1) → L.FormFieldˣ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.unitsSnocUniformizer (subfieldUniformizerUnit L) C'.e with hE
  have hlt : ∀ x, monomialSubfieldUniformizer L C'.e x = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E x := fun _ => rfl
  have hDS : normalizedBlowupChart S {f | ∃ a ∈ I, f = monomialSubfieldUniformizer L C'.e a} (monomialSubfieldUniformizer L C'.e a) ≤ S' := le_of_mem_spec hB hSb
  have hQM : levelMonoid τ ≤ exponentSubmonoid E S' := fun x hx => mem_exponentSubmonoid.2 (hSS' (by
    rw [← hlt, monomialSubfieldUniformizer_eq_monomialTerm]; exact monomialTerm_mem C' (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mem_polytopeMonoid_of_mem_levelMonoid L hτ hx)))
  have hIa : ∀ b ∈ I, b - a ∈ exponentSubmonoid E S' := by
    intro b hb
    apply mem_exponentSubmonoid.2
    have : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E (b - a) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E b / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E a := by
      rw [sub_eq_add_neg, laurentMonomial_add, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_neg, div_eq_mul_inv]
    rw [this]
    exact hDS (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E b, ⟨b, hb, rfl⟩, rfl⟩)))
  obtain ⟨M, b, w, hbIm, hw, hq⟩ := H1 a haI
  obtain ⟨i0, hi0⟩ := exists_sub_mem_of_smul_sub_sum_mem (exponentSubmonoid E S') a b w (fun i => hIa _ (hIm (hbIm i))) hw (hQM hq)
  obtain ⟨f, hfQ, hfI, hfa, hfsat⟩ := H2 (b i0) (hbIm i0)
  have hIb : ∀ x ∈ I, x - b i0 ∈ exponentSubmonoid E S' := fun x hx => by
    have : x - b i0 = (x - a) + (a - b i0) := by abel
    rw [this]; exact (exponentSubmonoid E S').add_mem (hIa x hx) hi0
  have hQ' : ∀ x, x ∈ levelMonoid (vertexExponents f) ↔ ∀ i, 0 ≤ f x i := fun x => by
    rw [mem_levelMonoid_iff]; exact forall_congr' fun s => by rw [levelForm_vertexExponents f hfa]
  have hQQ' : levelMonoid τ ≤ levelMonoid (vertexExponents f) := fun x hx => (hQ' x).2 (hfQ x hx)
  have hMg : levelMonoid τ ⊔ AddSubmonoid.closure ((fun x => x - b i0) '' I) ≤ exponentSubmonoid E S' :=
    sup_le hQM (by rw [AddSubmonoid.closure_le]; rintro _ ⟨x, hx, rfl⟩; exact hIb x hx)
  have hQ'S : ∀ x ∈ levelMonoid (vertexExponents f), monomialSubfieldUniformizer L C'.e x ∈ S' := fun x hx =>
    hSN _ (isIntegral_laurentMonomial_of_mem_saturation hMg (mem_saturation_iff.2 (hfsat x ((hQ' x).1 hx))))
  obtain ⟨A, hSA, a₀, hLC0⟩ := exists_isLogChart_span_const_of_radical_eq hB hGC (π := L.uniformizerIdeal) hSpt C' (ϖ := L.subfieldUniformizer) L.lt (radical_span S {L.uniformizerForm})
  have hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart L.uniformizerIdeal A C'.e C'.monoid C'.y C'.W a₀ := hLC0
  have hAS : A ≤ S := le_of_mem_spec hB hSA
  have ht' := valuation_standardVertices L (vertexExponents f)
  have hOM : IsPolytopeMonoid L.valuation (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f))) := ⟨C'.r + 1, standardVertices L (vertexExponents f), fun h => absurd h (Nat.succ_ne_zero _), rfl⟩
  have hAA' : A ≤ Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ {x | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f)), x = monomialTerm C'.e q}) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have ha₀A : monomialTerm C'.e a₀ ∈ A := by
    obtain ⟨hPA, -⟩ := hLC.2.2.1
    exact hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a₀, hLC.2.2.2.2.1, rfl⟩)))
  obtain ⟨-, hLC'⟩ := hCS L.FormField L.uniformizerIdeal L.uniformizerIdeal A C'.r C'.c C'.d C'.e C'.monoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f))) C'.y C'.W a₀ hLC
    (_root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.polytopeMonoid_subset_of_levelMonoid_le L hτ ht' hQQ') hOM (radical_uniformizerIdeal_eq_of_le L hB hAA' ha₀A hLC.2.2.2.2.2.2.2)
  have hA'ch := hLC'.1
  have hA'S : Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ {x | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f)), x = monomialTerm C'.e q}) ≤ S' :=
    Algebra.adjoin_le (by
      rintro x (hx | ⟨q, hq, rfl⟩)
      exacts [hSS' (hAS hx), _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.monomialTerm_mem_of_mem_polytopeMonoid L ht' C'.e S' hQ'S hq])
  have hltA' : ∀ x ∈ levelMonoid (vertexExponents f), monomialSubfieldUniformizer L C'.e x ∈
      Algebra.adjoin L.valuation.integer ((A : Set L.FormField) ∪ {x | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f)), x = monomialTerm C'.e q}) := fun x hx =>
    Algebra.subset_adjoin (Or.inr ⟨_, _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.mem_polytopeMonoid_of_mem_levelMonoid L ht' hx, monomialSubfieldUniformizer_eq_monomialTerm L C'.e x⟩)
  obtain ⟨R', ⟨hR'A', hdom⟩, -⟩ := hB.centre hSl hA'S
  have hA'R' := le_of_mem_spec hB hR'A'
  have hRR' : S ≤ R' := le_of_dominates_of_mem_spec hB hSA (hAA'.trans hA'R') hSS' hdom
  have hNR' : IsNormal R' := (hB.pt ⟨_, hA'ch, hR'A'⟩).2.1
  have hab : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E (a - b i0) ∈ R' := hA'R' (hltA' _ ((hQ' _).2 (hfI a haI)))
  have habU : IsUnitIn R' (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E (a - b i0)) := by
    by_contra hc
    refine (hdom.2 ⟨hab, hc⟩).2 ⟨hi0, Units.ne_zero _, ?_⟩
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_neg, neg_sub]; exact hIa _ (hIm (hbIm i0))
  have hD : Algebra.adjoin L.valuation.integer ((S : Set L.FormField) ∪ (fun x => x / monomialSubfieldUniformizer L C'.e a) '' {x | ∃ a ∈ I, x = monomialSubfieldUniformizer L C'.e a}) ≤ R' := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact hRR' hx
    · have : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E a = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E (y - b i0) * (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E (a - b i0))⁻¹ := by
        rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_neg, ← laurentMonomial_add, div_eq_mul_inv, ← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.laurentMonomial_neg, ← laurentMonomial_add]; congr 1; abel
      show Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E y / Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.laurentMonomial E a ∈ R'
      rw [this]
      exact R'.mul_mem (hA'R' (hltA' _ ((hQ' _).2 (hfI y hy)))) habU.2.2
  have hBR' : normalizedBlowupChart S {x | ∃ a ∈ I, x = monomialSubfieldUniformizer L C'.e a} (monomialSubfieldUniformizer L C'.e a) ≤ R' := by
    apply Algebra.adjoin_le
    intro x hx
    apply hNR' x
    rw [hB.normal_val]
    intro O hO hR'O
    exact hB.normal_val.1 hx O hO (hD.trans hR'O)
  have hSR' : S' ≤ R' := le_of_dominates_of_mem_spec hB hSb hBR' le_rfl hdom
  have hSeq : R' = S' := le_antisymm hdom.1 hSR'
  rw [hSeq] at hR'A'
  have hch := isLogChart_changeCoord L.uniformizerIdeal _ C'.e (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f))) C'.y C'.W a₀ hLC'
    (fun i : Fin C'.r => subfieldUniformizerUnit L ^ f.symm (Pi.single i.castSucc 1) (Fin.last C'.r)) (addEquivModDiagonal f hfa)
    (fun i : Fin C'.r => laurentMonomial E (f.symm (Pi.single i.castSucc 1))) (fun i => by
      have h1 := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.laurentMonomial_unitsSnocUniformizer_eq_monomialTerm (K := L.FormField) (subfieldUniformizerUnit L) C'.e (f.symm (Pi.single i.castSucc 1))
      have h2 : addEquivModDiagonal f hfa (Pi.single i 1) = fun j => f.symm (Pi.single i.castSucc 1) j.castSucc := funext fun j => addEquivModDiagonal_single f hfa i j
      rw [h2]; exact h1)
  have hV : changeCoordPair (fun i : Fin C'.r => subfieldUniformizerUnit L ^ f.symm (Pi.single i.castSucc 1) (Fin.last C'.r)) (addEquivModDiagonal f hfa) ⁻¹' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid L.valuation (standardVertices L (vertexExponents f)) =
      simplexOMonoid L.valuation L.subfieldUniformizer C'.r := by
    rw [preimage_changeCoordPair_polytopeMonoid]
    have := changeCoordVertices_vertexExponents_eq_simplex (subfieldUniformizerUnit L) f hfa
    rw [show standardVertices L (vertexExponents f) = fun s j => subfieldUniformizerUnit L ^ vertexExponents f s j from rfl, this, polytopeMonoid_single_eq_simplexOMonoid]; rfl
  rw [hV] at hch
  obtain ⟨C, hC⟩ := exists_logCoordinates_simplex_of_isLogChart hCG hChartExponentMemUnitFaceGroup L.uniformizerIdeal _ _ C'.y C'.W _ L.subfieldUniformizer (subfieldUniformizer_ne_zero L) L.lt hch S' hR'A' hv
  exact isSemistableAtLevel_of_isSemistableForm ⟨C, Or.inr hC⟩ hv

theorem isSemistableAtLevel_normalizedBlowup_of_levelProperties (h : LevelPropertiesOfDiscrete g) {L : FunctionFieldForm g K} {W' : ModelSpace L.valuation L.FormField} {J : IdealSheaf L.valuation L.FormField} (hW : IsSeparatedVariety W') (hJ : IsCoherentIdealSheaf W' J)
    {S : Subalgebra L.valuation.integer L.FormField} (hS : S ∈ W') (hSpt : IsPoint S) (C' : LogCoordinates S (L.uniformizerIdeal S))
    (τ : Fin C'.m → Fin C'.r → ℤ) (hτ : ∀ s i, L.valuation (C'.t s i : L.E) = L.valuation L.subfieldUniformizer ^ τ s i)
    (I Im : Set (Fin (C'.r + 1) → ℤ)) (hIm : Im ⊆ I) (hJS : J S = span S {f | ∃ a ∈ I, f = monomialSubfieldUniformizer L C'.e a})
    (H1 : ∀ a ∈ I, ∃ (M : ℕ) (b : Fin M → (Fin (C'.r + 1) → ℤ)) (w : Fin M → ℕ), (∀ i, b i ∈ Im) ∧ 0 < ∑ i, w i ∧
      (∑ i, w i) • a - ∑ i, w i • b i ∈ levelMonoid τ)
    (H2 : ∀ b ∈ Im, ∃ f : (Fin (C'.r + 1) → ℤ) ≃+ (Fin (C'.r + 1) → ℤ), (∀ a ∈ levelMonoid τ, ∀ i, 0 ≤ f a i) ∧ (∀ a ∈ I, ∀ i, 0 ≤ f (a - b) i) ∧
      f (Pi.single (Fin.last C'.r) 1) = (fun _ => 1) ∧
      ∀ x, (∀ i, 0 ≤ f x i) → ∃ n : ℕ, 0 < n ∧ n • x ∈ levelMonoid τ ⊔ AddSubmonoid.closure ((fun a => a - b) '' I)) :
    ∀ S' ∈ normalizedBlowup W' J, IsPoint S' → S ≤ S' → L.uniformizerForm ∈ nonunitsIn S' → IsSemistableAtLevel L S' :=
  isSemistableAtLevel_normalizedBlowup_of_chartAxioms (h.specLocalization_properties L.toDiscreteSubfieldOver) (h.normalizedBlowupCharts L) (h.logChartNearGoodPoint L.toDiscreteSubfieldOver) (h.logChartGoodAtVerticalPoints L.toDiscreteSubfieldOver)
    (h.logChartBaseChange L.toDiscreteSubfieldOver) (h.chartExponentMemUnitFaceGroup L.toDiscreteSubfieldOver)
    hW hJ hS hSpt C' τ hτ I Im hIm hJS H1 H2
end
end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
