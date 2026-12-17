import Desingularization.LogResolution.RegularSystemMonomials.LogChartPredicates
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChart
import Desingularization.CommutativeAlgebra.Saturation
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma radical_spanIn_singleton (R : Subalgebra k K) (x : K) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R {x}) = _root_.Desingularization.LogRegularModels.radical R {x} := by
  simp only [_root_.Desingularization.LogRegularModels.radical, _root_.Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

lemma radical_singleton_subset_of_pow_mem_spanIn {R : Subalgebra k K} {x z : K} (h : ∃ n : ℕ, x ^ n ∈ _root_.Desingularization.LogRegularModels.spanIn R {z}) :
    _root_.Desingularization.LogRegularModels.radical R {x} ⊆ _root_.Desingularization.LogRegularModels.radical R {z} := by
  rintro f ⟨hfR, n, hn⟩
  obtain ⟨m, hm⟩ := h
  refine ⟨hfR, n * m, ?_⟩
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton] at hn hm ⊢
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hm
  refine ⟨a ^ m * b, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul] at ha hb ⊢
  rw [pow_mul, ← ha, mul_pow, ← hb]
  push_cast
  ring

lemma mem_spanIn_singleton_of_eq_mul {R : Subalgebra k K} {x z w : K} (hw : w ∈ R) (h : x = w * z) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R {z} := by
  show x ∈ (Submodule.span R {z} : Set K)
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  exact ⟨⟨w, hw⟩, by rw [Subalgebra.smul_def]; exact h.symm⟩

lemma spanIn_subset_spanIn_of_le {S ξ : Subalgebra k K} (h : S ≤ ξ) (X : Set K) : _root_.Desingularization.LogRegularModels.spanIn S X ⊆ _root_.Desingularization.LogRegularModels.spanIn ξ X := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have hmem := Submodule.smul_mem _ (⟨(a : K), h a.2⟩ : ξ) hy
    rw [Subalgebra.smul_def] at hmem ⊢
    exact hmem

lemma spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R X) = _root_.Desingularization.LogRegularModels.spanIn R' X := by
  apply Set.Subset.antisymm
  · exact Submodule.span_le.mpr (spanIn_subset_spanIn_of_le h X)
  · exact Submodule.span_mono Submodule.subset_span

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y) : _root_.Desingularization.LogRegularModels.spanIn R X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y := by
  exact Submodule.span_le.mpr h

lemma laurentMonomial_snoc {r : ℕ} (e : Fin r → Kˣ) (t : Kˣ) (a : Fin (r + 1) → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (Fin.snoc (α := fun _ => Kˣ) e t) a = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Fin.init a) * (t : K) ^ a (Fin.last r) := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init, Units.val_mul, Units.val_zpow_eq_zpow_val]

lemma laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • a) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ^ n := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Pi.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

lemma laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  exact Units.ne_zero _

lemma mem_spanIn_of_eq_mul_of_mem {R : Subalgebra k K} {T : Set K} {x z w : K} (hw : w ∈ R) (hz : z ∈ T) (h : x = w * z) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
  exact Submodule.span_mono (Set.singleton_subset_iff.mpr hz) (mem_spanIn_singleton_of_eq_mul hw h)

end

private lemma laurentMonomial_zero_aux {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]

private lemma laurentMonomial_add_aux {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a a' : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + a') = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a' := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

private lemma mem_of_mem_spec_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {A R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec A) {x : K} (hx : x ∈ A) : x ∈ R := by
  obtain ⟨p, -, rfl⟩ := hR
  exact Algebra.subset_adjoin (Or.inl hx)

lemma nonempty_logCoordinates_of_mem_spec_dilatationChart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hDC : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfDilatation k) (hPr : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfPromotion k)
    {K : Type u} [Field K] [Algebra k K] {A R' : Subalgebra k K} {r c c₁ d : ℕ} {e : Fin r → Kˣ}
    {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c₁ → K} {W : Fin d → K} {a₀ : Fin r → ℤ} (b : Fin c ↪ Fin c₁)
    (l0 : Fin c) (g : K) (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (Desingularization.SemistableReduction.Cubes.principalIdeal g) A e Q y W a₀) (hg0 : g ≠ 0) (hu : _root_.Desingularization.LogRegularModels.IsUnitIn A (g / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀))
    (hy0 : y (b l0) ≠ 0)
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A (Set.range (fun l => y (b l)) ∪ {g}) (y (b l0)))) :
    Nonempty (_root_.Desingularization.LogRegularModels.LogCoordinates R' (_root_.Desingularization.LogRegularModels.spanIn R' {g})) := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, c₁ = n + 1 := ⟨c₁ - 1, by have := (b l0).pos; omega⟩
  obtain ⟨hmono, -⟩ := hL.2.2.2.2.1
  have hsatQ := hL.2.2.1
  have ha₀ : a₀ ∈ Q := hL.2.2.2.2.2.2.1
  have hmonoA : ∀ a ∈ Q, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ∈ A := fun a ha =>
    hmono (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
  have hyA : ∀ i, y i ∈ A := fun i => hmono (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
  set l : Fin (n + 1) := b l0 with hl
  set t : Kˣ := Units.mk0 (y l) hy0 with ht
  have htv : (t : K) = y l := rfl
  set L := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ with hLdef
  have hL0 : L ≠ 0 := laurentMonomial_ne_zero e a₀
  set u := g / L with hudef
  have hgu : g = u * L := (div_mul_cancel₀ g hL0).symm
  have huA : u ∈ A := hu.1
  have hu0 : u ≠ 0 := hu.2.1
  have hu'A : u⁻¹ ∈ A := hu.2.2
  set e' : Fin (r + 1) → Kˣ := Fin.snoc (α := fun _ => Kˣ) e t with he'
  obtain ⟨Q', hQ', hP⟩ := hPr K (principalIdeal g) (principalIdeal (L * y l)) A r n d e Q y W a₀ l t hL htv
    (fun R _ => radical_spanIn_singleton R _)
  set m : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) 0 1 with hmdef
  have hmQ' : m ∈ Q' := (hQ' m).2 ⟨by simp [m], by simp [m]⟩
  have hLm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' m = y l := by
    rw [he', hmdef, laurentMonomial_snoc]; simp [laurentMonomial_zero_aux, htv]
  set v : Fin (r + 1) → ℤ := Fin.snoc (α := fun _ => ℤ) a₀ (-1) with hvdef
  have hLv : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v = L * (y l)⁻¹ := by
    rw [he', hvdef, laurentMonomial_snoc]; simp [htv, hLdef]
  have hLM : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (Fin.snoc (α := fun _ => ℤ) a₀ 1) = L * y l := by
    rw [he', laurentMonomial_snoc]; simp [htv, hLdef]
  set B : Finset (Fin n) := Finset.univ.filter (fun i => l.succAbove i ∈ Set.range b) with hB
  have hD := hDC K (principalIdeal (L * y l)) (principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (Fin.snoc (α := fun _ => ℤ) a₀ 1))) A
    (r + 1) n d e' Q' (fun i => y (l.succAbove i)) W (Fin.snoc (α := fun _ => ℤ) a₀ 1) m B hP hmQ'
    (fun R _ => radical_spanIn_singleton R _)
  set A1 := Algebra.adjoin k (↑A ∪ (fun i => y (l.succAbove i) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' m) '' ↑B) with hA1
  set Q'' : AddSubmonoid (Fin (r + 1) → ℤ) := Q' ⊔ AddSubmonoid.closure {v} with hQ''
  have hmemQ'' : ∀ a, a ∈ Q'' ↔ ∃ q ∈ Q', ∃ j : ℕ, q + j • v = a := by
    intro a
    rw [hQ'', AddSubmonoid.mem_sup]
    simp only [AddSubmonoid.mem_closure_singleton]
    constructor
    · rintro ⟨q, hq, z, ⟨j, rfl⟩, rfl⟩
      exact ⟨q, hq, j, rfl⟩
    · rintro ⟨q, hq, j, rfl⟩
      exact ⟨q, hq, _, ⟨j, rfl⟩, rfl⟩
  have hsat'' : ∀ (a : Fin (r + 1) → ℤ) (N : ℕ), 0 < N → N • a ∈ Q'' → a ∈ Q'' := by
    intro a N hN hNa
    obtain ⟨q, hq, j, hqj⟩ := (hmemQ'' _).1 hNa
    obtain ⟨hq1, hq2⟩ := (hQ' q).1 hq
    have hi : ∀ i : Fin r, (N : ℤ) * a (Fin.castSucc i) = q (Fin.castSucc i) + (j : ℤ) * a₀ i := by
      intro i
      have := congrFun hqj (Fin.castSucc i)
      simp only [hvdef, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Fin.snoc_castSucc] at this
      linarith
    have hlast : (N : ℤ) * a (Fin.last r) = q (Fin.last r) - j := by
      have := congrFun hqj (Fin.last r)
      simp only [hvdef, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, Fin.snoc_last] at this
      linarith
    have hinitN : ∀ (w : Fin r → ℤ) (M : ℕ), (∀ i, (N : ℤ) * w i = Fin.init q i + (M : ℤ) * a₀ i) → w ∈ Q := by
      intro w M hw
      apply hsatQ w N hN
      have : N • w = Fin.init q + M • a₀ := by
        funext i
        simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
        exact hw i
      rw [this]
      exact Q.add_mem hq1 (Q.nsmul_mem ha₀ M)
    by_cases hpos : 0 ≤ a (Fin.last r)
    · refine (hmemQ'' a).2 ⟨a, (hQ' a).2 ⟨hinitN (Fin.init a) j (fun i => ?_), hpos⟩, 0, by simp⟩
      simp only [Fin.init]
      exact hi i
    · rw [not_le] at hpos
      obtain ⟨K', hK'⟩ : ∃ K' : ℕ, (K' : ℤ) = - a (Fin.last r) :=
        ⟨(-a (Fin.last r)).toNat, Int.toNat_of_nonneg (by linarith)⟩
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = q (Fin.last r) := ⟨(q (Fin.last r)).toNat, Int.toNat_of_nonneg hq2⟩
      refine (hmemQ'' a).2 ⟨a - K' • v, (hQ' _).2 ⟨hinitN _ M (fun i => ?_), ?_⟩, K', sub_add_cancel _ _⟩
      · simp only [Fin.init, Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hvdef, Fin.snoc_castSucc]
        linear_combination hi i + a₀ i * hlast - (N : ℤ) * a₀ i * hK' - a₀ i * hM
      · simp only [Pi.sub_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply, hvdef, Fin.snoc_last]
        linarith
  have hFG : Q''.FG := by
    obtain ⟨S, hS, hfin⟩ := (AddSubmonoid.fg_iff Q').1 hP.2.1
    refine (AddSubmonoid.fg_iff Q'').2 ⟨S ∪ {v}, ?_, hfin.union (Set.finite_singleton _)⟩
    rw [AddSubmonoid.closure_union, hS]
  set A2 := Algebra.adjoin k (↑A1 ∪ {f | ∃ a ∈ Q'', f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' a}) with hA2
  have hvQ'' : v ∈ Q'' := AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure rfl)
  have hA12 : ∀ x ∈ A1, x ∈ A2 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hAA2 : ∀ x ∈ A, x ∈ A2 := fun x hx => hA12 x (Algebra.subset_adjoin (Or.inl hx))
  have hLvA2 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v ∈ A2 := Algebra.subset_adjoin (Or.inr ⟨v, hvQ'', rfl⟩)
  have hrad : ∀ R ∈ _root_.Desingularization.LogRegularModels.spec A2,
      _root_.Desingularization.LogRegularModels.radical R (principalIdeal g R) =
        _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (Fin.snoc (α := fun _ => ℤ) a₀ 1)} := by
    intro R hR
    have hmem : ∀ x ∈ A2, x ∈ R := fun x hx => mem_of_mem_spec_aux hR hx
    rw [hLM]
    show _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R {g}) = _
    rw [radical_spanIn_singleton]
    apply Set.Subset.antisymm
    · apply radical_singleton_subset_of_pow_mem_spanIn
      refine ⟨2, mem_spanIn_singleton_of_eq_mul (w := u ^ 2 * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v)
        (R.mul_mem (R.pow_mem (hmem _ (hAA2 _ huA)) 2) (hmem _ hLvA2)) ?_⟩
      rw [hLv, hgu]
      field_simp
    · apply radical_singleton_subset_of_pow_mem_spanIn
      refine ⟨1, mem_spanIn_singleton_of_eq_mul (w := y l * u⁻¹)
        (R.mul_mem (hmem _ (hAA2 _ (hyA l))) (hmem _ (hAA2 _ hu'A))) ?_⟩
      rw [hgu]
      field_simp
  obtain ⟨hNormal, hchart⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k
      K (principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (Fin.snoc (α := fun _ => ℤ) a₀ 1))) (principalIdeal g) A1 (r + 1) n d e' Q' Q'' _ W
      (Fin.snoc (α := fun _ => ℤ) a₀ 1) hD le_sup_left hFG hsat'' hrad
  set A3 := Algebra.adjoin k (↑A ∪ (fun f => f / y l) '' ((Set.range fun l' => y (b l')) ∪ {g})) with hA3
  have hAA3 : ∀ x ∈ A, x ∈ A3 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hgA3 : g / y l ∈ A3 := Algebra.subset_adjoin (Or.inr ⟨g, Or.inr rfl, rfl⟩)
  have hLvA3 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v ∈ A3 := by
    have : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v = g / y l * u⁻¹ := by
      rw [hLv, hgu]
      field_simp
    rw [this]
    exact A3.mul_mem hgA3 (hAA3 _ hu'A)
  have h32 : A3 ≤ A2 := by
    rw [hA3, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hAA2 x hx
    · rcases hf with ⟨l', rfl⟩ | hfg
      · by_cases hl' : l' = l0
        · rw [hl']
          show y l / y l ∈ A2
          rw [div_self hy0]
          exact A2.one_mem
        · have hne : b l' ≠ l := fun h => hl' (b.injective h)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
          have hiB : i ∈ B := Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨l', hi.symm⟩⟩
          apply hA12
          apply Algebra.subset_adjoin
          refine Or.inr ⟨i, hiB, ?_⟩
          show y (l.succAbove i) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' m = y (b l') / y l
          rw [hi, hLm]
      · rw [Set.mem_singleton_iff] at hfg
        rw [hfg]
        have : g / y l = u * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' v := by
          rw [hLv, hgu]
          field_simp
        show g / y l ∈ A2
        rw [this]
        exact A2.mul_mem (hAA2 _ huA) hLvA2
  have h13 : A1 ≤ A3 := by
    rw [hA1, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, hiB, rfl⟩)
    · exact hAA3 x hx
    · obtain ⟨l', hl'⟩ := (Finset.mem_filter.1 hiB).2
      apply Algebra.subset_adjoin
      refine Or.inr ⟨y (b l'), Or.inl ⟨l', rfl⟩, ?_⟩
      show y (b l') / y l = y (l.succAbove i) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' m
      rw [hl', hLm]
  have h23 : A2 ≤ A3 := by
    rw [hA2, Algebra.adjoin_le_iff]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact h13 hx
    · obtain ⟨q, hq, j, rfl⟩ := (hmemQ'' a).1 ha
      obtain ⟨hq1, hq2⟩ := (hQ' q).1 hq
      obtain ⟨M, hM⟩ : ∃ M : ℕ, (M : ℤ) = q (Fin.last r) := ⟨_, Int.toNat_of_nonneg hq2⟩
      have hq' : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' q = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Fin.init q) * y l ^ M := by
        rw [he', laurentMonomial_snoc, ← hM, zpow_natCast, htv]
      rw [laurentMonomial_add_aux, laurentMonomial_nsmul, hq']
      exact A3.mul_mem (A3.mul_mem (hAA3 _ (hmonoA _ hq1)) (A3.pow_mem (hAA3 _ (hyA l)) M)) (A3.pow_mem hLvA3 j)
  have hnorm : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A
      ((Set.range fun l' => y (b l')) ∪ {g}) (y l) = A2 := by
    show _root_.Desingularization.LogRegularModels.normalization A3 = A2
    rw [le_antisymm h32 h23]
    ext x
    rw [mem_normalization_iff]
    exact ⟨hNormal x, fun hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : A2))⟩
  rw [hnorm] at hR'
  obtain ⟨C, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord
      k K (principalIdeal g) A2 (r + 1) n d e' Q'' _ W (Fin.snoc (α := fun _ => ℤ) a₀ 1) hchart R' hR'
  exact ⟨C⟩

private lemma spanIn_subset_self_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K}
    (h : S ⊆ R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem r.2 hy

private lemma adjoin_div_spanIn_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K}
    (s : K) : Algebra.adjoin k (↑R ∪ (fun f => f / s) '' _root_.Desingularization.LogRegularModels.spanIn R S) = Algebra.adjoin k (↑R ∪ (fun f => f / s) '' S) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hf
      induction hf using Submodule.span_induction with
      | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
      | zero =>
        show (0 : K) / s ∈ _
        rw [zero_div]
        exact Subalgebra.zero_mem _
      | add y z _ _ hy hz =>
        show (y + z) / s ∈ _
        rw [add_div]
        exact Subalgebra.add_mem _ hy hz
      | smul r y _ hy =>
        show (r • y) / s ∈ _
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
        exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl r.2)) hy
  · apply Algebra.adjoin_mono
    exact Set.union_subset_union_right _ (Set.image_mono (fun x hx => Submodule.subset_span hx))

theorem dilatationPreservesTransverseCut_of_charts (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hTC : Desingularization.LogResolution.RegularSystemMonomials.ExistsLogChartOfTransverseCut k) (hDC : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfDilatation k) (hPr : Desingularization.LogResolution.RegularSystemMonomials.IsLogChartOfPromotion k) (hCF : Desingularization.LogResolution.RegularSystemMonomials.FreeOfLogChartNonUnits k) (hPE : Desingularization.LogResolution.RegularSystemMonomials.CenterIdealEqSpanOfExtends k) : Desingularization.LogResolution.RegularSystemMonomials.DilatationPreservesTransverseCut k := by
  classical
  intro K _ _ X π a ξ R R' c g hXn hπc hac hRX hξ hg0 hπR hgξ haR hTCut hR'bl hdom
  have SSP := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have NVP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have NBCD := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have LCP := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord k
  have UME := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.unitMonomialExponentMemUnitFaceGroup k
  have SMF := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffMonoidFree k
  obtain ⟨A0, hA0, hRA0, hA0X⟩ := NVP.pt hXn hRX
  have hIsPt : IsPoint R := ⟨A0, hA0, hRA0⟩
  have hgR : g ∈ R := by
    obtain ⟨S, -, hSA, -, hS⟩ := hπc A0 hA0 hA0X
    have hg : g ∈ π R := by
      rw [hπR]
      exact Submodule.subset_span rfl
    rw [hS R hRA0] at hg
    exact spanIn_subset_self_aux (fun x hx => Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hRA0 (hSA hx)) hg
  obtain ⟨A, r, c₁, d, e, Q, y, W, a₀, b, hL, hRA, hQ, hu, -, hcl, hnu⟩ := hTC K π ξ R c g hIsPt hξ hgR hg0 hπR hTCut
  set S0 : Set K := (Set.range fun l => y (b l)) ∪ {g} with hS0
  have haR0 : a R = _root_.Desingularization.LogRegularModels.spanIn R S0 := by
    rw [haR, hcl, hπR]
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    congr 1
    rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  have hRR' : R ≤ R' := hdom.1
  obtain ⟨s, hsS0, hs0, hR's⟩ := (NBCD.at_pt hXn hac hRX haR0).1 ⟨hR'bl, hRR'⟩
  have hR'J0 : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
      (_root_.Desingularization.LogRegularModels.spec A) (fun R0 => _root_.Desingularization.LogRegularModels.spanIn R0 S0) := by
    refine ⟨R, hRA, s, Submodule.subset_span hsS0, hs0, _, rfl, ?_, hdom⟩
    rw [adjoin_div_spanIn_aux]
    exact hR's
  have hAR' : A ≤ R' := le_trans (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hRA) hRR'
  obtain ⟨s', hs'S0, hs'0, hR'A⟩ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.exists_mem_spec_normalizedBlowupChart SSP NVP
    (Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isNormalVariety_spec_of_isAffineChart SSP hL.1) subset_rfl (fun _ _ => rfl) hR'J0 hAR'
  have hR'loc : IsLocalSubalgebra R' := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'A).1
  have hpbπ : _root_.Desingularization.LogRegularModels.pullback X π R' = _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
    rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates SSP hXn hRX hR'loc hdom π, hπR]
    exact spanIn_spanIn_of_le hRR' {g}
  have hpba : _root_.Desingularization.LogRegularModels.pullback X a R' = _root_.Desingularization.LogRegularModels.spanIn R' S0 := by
    rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates SSP hXn hRX hR'loc hdom a, haR0]
    exact spanIn_spanIn_of_le hRR' S0
  have hdivR' : ∀ f ∈ S0, f / s' ∈ R' := fun f hf =>
    Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hR'A
      (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp.div_mem_normalizedBlowupChart A s' hf)
  have hRξ : R ≤ ξ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hξ
  rcases hs'S0 with ⟨l0, rfl⟩ | hs'g
  · have hy0 : y (b l0) ≠ 0 := hs'0
    have hlc := nonempty_logCoordinates_of_mem_spec_dilatationChart k hDC hPr b l0 g hL hg0 hu hy0 hR'A
    refine ⟨by unfold _root_.Desingularization.LogRegularModels.IsLogRegular; rw [hpbπ]; exact hlc, fun hR'ξ => ?_⟩
    exfalso
    have hyξ : y (b l0) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
      rw [hnu]
      exact Submodule.subset_span ⟨l0, rfl⟩
    have hdiv : g / y (b l0) ∈ R' := hdivR' g (Or.inr rfl)
    apply hyξ.2
    refine ⟨hyξ.1, hy0, ?_⟩
    have : (y (b l0))⁻¹ = g / y (b l0) * g⁻¹ := by field_simp
    rw [this]
    exact ξ.mul_mem (hR'ξ hdiv) hgξ.2.2
  · rw [Set.mem_singleton_iff] at hs'g
    subst hs'g
    obtain ⟨hmono, -⟩ := hL.2.2.2.2.1
    have ha₀ : a₀ ∈ Q := hL.2.2.2.2.2.2.1
    set L := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ with hLdef
    have hL0 : L ≠ 0 := laurentMonomial_ne_zero e a₀
    set u := s' / L with hudef
    have hgu : s' = u * L := (div_mul_cancel₀ s' hL0).symm
    have huA : u ∈ A := hu.1
    have hu0 : u ≠ 0 := hu.2.1
    have hu'A : u⁻¹ ∈ A := hu.2.2
    have hLA : L ∈ A := hmono (Algebra.subset_adjoin (Or.inl (Or.inl ⟨a₀, ha₀, rfl⟩)))
    set B : Finset (Fin c₁) := Finset.univ.filter (fun i => i ∈ Set.range b) with hB
    have hbB : ∀ l, b l ∈ B := fun l => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨l, rfl⟩⟩
    set A1 := Algebra.adjoin k (↑A ∪ (fun i => y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀) '' ↑B) with hA1
    have hAA1 : ∀ x ∈ A, x ∈ A1 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hradD : ∀ R0 ∈ _root_.Desingularization.LogRegularModels.spec A1,
        _root_.Desingularization.LogRegularModels.radical R0 (principalIdeal s' R0) = _root_.Desingularization.LogRegularModels.radical R0 {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀} := by
      intro R0 hR0
      have hmem : ∀ x ∈ A, x ∈ R0 := fun x hx => mem_of_mem_spec_aux hR0 (hAA1 x hx)
      show _root_.Desingularization.LogRegularModels.radical R0 (_root_.Desingularization.LogRegularModels.spanIn R0 {s'}) = _
      rw [radical_spanIn_singleton]
      apply Set.Subset.antisymm
      · apply radical_singleton_subset_of_pow_mem_spanIn
        exact ⟨1, mem_spanIn_singleton_of_eq_mul (w := u) (hmem _ huA) (by rw [pow_one, hgu])⟩
      · apply radical_singleton_subset_of_pow_mem_spanIn
        refine ⟨1, mem_spanIn_singleton_of_eq_mul (w := u⁻¹) (hmem _ hu'A) ?_⟩
        rw [pow_one, hgu, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    have hD := hDC K (principalIdeal s') (principalIdeal s') A r c₁ d e Q y W a₀ a₀ B hL ha₀ hradD
    have hA3 : Algebra.adjoin k (↑A ∪ (fun f => f / s') '' S0) = A1 := by
      apply le_antisymm
      · rw [Algebra.adjoin_le_iff]
        rintro x (hx | ⟨f, hf, rfl⟩)
        · exact hAA1 x hx
        · rcases hf with ⟨l, rfl⟩ | hf
          · have : y (b l) / s' = u⁻¹ * (y (b l) / L) := by
              rw [hgu]
              field_simp
            show y (b l) / s' ∈ A1
            rw [this]
            exact A1.mul_mem (hAA1 _ hu'A) (Algebra.subset_adjoin (Or.inr ⟨b l, hbB l, rfl⟩))
          · rw [Set.mem_singleton_iff] at hf
            show f / s' ∈ A1
            rw [hf, div_self hg0]
            exact A1.one_mem
      · rw [hA1, Algebra.adjoin_le_iff]
        rintro x (hx | ⟨i, hi, rfl⟩)
        · exact Algebra.subset_adjoin (Or.inl hx)
        · obtain ⟨l, rfl⟩ := (Finset.mem_filter.1 hi).2
          have : y (b l) / L = u * (y (b l) / s') := by
            rw [hgu]
            field_simp
          show y (b l) / L ∈ _
          rw [this]
          exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl huA))
            (Algebra.subset_adjoin (Or.inr ⟨y (b l), Or.inl ⟨l, rfl⟩, rfl⟩))
    have hR'A1 : R' ∈ _root_.Desingularization.LogRegularModels.spec A1 := by
      have hn : _root_.Desingularization.LogRegularModels.normalization A1 = A1 := by
        ext x
        rw [mem_normalization_iff]
        exact ⟨hD.1.2.2 x, fun hx => isIntegral_algebraMap (x := (⟨x, hx⟩ : A1))⟩
      have := hR'A
      unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart at this
      rw [hA3, hn] at this
      exact this
    have hA1R' : A1 ≤ R' := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hR'A1
    obtain ⟨C0, -⟩ := LCP K (principalIdeal s') A1 r c₁ d e Q _ W a₀ hD R' hR'A1
    refine ⟨by unfold _root_.Desingularization.LogRegularModels.IsLogRegular; rw [hpbπ]; exact ⟨C0⟩, fun hR'ξ => ⟨?_, ?_⟩⟩
    · have hAξ : ∀ x ∈ A, x ∈ ξ := fun x hx =>
        hRξ (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.le_of_mem_spec hRA hx)
      have hLξ : L ∈ ξ := hAξ _ hLA
      have hLinv : L⁻¹ = u * s'⁻¹ := by
        rw [hgu]
        field_simp
      have hLiξ : L⁻¹ ∈ ξ := by
        rw [hLinv]
        exact ξ.mul_mem (hAξ _ huA) hgξ.2.2
      have hsnc := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.GoodLocus.snc_of_isEtaleLogChart_of_mem_spec SSP LCP UME SMF hD hQ hR'A1
      have hsA : s' ∈ A := by
        rw [hgu]
        exact A.mul_mem huA hLA
      have hsub : principalIdeal s' R' ⊆ R' := by
        apply spanIn_subset_self_aux
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hAR' hsA
      have hnonu : ∀ l, (fun i => if i ∈ B then y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ else y i) (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
        intro l
        show (if b l ∈ B then y (b l) / L else y (b l)) ∈ _
        rw [if_pos (hbB l)]
        refine ⟨hA1R' (Algebra.subset_adjoin (Or.inr ⟨b l, hbB l, rfl⟩)), fun hunit => ?_⟩
        have hyξ : y (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
          rw [hnu]
          exact Submodule.subset_span ⟨l, rfl⟩
        apply hyξ.2
        have hyL0 : y (b l) / L ≠ 0 := hunit.2.1
        have hy0 : y (b l) ≠ 0 := by
          intro h
          apply hyL0
          rw [h, zero_div]
        refine ⟨hyξ.1, hy0, ?_⟩
        have : (y (b l))⁻¹ = (y (b l) / L)⁻¹ * L⁻¹ := by
          rw [inv_div]
          field_simp
        rw [this]
        exact ξ.mul_mem (hR'ξ hunit.2.2) hLiξ
      obtain ⟨C, b'', hCsnc, hCy⟩ := hCF K (principalIdeal s') A1 R' r c₁ d c e Q _ W a₀ b hD hR'A1 hsub hsnc hnonu
      have hξR' : ξ ∈ _root_.Desingularization.LogRegularModels.spec R' := SSP.mid hξ hRR' hR'ξ
      have hnuξ : _root_.Desingularization.LogRegularModels.nonUnits ξ =
          _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range fun l => (fun i => if i ∈ B then y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ else y i) (b l)) := by
        rw [hnu]
        apply Set.Subset.antisymm
        · apply spanIn_subset_of_subset_spanIn
          rintro x ⟨l, rfl⟩
          refine mem_spanIn_of_eq_mul_of_mem (w := L) hLξ ⟨l, rfl⟩ ?_
          show y (b l) = L * (if b l ∈ B then y (b l) / L else y (b l))
          rw [if_pos (hbB l)]
          field_simp
        · apply spanIn_subset_of_subset_spanIn
          rintro x ⟨l, rfl⟩
          refine mem_spanIn_of_eq_mul_of_mem (w := L⁻¹) hLiξ ⟨l, rfl⟩ ?_
          show (if b l ∈ B then y (b l) / L else y (b l)) = L⁻¹ * y (b l)
          rw [if_pos (hbB l)]
          field_simp
      have hcl' := hPE K (principalIdeal s') R' ξ c _ ⟨A1, hD.1, hR'A1⟩ ⟨C, b'', hCsnc, hCy⟩ hξR' hnuξ
      unfold IsTransverseCut
      rw [hpbπ]
      refine ⟨C, b'', hCsnc, ?_⟩
      rw [hcl']
      simp only [hCy]
    · rw [hpba, hpbπ]
      apply spanIn_subset_of_subset_spanIn
      rintro f (⟨l, rfl⟩ | hf)
      · exact mem_spanIn_of_eq_mul_of_mem (hdivR' _ (Or.inl ⟨l, rfl⟩)) rfl (div_mul_cancel₀ _ hg0).symm
      · rw [Set.mem_singleton_iff] at hf
        rw [hf]
        exact Submodule.subset_span rfl

end Desingularization.LogResolution.RegularSystemMonomials
