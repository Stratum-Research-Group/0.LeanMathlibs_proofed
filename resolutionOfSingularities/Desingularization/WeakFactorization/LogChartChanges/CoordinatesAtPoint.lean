import Desingularization.WeakFactorization.LogChartChanges.RadicalsOfMonomials
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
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
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

private theorem cap_lm_eq {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

private theorem cap_lm_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (a + b) =
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a *
        Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b := by
  simp only [cap_lm_eq, ← Finset.prod_mul_distrib, Pi.add_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact zpow_add₀ (Units.ne_zero _) _ _

private theorem cap_lm_ne_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a ≠ 0 := by
  rw [cap_lm_eq]
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (Units.ne_zero _)

private theorem cap_isUnitIn_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {f : K} (hf : f ∈ R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R f ↔ IsUnit (⟨f, hf⟩ : R) := by
  constructor
  · rintro ⟨-, h0, hi⟩
    exact ⟨⟨⟨f, hf⟩, ⟨f⁻¹, hi⟩, Subtype.ext (show f * f⁻¹ = 1 from mul_inv_cancel₀ h0),
      Subtype.ext (show f⁻¹ * f = 1 from inv_mul_cancel₀ h0)⟩, rfl⟩
  · intro h
    obtain ⟨g, hg⟩ := h.exists_right_inv
    have hg' : f * (g : K) = 1 := congrArg Subtype.val hg
    refine ⟨hf, left_ne_zero_of_mul_eq_one hg', ?_⟩
    rw [inv_eq_of_mul_eq_one_right hg']
    exact g.2

private theorem cap_isUnitIn_prod {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (x : ι → K) (n : ι → ℕ)
    (hx : ∀ i, x i ∈ R) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, x i ^ n i) ↔
      ∀ i ∈ s, n i ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn R (x i) := by
  classical
  have hmem : ∀ t : Finset ι, (∏ i ∈ t, x i ^ n i) ∈ R := fun t =>
    Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hx i) _
  have key : ∀ t : Finset ι, IsUnit (⟨∏ i ∈ t, x i ^ n i, hmem t⟩ : R) ↔
      ∀ i ∈ t, n i ≠ 0 → IsUnit (⟨x i, hx i⟩ : R) := by
    intro t
    have hprod : (⟨∏ i ∈ t, x i ^ n i, hmem t⟩ : R) = ∏ i ∈ t, (⟨x i, hx i⟩ : R) ^ n i := by
      apply Subtype.ext
      simp
    rw [hprod]
    clear hprod
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, IsUnit.mul_iff, Finset.forall_mem_insert]
      by_cases hn : n j = 0
      · rw [hn, pow_zero]
        exact and_congr (iff_of_true isUnit_one fun h => absurd rfl h) ih
      · rw [isUnit_pow_iff hn]
        exact and_congr ⟨fun h _ => h, fun h => h hn⟩ ih
  rw [cap_isUnitIn_iff (hmem s), key]
  simp only [cap_isUnitIn_iff (hx _)]

private theorem cap_prod_extend {K : Type u} [Field K] {r m : ℕ} {σ : Fin m → Fin r} (hσ : Function.Injective σ) (x : Fin r → K)
    (g : Fin m → ℤ) : ∏ j, x j ^ Function.extend σ g 0 j = ∏ i, x (σ i) ^ g i := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map ⟨σ, hσ⟩))]
  · rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [hσ.extend_apply]
  · intro j _ hj
    have hj' : ¬ ∃ i, σ i = j := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    rw [Function.extend_apply' _ _ _ hj']
    simp

theorem exists_logCoordinates_at_point_of_chart (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {A R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec A) {πT : Set K} (hrad : _root_.Desingularization.LogRegularModels.radical R' πT = _root_.Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀}) :
    ∃ C : _root_.Desingularization.LogRegularModels.LogCoordinates R' πT, Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ ∃ σ : Fin C.r → Fin r, Function.Injective σ ∧
      (∀ i, (C.e i : K) = e (σ i)) ∧ (∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j) ↔ ∃ i, σ i = j) := by
  classical
  have hR'' := hR'
  simp only [_root_.Desingularization.LogRegularModels.spec] at hR''
  obtain ⟨p, -, hRp⟩ := hR''
  have hAR : A ≤ R' := by
    rw [hRp]
    intro x hx
    exact Algebra.subset_adjoin (Or.inl hx)
  obtain ⟨-, -, -, -, ⟨hmA, -⟩, -, ha₀Q, ha₀, -⟩ := id hL
  have hsingle : ∀ j : Fin r, (Pi.single j 1 : Fin r → ℤ) ∈ Q := fun j =>
    (hQ _).2 fun i => by
      by_cases h : i = j
      · subst h; simp
      · simp [Pi.single_apply, h]
  have heR : ∀ j, (e j : K) ∈ R' := by
    intro j
    apply hAR
    apply hmA
    rw [← laurentMonomial_single e j]
    simp only [LogCharts.monomialSubalgebra]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, hsingle j, rfl⟩))
  have hmono : ∀ b : Fin r → ℤ, (∀ i, 0 ≤ b i) →
      (_root_.Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial e b) ↔
        ∀ j, b j ≠ 0 → _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K)) := by
    intro b hb
    have hb' : LogCharts.laurentMonomial e b = ∏ i ∈ Finset.univ, (e i : K) ^ (b i).toNat := by
      rw [cap_lm_eq]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hb i)]
    rw [hb', cap_isUnitIn_prod _ _ _ heR]
    simp only [Finset.mem_univ, true_implies]
    refine forall_congr' fun j => imp_congr_left ?_
    have := hb j
    constructor <;> intro h <;> omega
  obtain ⟨C0, φ, hφs, hCQ, hker0, hratio, -⟩ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord
      k K π A r c d e Q y W a₀ hL R' hR'
  have hUF := LogCharts.unitMonomialExponentMemUnitFaceGroup k (subalgebraSpectrumProperties k)
    K π A r c d e Q y W a₀ hL R' hR'
  have hkerφ : ∀ a, φ a = 0 ↔
      ∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K) → a j = 0 := by
    intro a
    constructor
    · intro ha
      have hu : _root_.Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial e a) := by
        have h := hratio a
        have h1 : LogCharts.laurentMonomial C0.e (0 : Fin C0.r → ℤ) = 1 := by simp [cap_lm_eq]
        rwa [ha, h1, div_one] at h
      let Z : AddSubgroup (Fin r → ℤ) :=
        { carrier := {a | ∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K) → a j = 0}
          add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
          zero_mem' := fun j _ => rfl
          neg_mem' := fun {a} ha j hj => by simp [ha j hj] }
      have hle : AddSubgroup.closure {b | b ∈ Q ∧
          _root_.Desingularization.LogRegularModels.IsUnitIn R' (LogCharts.laurentMonomial e b)} ≤ Z := by
        rw [AddSubgroup.closure_le]
        rintro b ⟨hbQ, hbu⟩ j hj
        by_contra hbj
        exact hj (((hmono b ((hQ b).1 hbQ)).1 hbu) j hbj)
      exact hle (hUF a hu)
    · intro ha
      have hzero : ∀ b : Fin r → ℤ, (∀ i, 0 ≤ b i) →
          (∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K) → b j = 0) → φ b = 0 := by
        intro b hb hbU
        rw [hker0 b ((hQ b).2 hb)]
        exact (hmono b hb).2 fun j hj => by
          by_contra hU
          exact hj (hbU j hU)
      have hsplit : a = (fun j => ((a j).toNat : ℤ)) - (fun j => ((-a j).toNat : ℤ)) := by
        funext j
        simp only [Pi.sub_apply]
        omega
      rw [hsplit, map_sub, hzero _ (fun j => by positivity) (fun j hj => by simp [ha j hj]),
        hzero _ (fun j => by positivity) (fun j hj => by simp [ha j hj]), sub_zero]
  let s : Finset (Fin r) :=
    Finset.univ.filter fun j => ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K)
  let σ : Fin s.card → Fin r := fun i => s.orderEmbOfFin rfl i
  have hσinj : Function.Injective σ := (s.orderEmbOfFin rfl).injective
  have hσs : ∀ i, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e (σ i) : K) := fun i =>
    (Finset.mem_filter.1 (s.orderEmbOfFin_mem rfl i)).2
  have hσsurj : ∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j : K) → ∃ i, σ i = j := by
    intro j hj
    have hj' : j ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      simp [s, hj]
    exact hj'
  have hext_add : ∀ b b' : Fin s.card → ℤ,
      Function.extend σ (b + b') 0 = Function.extend σ b 0 + Function.extend σ b' 0 := by
    intro b b'
    funext j
    by_cases h : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := h
      simp [hσinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  have hext_zero : Function.extend σ (0 : Fin s.card → ℤ) 0 = 0 := by
    funext j
    by_cases h : ∃ i, σ i = j
    · obtain ⟨i, rfl⟩ := h
      simp [hσinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ h]
  have hφext : ∀ a, φ (Function.extend σ (a ∘ σ) 0) = φ a := by
    intro a
    rw [← sub_eq_zero, ← map_sub, hkerφ]
    intro j hj
    obtain ⟨i, rfl⟩ := hσsurj j hj
    simp [hσinj.extend_apply]
  let ψ : (Fin s.card → ℤ) →+ (Fin C0.r → ℤ) :=
    { toFun := fun b => φ (Function.extend σ b 0)
      map_zero' := by simp only [hext_zero, map_zero]
      map_add' := fun b b' => by simp only [hext_add, map_add] }
  have hψinj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h := (hkerφ _).1 hb
    funext i
    have h2 := h (σ i) (hσs i)
    simpa [hσinj.extend_apply] using h2
  have hψsurj : Function.Surjective ψ := by
    intro v
    obtain ⟨a, rfl⟩ := hφs v
    exact ⟨a ∘ σ, hφext a⟩
  have hcard : s.card = C0.r := by
    have e1 := (AddEquiv.ofBijective ψ ⟨hψinj, hψsurj⟩).toIntLinearEquiv.finrank_eq
    rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at e1
  let Q' : AddSubmonoid (Fin s.card → ℤ) :=
    { carrier := {a | ∀ i, 0 ≤ a i}
      add_mem' := fun {a b} ha hb i => add_nonneg (ha i) (hb i)
      zero_mem' := fun i => le_rfl }
  have hfg : Q'.FG := by
    let G := Finset.univ.image (fun i => (Pi.single i 1 : Fin s.card → ℤ))
    refine (AddSubmonoid.fg_iff Q').2 ⟨(G : Set (Fin s.card → ℤ)), le_antisymm ?_ ?_, G.finite_toSet⟩ <;>
      dsimp only [G]
    · rw [AddSubmonoid.closure_le]
      intro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      intro i'
      by_cases h : i' = i
      · subst h; simp
      · simp [Pi.single_apply, h]
    · intro a ha
      have haj : ∀ j, 0 ≤ a j := fun j => ha j
      have h : a = ∑ i, (a i).toNat • (Pi.single i 1 : Fin s.card → ℤ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply, Int.toNat_of_nonneg (haj j), haj j]
      rw [h]
      exact AddSubmonoid.sum_mem _ fun i _ =>
        AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (by simp)) _
  have hsat : ∀ (a : Fin s.card → ℤ) (n : ℕ), 0 < n → n • a ∈ Q' → a ∈ Q' := by
    intro a n hn ha i
    have h := ha i
    simp only [Pi.smul_apply, nsmul_eq_mul] at h
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    by_contra hc
    nlinarith [not_le.1 hc]
  have hgen : AddSubgroup.closure (Q' : Set (Fin s.card → ℤ)) = ⊤ := by
    rw [eq_top_iff]
    intro a _
    have h : a = (fun i => ((a i).toNat : ℤ)) - (fun i => ((-a i).toNat : ℤ)) := by
      funext i
      simp only [Pi.sub_apply]
      omega
    rw [h]
    exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure fun i => by positivity)
      (AddSubgroup.subset_closure fun i => by positivity)
  have hmaxl : _root_.Desingularization.LogRegularModels.nonUnits R' =
      _root_.Desingularization.LogRegularModels.spanIn R'
        ({f | ∃ a ∈ Q', a ≠ 0 ∧ f = ((∏ i, e (σ i) ^ a i : Kˣ) : K)} ∪ Set.range C0.y) := by
    rw [C0.maxl]
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro f (⟨b, hb, hb0, rfl⟩ | hf)
      · rw [hCQ] at hb
        obtain ⟨a, haQ, rfl⟩ := hb
        have hu := hratio (Function.extend σ (a ∘ σ) 0)
        rw [hφext a] at hu
        have hval : ((∏ i, C0.e i ^ φ a i : Kˣ) : K) =
            (LogCharts.laurentMonomial e (Function.extend σ (a ∘ σ) 0) /
              LogCharts.laurentMonomial C0.e (φ a))⁻¹ *
              LogCharts.laurentMonomial e (Function.extend σ (a ∘ σ) 0) := by
          rw [inv_div, div_mul_cancel₀ _ (cap_lm_ne_zero e _)]
          rfl
        rw [SetLike.mem_coe, hval]
        refine Submodule.smul_mem _ (⟨_, hu.2.2⟩ : R') (Submodule.subset_span (Or.inl ⟨a ∘ σ, ?_, ?_, ?_⟩))
        · exact fun i => (hQ a).1 haQ (σ i)
        · intro h0
          apply hb0
          rw [← hφext a, h0, hext_zero, map_zero]
        · rw [cap_lm_eq, cap_prod_extend hσinj]
          simp [Units.coe_prod]
      · exact Submodule.subset_span (Or.inr hf)
    · rw [Submodule.span_le]
      rintro f (⟨g, hg, hg0, rfl⟩ | hf)
      · have haQ : Function.extend σ g 0 ∈ Q := (hQ _).2 fun j => by
          by_cases h : ∃ i, σ i = j
          · obtain ⟨i, rfl⟩ := h
            rw [hσinj.extend_apply]
            exact hg i
          · rw [Function.extend_apply' _ _ _ h]
            exact le_rfl
        have hφa : φ (Function.extend σ g 0) ∈ C0.Q := by
          rw [hCQ]
          exact AddSubmonoid.mem_map_of_mem φ haQ
        have hφa0 : φ (Function.extend σ g 0) ≠ 0 := by
          intro h0
          apply hg0
          funext i
          have h := (hkerφ _).1 h0 (σ i) (hσs i)
          simpa [hσinj.extend_apply] using h
        have hu := hratio (Function.extend σ g 0)
        have hval : ((∏ i, e (σ i) ^ g i : Kˣ) : K) =
            (LogCharts.laurentMonomial e (Function.extend σ g 0) /
              LogCharts.laurentMonomial C0.e (φ (Function.extend σ g 0))) *
              LogCharts.laurentMonomial C0.e (φ (Function.extend σ g 0)) := by
          rw [div_mul_cancel₀ _ (cap_lm_ne_zero _ _), cap_lm_eq, cap_prod_extend hσinj]
          simp [Units.coe_prod]
        rw [SetLike.mem_coe, hval]
        exact Submodule.smul_mem _ (⟨_, hu.1⟩ : R')
          (Submodule.subset_span (Or.inl ⟨_, hφa, hφa0, rfl⟩))
      · exact Submodule.subset_span (Or.inr hf)
  have ha₀1 : ∀ j, 1 ≤ a₀ j := by
    intro j
    obtain ⟨n, hn⟩ := ha₀ _ (hsingle j)
    have h1 : 0 ≤ (n • a₀ - Pi.single j 1 : Fin r → ℤ) j := (hQ _).1 hn j
    have h0 := (hQ _).1 ha₀Q j
    rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    have hn0 : (0 : ℤ) ≤ n := by positivity
    nlinarith
  have hz : ((∏ i, e (σ i) ^ (1 : ℤ) : Kˣ) : K) =
      LogCharts.laurentMonomial e (Function.extend σ (fun _ => (1 : ℤ)) 0) := by
    rw [cap_lm_eq, cap_prod_extend hσinj]
    simp [Units.coe_prod]
  have hbdry : ∃ b₀ ∈ Q', (∀ a ∈ Q', ∃ n : ℕ, n • b₀ - a ∈ Q') ∧
      _root_.Desingularization.LogRegularModels.radical R' πT =
        _root_.Desingularization.LogRegularModels.radical R' {((∏ i, e (σ i) ^ b₀ i : Kˣ) : K)} := by
    refine ⟨fun _ => 1, fun _ => zero_le_one, fun a _ => ⟨∑ i, (a i).toNat, fun i => ?_⟩, ?_⟩
    · have h1 : (a i).toNat ≤ ∑ i, (a i).toNat :=
        Finset.single_le_sum (f := fun i => (a i).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have h1' : ((a i).toNat : ℤ) ≤ ((∑ i, (a i).toNat : ℕ) : ℤ) := by exact_mod_cast h1
      have h2 : a i ≤ (a i).toNat := Int.self_le_toNat _
      show 0 ≤ (∑ i, (a i).toNat) • (1 : ℤ) - a i
      rw [nsmul_eq_mul, mul_one]
      linarith
    · rw [hrad, hz]
      apply radical_singleton_eq_of_pow_mem
      · refine ⟨1, ?_⟩
        rw [pow_one]
        have hmem : LogCharts.laurentMonomial e (a₀ - Function.extend σ (fun _ => (1 : ℤ)) 0) ∈ R' :=
          laurentMonomial_mem e heR _ fun j hj => by
            exfalso
            by_cases h : ∃ i, σ i = j
            · obtain ⟨i, rfl⟩ := h
              simp only [Pi.sub_apply, hσinj.extend_apply] at hj
              linarith [ha₀1 (σ i)]
            · simp only [Pi.sub_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, sub_zero] at hj
              linarith [ha₀1 j]
        have hdec : LogCharts.laurentMonomial e a₀ =
            LogCharts.laurentMonomial e (a₀ - Function.extend σ (fun _ => (1 : ℤ)) 0) *
              LogCharts.laurentMonomial e (Function.extend σ (fun _ => (1 : ℤ)) 0) := by
          rw [← cap_lm_add, sub_add_cancel]
        simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
        rw [hdec]
        exact Submodule.smul_mem _ (⟨_, hmem⟩ : R') (Submodule.subset_span rfl)
      · refine ⟨∑ j, (a₀ j).toNat, ?_⟩
        have hmem : LogCharts.laurentMonomial e
            ((∑ j, (a₀ j).toNat) • Function.extend σ (fun _ => (1 : ℤ)) 0 - a₀) ∈ R' :=
          laurentMonomial_mem e heR _ fun j hj => by
            by_contra hU
            obtain ⟨i, rfl⟩ := hσsurj j hU
            have hj' : ((∑ j, (a₀ j).toNat) • Function.extend σ (fun _ => (1 : ℤ)) 0 - a₀) (σ i) =
                ((∑ j, (a₀ j).toNat : ℕ) : ℤ) - a₀ (σ i) := by
              show (∑ j, (a₀ j).toNat) • Function.extend σ (fun _ => (1 : ℤ)) 0 (σ i) - a₀ (σ i) = _
              rw [hσinj.extend_apply]
              show (∑ j, (a₀ j).toNat) • (1 : ℤ) - a₀ (σ i) = _
              rw [nsmul_eq_mul, mul_one]
            rw [hj'] at hj
            have h1 : (a₀ (σ i)).toNat ≤ ∑ j, (a₀ j).toNat :=
              Finset.single_le_sum (f := fun j => (a₀ j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ (σ i))
            have h1' : ((a₀ (σ i)).toNat : ℤ) ≤ ((∑ j, (a₀ j).toNat : ℕ) : ℤ) := by exact_mod_cast h1
            have h2 : a₀ (σ i) ≤ (a₀ (σ i)).toNat := Int.self_le_toNat _
            linarith
        have hpow : ∀ (n : ℕ) (b : Fin r → ℤ),
            LogCharts.laurentMonomial e b ^ n = LogCharts.laurentMonomial e (n • b) := by
          intro n b
          induction n with
          | zero => simp [cap_lm_eq]
          | succ n ih => rw [pow_succ, ih, succ_nsmul, cap_lm_add]
        have hdec : LogCharts.laurentMonomial e (Function.extend σ (fun _ => (1 : ℤ)) 0) ^ (∑ j, (a₀ j).toNat) =
            LogCharts.laurentMonomial e
              ((∑ j, (a₀ j).toNat) • Function.extend σ (fun _ => (1 : ℤ)) 0 - a₀) *
              LogCharts.laurentMonomial e a₀ := by
          rw [hpow, ← cap_lm_add, sub_add_cancel]
        simp only [_root_.Desingularization.LogRegularModels.spanIn, SetLike.mem_coe]
        rw [hdec]
        exact Submodule.smul_mem _ (⟨_, hmem⟩ : R') (Submodule.subset_span rfl)
  refine ⟨⟨s.card, C0.c, C0.d, fun i => e (σ i), Q', C0.y, C0.W, hfg, hsat, hgen, hmaxl, C0.res, C0.sep,
    ?_, hbdry⟩, ?_, σ, hσinj, fun i => rfl, ?_⟩
  · rw [C0.dim, hcard]
  · unfold IsSncLogCoord
    exact fun a => Iff.rfl
  · intro j
    constructor
    · exact hσsurj j
    · rintro ⟨i, rfl⟩
      exact hσs i

end Desingularization.WeakFactorization.LogChartChanges
