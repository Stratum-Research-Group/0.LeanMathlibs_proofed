import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.MultiplicityOneOfUniformizerSpan
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.StratumClosureCutOverAlgClosed
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem eq_one_of_isUnitIn_div_laurentMonomial {kk K : Type u} [Field kk] [Field K] [Algebra kk K] (hMonomialUnitExponentZero : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnitExponentZero kk)
    {S : Subalgebra kk K} (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S) {ϖ : K} (hϖ : ϖ ≠ 0) (C' : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ}))
    (hu' : Desingularization.LogRegularModels.IsUnitIn S (ϖ * (∏ i, (C'.e i : K))⁻¹)) (s : Fin C'.r → ℤ)
    (hs : Desingularization.LogRegularModels.IsUnitIn S (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e s)) : s = fun _ => 1 := by
  apply Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hS C'
  have h2 : Desingularization.LogRegularModels.IsUnitIn S (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e s / ϖ) := by
    have := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_inv hs; rwa [inv_div] at this
  have h3 : Desingularization.LogRegularModels.IsUnitIn S (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e (fun _ => 1)) := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_one, div_eq_mul_inv]; exact hu'
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_div_trans hϖ h2 h3

theorem isUnitIn_one {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {S : Subalgebra kk K} : Desingularization.LogRegularModels.IsUnitIn S (1 : K) :=
  ⟨S.one_mem, one_ne_zero, by simpa using S.one_mem⟩

theorem isUnitIn_finset_prod {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {S : Subalgebra kk K} {ι : Type*}
    (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn S (f i)) : Desingularization.LogRegularModels.IsUnitIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_mul) Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_one h

private theorem isUnitIn_pow_of_isUnitIn {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {S : Subalgebra kk K} {x : K}
    (h : Desingularization.LogRegularModels.IsUnitIn S x) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn S (x ^ n) := by
  induction n with
  | zero => simpa using (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_one (S := S))
  | succ n ih => rw [pow_succ]; exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_mul ih h

private theorem laurentMonomial_add_exponents {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (x y : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (x + y) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e x * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e y := by
  simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

private theorem laurentMonomial_zero_eq_one {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e 0 = 1 := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]

theorem laurentMonomial_nsmul_exponent {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (x : Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (n • x) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e x ^ n := by
  induction n with
  | zero => simp [_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_zero_eq_one]
  | succ n ih => rw [succ_nsmul, _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add_exponents, ih, pow_succ]

theorem laurentMonomial_sum {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℤ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_zero_eq_one]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add_exponents, ih]

theorem isUnitIn_div_laurentMonomial_sum_smul {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {S : Subalgebra kk K} {n r' : ℕ}
    (e : Fin n → Kˣ) (e' : Fin r' → Kˣ) (a : Fin n → ℤ) (ha : ∀ i, 0 ≤ a i) (b : Fin n → Fin r' → ℤ) {ϖ : K}
    (hϖ : Desingularization.LogRegularModels.IsUnitIn S (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a)) (hb : ∀ i, a i ≠ 0 → Desingularization.LogRegularModels.IsUnitIn S ((e i : K) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (b i))) :
    Desingularization.LogRegularModels.IsUnitIn S (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (∑ i, (a i).toNat • b i)) := by
  have hM : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (b i) ≠ 0 := fun i => by
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]; exact Units.ne_zero _
  have hid : ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (∑ i, (a i).toNat • b i) =
      (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a) * ∏ i, ((e i : K) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (b i)) ^ (a i).toNat := by
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_sum, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_eq_prod_pow_toNat e a ha]
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_nsmul_exponent, div_pow, Finset.prod_div_distrib]
    have h1 : (∏ i, (e i : K) ^ (a i).toNat) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (Units.ne_zero _)
    have h2 : (∏ i, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' (b i) ^ (a i).toNat) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hM i)
    field_simp
  rw [hid]
  refine Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_mul hϖ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_finset_prod _ _ fun i _ => ?_)
  by_cases h0 : a i = 0
  · rw [h0]; simpa using (_root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_one (S := S))
  · exact isUnitIn_pow_of_isUnitIn (hb i h0) _

theorem monomialBase_mem {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {T : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R T) (hQ : ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i) (i : Fin C.r) : (C.e i : K) ∈ R := by
  classical
  have hq : (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := (hQ _).2 fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  have hne : (Pi.single i 1 : Fin C.r → ℤ) ≠ 0 := by
    intro h; have := congrFun h i; simp at this
  have hf : ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]; simp
  have hmem : (C.e i : K) ∈ Desingularization.LogRegularModels.nonUnits R := by
    rw [C.maxl]
    exact Submodule.subset_span (Or.inl ⟨_, hq, hne, hf.symm⟩)
  exact hmem.1

theorem laurentMonomial_mem_of_nonneg {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R : Subalgebra kk K} {T : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R T) (hQ : ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i) (a : Fin C.r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ∈ R := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_eq_prod_pow_toNat C.e a ha]
  exact Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialBase_mem C hQ i) _

theorem monomialBase_mem_monomials_of_exponent_ne_zero {kk K : Type u} [Field kk] [Field K] [Algebra kk K] {R S : Subalgebra kk K} {T : Set K}
    (hRS : R ≤ S) (C : Desingularization.LogRegularModels.LogCoordinates R T) (hQ : ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i) {ϖ : K} (a : Fin C.r → ℤ)
    (ha : ∀ i, 0 ≤ a i) (hu : Desingularization.LogRegularModels.IsUnitIn R (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a)) (i : Fin C.r) (hai : a i ≠ 0) :
    (C.e i : K) ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn S {ϖ}) S := by
  classical
  set d : Fin C.r → ℤ := a - Pi.single i 1
  have hd : ∀ j, 0 ≤ d j := fun j => by
    by_cases h : j = i
    · rw [h]; have := ha i; simp [d]; omega
    · simp [d, h, ha j]
  have hδ : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e (Pi.single i 1) = C.e i := by
    simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  have hsplit : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a = (C.e i : K) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e d := by
    rw [← hδ, ← _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_add_exponents]; congr 1; simp [d]
  have hM : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a ≠ 0 := by simp only [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]; exact Units.ne_zero _
  have hϖ : ϖ = (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e d * (C.e i : K) := by
    rw [mul_assoc, mul_comm (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e d), ← hsplit]; field_simp
  have hw : (ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e d ∈ S :=
    Subalgebra.mul_mem _ (hRS hu.1) (hRS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_mem_of_nonneg C hQ d hd))
  have heS : (C.e i : K) ∈ S := hRS (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialBase_mem C hQ i)
  refine ⟨heS, Units.ne_zero _, fun f hf => ?_⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have hcf : (c • ϖ : K) = ((c : K) * ((ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e d)) * (C.e i : K) := by
    rw [Subalgebra.smul_def]; conv_lhs => rw [hϖ]
    ring
  refine ⟨?_, 1, ?_⟩
  · rw [hcf]; exact Subalgebra.mul_mem _ (Subalgebra.mul_mem _ c.2 hw) heS
  · rw [pow_one]
    show (c • ϖ : K) ∈ (Submodule.span S {(C.e i : K)} : Set K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨_, Subalgebra.mul_mem _ c.2 hw⟩, by rw [hcf, Subalgebra.smul_def]; try rfl⟩

def PosRankOfUniformizerMonomialOnPosDimStratum (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Prop :=
  ∀ (B : Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame.UniformizerFrame kk) (φ : Desingularization.LogRegularModels.IdealSheaf kk B.K) (ξ : Subalgebra kk B.K) (r : ℕ), Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → 0 < r →
    ∀ C' : Desingularization.LogRegularModels.LogCoordinates ξ (Desingularization.LogRegularModels.spanIn ξ {B.ϖ}), Desingularization.LogRegularModels.IsUnitIn ξ (B.ϖ * (∏ i, (C'.e i : B.K))⁻¹) → 0 < C'.r

theorem multiplicityOneBelowStratum_of_posRankOfUniformizerMonomial (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p]
    (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PosRankOfUniformizerMonomialOnPosDimStratum kk) : Desingularization.SemistableReduction.LevelSubrings.MultiplicityOneBelowStratum kk := by
  classical
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hMonomialDivisorUnitMul := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial kk p 0 hE
  have hMonomialUnitExponentZero := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialUnitExponentZero kk p 0 hE
  have H := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.resolutionHypotheses_of_logRegularChartProperties kk p 0 hE
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI' := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  intro B φ N E I ξ r hG hI hiso hξ hr R hR hRξ hsnc
  obtain ⟨C', hQ', hu'⟩ := hG.ss ξ hξ.1 hξ.2.1
  have hPtξ : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint ξ := by obtain ⟨A, a, -, b, -⟩ := B.F.inv ξ hξ.1; exact ⟨A, a, b⟩
  have hϖ0 : B.ϖ ≠ 0 := left_ne_zero_of_mul hu'.2.1
  have hπ : B.piIdeal R = Desingularization.LogRegularModels.spanIn R {B.ϖ} := by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    show Desingularization.LogRegularModels.pullback B.F.X B.F.π R = _
    rw [B.hπ]; exact Desingularization.SemistableReduction.LevelSubrings.pullback_principalIdeal_of_dominates _ _ _ ⟨R₀, hR₀, hd⟩
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
    obtain ⟨⟨s, -, -, sch, seq⟩, -⟩ := (H.nv B.K B.j B.F B.F.X I B.F.var B.F.inv hI.1.1 hI.1.2.1).1
    have hR' := hR
    rw [seq] at hR'
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    exact ⟨A, sch A hA, hRA⟩
  have hϖR : B.ϖ ∈ R := by
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
    have h0 : B.F.π R₀ ⊆ R₀ := Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint.subset_of_mem_space hV hI' B B.F.idl hR₀
    have h1 : B.ϖ ∈ B.F.π R₀ := by rw [B.hπ]; exact Submodule.subset_span (Set.mem_singleton _)
    exact hd.1 (h0 h1)
  obtain ⟨C, hQ⟩ : ∃ C : Desingularization.LogRegularModels.LogCoordinates R (Desingularization.LogRegularModels.spanIn R {B.ϖ}), ∀ x, x ∈ C.Q ↔ ∀ i, 0 ≤ x i := by
    unfold Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hsnc; rw [hπ] at hsnc; exact hsnc
  have hm : B.ϖ ∈ Desingularization.LogRegularModels.monomials (fun _ => Desingularization.LogRegularModels.spanIn R {B.ϖ}) R := by
    refine ⟨hϖR, hϖ0, fun f hf => ⟨?_, 1, by rw [pow_one]; exact hf⟩⟩
    have hsub : (Desingularization.LogRegularModels.spanIn R {B.ϖ} : Set B.K) ⊆ R := by
      show ((Submodule.span R {B.ϖ} : Submodule R B.K) : Set B.K) ⊆ _
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact Subalgebra.mul_mem _ c.2 hϖR
    exact hsub hf
  obtain ⟨a, haQ, hau⟩ := hMonomialDivisorUnitMul B.K (fun _ => Desingularization.LogRegularModels.spanIn R {B.ϖ}) R hPt C B.ϖ hm
  have ha := (hQ a).1 haQ
  have hb : ∀ i, a i ≠ 0 → ∃ q ∈ C'.Q, Desingularization.LogRegularModels.IsUnitIn ξ ((C.e i : B.K) / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C'.e q) := fun i hi =>
    hMonomialDivisorUnitMul B.K (fun _ => Desingularization.LogRegularModels.spanIn ξ {B.ϖ}) ξ hPtξ C' _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.monomialBase_mem_monomials_of_exponent_ne_zero hRξ C hQ a ha hau i hi)
  let b : Fin C.r → Fin C'.r → ℤ := fun i => if h : a i ≠ 0 then (hb i h).choose else 0
  have hbn : ∀ i j, 0 ≤ b i j := fun i j => by
    by_cases h : a i ≠ 0
    · simp only [b, dif_pos h]; exact (hQ' _).1 (hb i h).choose_spec.1 j
    · simp only [b, dif_neg h]; simp
  have hauξ : Desingularization.LogRegularModels.IsUnitIn ξ (B.ϖ / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial C.e a) := ⟨hRξ hau.1, hau.2.1, hRξ hau.2.2⟩
  have hs := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnitIn_div_laurentMonomial_sum_smul C.e C'.e a ha b hauξ (fun i hi => by simp only [b, dif_pos hi]; exact (hb i hi).choose_spec.2)
  have hs1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_one_of_isUnitIn_div_laurentMonomial hMonomialUnitExponentZero hPtξ hϖ0 C' hu' _ hs
  have hpos := hP B φ ξ r hξ hr C' hu'
  set j0 : Fin C'.r := ⟨0, hpos⟩
  have hsum : (∑ i, ((a i).toNat : ℤ) * b i j0) = 1 := by
    have := congrFun hs1 j0
    simpa [Finset.sum_apply, nsmul_eq_mul] using this
  have hnn : ∀ i, 0 ≤ ((a i).toNat : ℤ) * b i j0 := fun i => mul_nonneg (by omega) (hbn i j0)
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, 0 < ((a i).toNat : ℤ) * b i j0 := by
    by_contra hcon
    push Not at hcon
    have : ∑ i, ((a i).toNat : ℤ) * b i j0 ≤ 0 := Finset.sum_nonpos fun i hi => hcon i hi
    omega
  have hle : ((a i).toNat : ℤ) * b i j0 ≤ ∑ i, ((a i).toNat : ℤ) * b i j0 :=
    Finset.single_le_sum (f := fun i => ((a i).toNat : ℤ) * b i j0) (fun i _ => hnn i) (Finset.mem_univ i)
  have h1 : ((a i).toNat : ℤ) * b i j0 = 1 := by omega
  have hai : ((a i).toNat : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by omega) h1
  refine ⟨C, fun i => (a i).toNat, i, hQ, by show (a i).toNat = 1; exact_mod_cast hai, ?_⟩
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_eq_prod_pow_toNat C.e a ha, ← div_eq_mul_inv]
  exact hau

theorem posRankOfUniformizerMonomial_of_perfectBaseField (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PosRankOfUniformizerMonomialOnPosDimStratum kk := by
  classical
  intro B φ ξ r hξ hr C' hu'
  by_contra h0
  have hr0 : C'.r = 0 := by omega
  obtain ⟨-, -, C'', hS, -, hCr⟩ := hξ
  haveI : IsEmpty (Fin C'.r) := by rw [hr0]; infer_instance
  have hϖu : Desingularization.LogRegularModels.IsUnitIn ξ B.ϖ := by simpa using hu'
  obtain ⟨a0, ha0Q, hgen, hrad⟩ := C''.bdry
  have hπξ : B.F.π ξ = Desingularization.LogRegularModels.spanIn ξ {B.ϖ} := by rw [B.hπ]; rfl
  have h1 : (1 : B.K) ∈ Desingularization.LogRegularModels.radical ξ (B.F.π ξ) := by
    refine ⟨ξ.one_mem, 1, ?_⟩
    rw [pow_one, hπξ]
    apply Submodule.subset_span
    show (1 : B.K) ∈ (Submodule.span ξ {B.ϖ} : Set B.K)
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨⟨B.ϖ⁻¹, hϖu.2.2⟩, by rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hϖu.2.1⟩
  rw [hrad] at h1
  obtain ⟨-, n, hn⟩ := h1
  rw [one_pow] at hn
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  have ha0 : a0 = 0 := by
    by_contra hne
    have hmem : ((∏ i, C''.e i ^ a0 i : B.Kˣ) : B.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := by
      rw [C''.maxl]; exact Submodule.subset_span (Or.inl ⟨a0, ha0Q, hne, rfl⟩)
    apply hmem.2
    refine ⟨hmem.1, Units.ne_zero _, ?_⟩
    have : ((∏ i, C''.e i ^ a0 i : B.Kˣ) : B.K)⁻¹ = c := by
      rw [Subalgebra.smul_def] at hc; exact (eq_inv_of_mul_eq_one_left hc).symm
    rw [this]; exact c.2
  have hr' : 0 < C''.r := by omega
  have hd : (Pi.single (⟨0, hr'⟩ : Fin C''.r) (1 : ℤ)) ∈ C''.Q := (hS _).2 fun j => by
    by_cases h : j = ⟨0, hr'⟩
    · rw [h]; simp
    · simp [h]
  obtain ⟨k, hk⟩ := hgen _ hd
  rw [ha0, smul_zero, zero_sub] at hk
  have := (hS _).1 hk ⟨0, hr'⟩
  simp at this

theorem multiplicityOneBelowStratum_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.LevelSubrings.MultiplicityOneBelowStratum kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.multiplicityOneBelowStratum_of_posRankOfUniformizerMonomial p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.posRankOfUniformizerMonomial_of_perfectBaseField kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
