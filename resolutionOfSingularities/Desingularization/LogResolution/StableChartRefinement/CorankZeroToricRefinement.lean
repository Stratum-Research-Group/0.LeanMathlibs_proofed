import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartTheorem
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.ValuationCharts.LocalUniformizationDescent
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.FormalFlow
import Desingularization.LogResolution.HahnFieldEmbeddings.AdditivePointMap
import Desingularization.LogResolution.ValuationCharts.ChartProperties
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts
namespace StabilizingChartTheoremCorankZero
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem normValuation_apply (x : Ω) : normValuation Ω x = ‖x‖₊ := rfl

theorem isGaussTuple_fin_zero {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) (u : Fin 0 → Ω) (c : Fin 0 → ℝ≥0) :
    IsGaussTuple (normValuation Ω) Q u c := by
  refine ⟨fun i => i.elim0, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  have : MvPolynomial.eval₂ (Q : K →+* Ω) u p = Q (p.coeff 0) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i _ => exact i.elim0
  rw [this]

theorem centerLocalization_subset_centerRing {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {B : Subalgebra k Ω} (h : B ≤ C.R) :
    centerLocalization (normValuation Ω) B ⊆ (C.R : Set Ω) := by
  rintro f ⟨g, hg, h', hh', h1, rfl⟩
  rw [div_eq_mul_inv]
  exact C.R.mul_mem (h hg) (C.inv_mem (h hh') h1)

theorem corank_eq_numParamCoords [Desingularization.LogResolution.IsPerfectPrimeField k] {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κg) :
    corank κg K = C.c :=
  Desingularization.LogResolution.PushedBall.corank_eq_numParamCoords hG

theorem not_corankPos_of_numParamCoords_eq_zero [Desingularization.LogResolution.IsPerfectPrimeField k] {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κg) (h : C.c = 0) :
    ¬ CorankPos κg K := fun hp => by
  rw [corankPos_iff_numParamCoords_pos hG, h] at hp
  exact lt_irrefl 0 hp

theorem mem_centerRing_of_isAdaptedMonomial {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {x : Ω} (h : C.IsAdaptedMonomial x) (h1 : ‖x‖ ≤ 1) :
    x ∈ C.R :=
  h.2.1 (by rw [normValuation_apply]; exact_mod_cast h1)

theorem scaledCoeffsIntegral_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ f e, A'.coeff e f = A.coeff e f)
    {C : ValuationChart (normValuation Ω) L} {z : Ω} (hα : ScaledCoeffsIntegral A C z) : ScaledCoeffsIntegral A' C z :=
  ⟨fun f hf e => by rw [h]; exact hα.1 f hf e, fun i f hf e => by rw [h]; exact hα.2 i f hf e⟩

theorem existsScaledCoeffUnit_congr {L : IntermediateField k Ω} {A A' : FormalFlow L} (h : ∀ f e, A'.coeff e f = A.coeff e f)
    {C : ValuationChart (normValuation Ω) L} {z : Ω} (hβ : ExistsScaledCoeffUnit A C z) : ExistsScaledCoeffUnit A' C z := by
  obtain ⟨f, e, he, H⟩ := hβ
  exact ⟨f, e, he, by simpa only [h] using H⟩

theorem mem_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κg (normValuation Ω) K B) {x : Ω}
    (hx : x ∈ B) : x ∈ K :=
  (hB.2.2 x).2 ⟨x, hx, 1, B.one_mem, (div_one x).symm⟩

theorem subset_centerLocalization (B : Subalgebra k Ω) : (B : Set Ω) ⊆ centerLocalization (normValuation Ω) B :=
  fun x hx => ⟨x, hx, 1, B.one_mem, map_one _, (div_one x).symm⟩

theorem exists_ne_zero_mul_mem_of_isAffineModel {K : IntermediateField k Ω} {B : Subalgebra k Ω} (hB : IsAffineModel κg (normValuation Ω) K B) {x : Ω}
    (hx : x ∈ K) : ∃ c ∈ B, c ≠ 0 ∧ x * c ∈ B := by
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
  by_cases h0 : h = 0
  · exact ⟨1, B.one_mem, one_ne_zero, by rw [h0, div_zero, zero_mul]; exact B.zero_mem⟩
  · exact ⟨h, hh, h0, by rw [div_mul_cancel₀ g h0]; exact hg⟩

def normLeOneSubalgebra {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A) : Subalgebra k Ω where
  carrier := {x | normValuation Ω x ≤ 1}
  mul_mem' {a b} ha hb := by
    show normValuation Ω (a * b) ≤ 1
    rw [map_mul]; exact mul_le_one' ha hb
  add_mem' {a b} ha hb := ((normValuation Ω).map_add a b).trans (max_le ha hb)
  algebraMap_mem' c := hA.2.1 _ (A.algebraMap_mem c)

theorem isAffineModel_adjoin {K : IntermediateField k Ω} {A : Subalgebra k Ω} (hA : IsAffineModel κg (normValuation Ω) K A)
    (G : Finset Ω) (hG : ∀ x ∈ G, x ∈ K ∧ normValuation Ω x ≤ 1)
    (hAG : A ≤ Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω))) :
    IsAffineModel κg (normValuation Ω) K (Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω))) := by
  have hκ : ∀ x ∈ κg, x ∈ K ∧ normValuation Ω x ≤ 1 := fun x hx =>
    ⟨mem_of_isAffineModel hA (hA.1.1 x hx), hA.2.1 x (hA.1.1 x hx)⟩
  have hG' : ∀ x ∈ (κg : Set Ω) ∪ (G : Set Ω), x ∈ K ∧ normValuation Ω x ≤ 1 := by
    rintro x (hx | hx)
    · exact hκ x hx
    · exact hG x hx
  have hK : Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) ≤ K.toSubalgebra :=
    Algebra.adjoin_le fun x hx => (hG' x hx).1
  have hI : Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) ≤ normLeOneSubalgebra hA :=
    Algebra.adjoin_le fun x hx => (hG' x hx).2
  refine ⟨⟨fun x hx => Algebra.subset_adjoin (Or.inl hx), hA.1.2.1, G, rfl⟩, fun f hf => hI hf,
    fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    exact ⟨g, hAG hg, h, hAG hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (hK hg) (hK hh)

theorem hasMonomialDenominators_of_adjoin {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {B : Subalgebra k Ω}
    (G : Set Ω) (h : C.HasMonomialDenominators (Algebra.adjoin k G)) (hB : B ≤ C.R)
    (hg : ∀ x ∈ G, ∃ c ∈ B, C.IsMonomial c ∧ x * c ∈ B) : C.HasMonomialDenominators B := by
  obtain ⟨D, -, hD⟩ := ValuationChart.exists_subalgebra_hasMonomialDenIn C B
  refine ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn h hB fun g hg' => (hD g).1 ?_
  exact Algebra.adjoin_le (fun x hx => (hD x).2 (hg x hx)) hg'

theorem hasMonomialDenominators_of_centerLocalization_eq {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {B₀ B : Subalgebra k Ω}
    (h : C.HasMonomialDenominators B₀) (hc : centerLocalization (normValuation Ω) B₀ = centerLocalization (normValuation Ω) B) : C.HasMonomialDenominators B := by
  have hBR : B ≤ C.R := fun x hx => centerLocalization_subset_centerRing C h.1 (by rw [hc]; exact subset_centerLocalization B hx)
  refine ValuationChart.HasMonomialDenominators.of_hasMonomialDenIn h hBR fun g hg => ?_
  have hg' : g ∈ centerLocalization (normValuation Ω) B := by rw [← hc]; exact subset_centerLocalization B₀ hg
  obtain ⟨p, hp, q, hq, hq1, rfl⟩ := hg'
  exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (C := C) hp) (ValuationChart.HasMonomialDenIn.of_mem (C := C) hq)
    (C.isMonomial_of_valuation_eq_one (hBR hq) hq1)

theorem coeff_mem {L : IntermediateField k Ω} (A : FormalFlow L) (e : ℕ) (f : L) : A.coeff e f ∈ L := by
  unfold FormalFlow.coeff axisCoeff; exact SetLike.coe_mem _

theorem exists_witness_existsScaledCoeffUnit [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hBig : IsLargeHahnField k Ω) (hAx : FormalFlowRadiusProperties k Ω)
    (hUnitScaledCoeffWitness : ExistsScaledCoeffUnitOfMonomialWitness k Ω) {L : IntermediateField k Ω} (A : FormalFlow L) (hAG : A.IsAffineOver κg) (hSm : IsSmall L) (z : Ω)
    (hz : ‖z‖₊ = A.radius) (hzL : z ∈ L)
    (hLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) L) (hnp : ¬ CorankPos κg L) :
    ∃ W : Finset Ω, (∀ x ∈ W, x ∈ L ∧ x ≠ 0) ∧
      ∀ C : ValuationChart (normValuation Ω) L, (∀ x ∈ W, C.IsMonomial x) → ScaledCoeffsIntegral A C z → ‖z‖₊ < A.cap → ExistsScaledCoeffUnit A C z := by
  classical
  by_cases hlt : A.radius < A.cap
  · rcases (hAx κg hBig L A hAG hSm).2.2.2.2.1 hLocalMonomialization hnp with ⟨f, e, he, hf0, heq⟩ | heq
    · have hn : ‖z ^ e * A.coeff e f‖₊ = ‖(f : Ω)‖₊ := by
        rw [nnnorm_mul, nnnorm_pow, hz, mul_comm]; exact heq
      refine ⟨{(f : Ω), z ^ e * A.coeff e f}, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ⟨f.2, hf0⟩
        · refine ⟨mul_mem (pow_mem hzL e) (coeff_mem A e f), fun h0 => hf0 ?_⟩
          rw [h0, nnnorm_zero] at hn
          exact nnnorm_eq_zero.mp hn.symm
      · intro C hm hα _
        have hr : ‖z ^ e * A.coeff e f‖ = ‖(f : Ω)‖ := by
          have := congrArg NNReal.toReal hn
          simpa only [coe_nnnorm] using this
        exact hUnitScaledCoeffWitness L A C z hα f e he (hm _ (by simp)) (hm _ (by simp)) hr
    · exact absurd heq (ne_of_lt hlt)
  · refine ⟨∅, by simp, fun C _ _ h => ?_⟩
    rw [hz] at h; exact absurd h hlt

theorem exists_chart_family_of_eq_adjoinTuple [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hBig : IsLargeHahnField k Ω)
    (hAx : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsIntegralOfStable k Ω) (hUnitScaledCoeffWitness : ExistsScaledCoeffUnitOfMonomialWitness k Ω) (hExistsStableToricRefinement : ExistsStableRefinementOfCorankZero k Ω (normValuation Ω))
    (hStabilityCriteriaHold : StabilityProperties k Ω) (hToric : ToricRefinement k Ω (normValuation Ω))
    {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (hgauss : IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1)
    (hLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T)) (hcor : corank κg (adjoinTuple K₀ T) = 0)
    (hV : IsValuedFunctionFieldOverGround κg (adjoinTuple K₀ T)) (hFull : IsFull (normValuation Ω) (adjoinTuple K₀ T))
    (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A) (Ψ : Finset Ω)
    (hΨ : ∀ ψ ∈ Ψ, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0)
    (L' : IntermediateField k Ω) (h : adjoinTuple K₀ T ≤ L') (e : L' = adjoinTuple K₀ T) (Z : Set Ω) :
    ∃ (C : ValuationChart (normValuation Ω) L') (FF' : Fin n → AutomorphismFamily κg L' a), C.HasMonomialDenominators A ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧
      (∀ l (B : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = centerLocalization (normValuation Ω) B →
        C.HasMonomialDenominators B) ∧
      (∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧ IsStableAt κg C a (FF' t).g) ∧
      ∀ l, ∀ A' : FormalFlow L', (St.Ax l).IsExtensionTo h Z A' →
        ScaledCoeffsIntegral A' C (T (St.var l)) ∧
          (‖T (St.var l)‖₊ < (St.Ax l).cap → ExistsScaledCoeffUnit A' C (T (St.var l))) := by
  subst e
  classical
  have hTL : ∀ i, T i ∈ adjoinTuple K₀ T := fun i =>
    (le_sup_right : adjoin k (Set.range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i, rfl⟩)
  have hSm : IsSmall (adjoinTuple K₀ T) := hV.1.2
  obtain ⟨C', hC'G, -, -⟩ := hLocalMonomialization A hA ∅ (by simp)
  have hnp := not_corankPos_of_numParamCoords_eq_zero hC'G ((corank_eq_numParamCoords hC'G).symm.trans hcor)
  choose W hW using fun l => exists_witness_existsScaledCoeffUnit hBig hAx hUnitScaledCoeffWitness (St.Ax l) (St.axG l) hSm (T (St.var l)) (St.var_norm l) (hTL _)
    hLocalMonomialization hnp
  choose B hB hSgB using fun l => St.axG l
  choose sB hsB using fun l => (hB l).1.2.2
  obtain ⟨sA, hsA⟩ := hA.1.2.2
  set G : Finset Ω := sA ∪ Finset.univ.biUnion sB with hGdef
  have hAG : A ≤ Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) := by
    rw [hsA]
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ fun x hx =>
      Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hx)))
  have hBLeAdjoin : ∀ l, B l ≤ Algebra.adjoin k ((κg : Set Ω) ∪ (G : Set Ω)) := fun l => by
    rw [hsB l]
    exact Algebra.adjoin_mono (Set.union_subset_union_right _ fun x hx => Finset.mem_coe.2
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_coe.1 hx⟩)))
  have hGK : ∀ x ∈ G, x ∈ adjoinTuple K₀ T ∧ normValuation Ω x ≤ 1 := by
    intro x hx
    rw [hGdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx | ⟨l, -, hx⟩
    · have h' : x ∈ A := hsA ▸ Algebra.subset_adjoin (Or.inr hx)
      exact ⟨mem_of_isAffineModel hA h', hA.2.1 x h'⟩
    · have h' : x ∈ B l := (hsB l) ▸ Algebra.subset_adjoin (Or.inr hx)
      exact ⟨mem_of_isAffineModel (hB l) h', (hB l).2.1 x h'⟩
  have hA' := isAffineModel_adjoin hA G hGK hAG
  choose cA hcA using fun x : G => exists_ne_zero_mul_mem_of_isAffineModel hA (hGK x.1 x.2).1
  choose cB hcB using fun (l : Fin St.m) (x : G) => exists_ne_zero_mul_mem_of_isAffineModel (hB l) (hGK x.1 x.2).1
  set P : Finset Ω := Finset.univ.biUnion (fun l => W l ∪ {T (St.var l)} ∪ Finset.univ.image (cB l)) ∪
    Finset.univ.image cA with hPdef
  have hPK : ∀ x ∈ P, x ∈ adjoinTuple K₀ T := by
    intro x hx
    rw [hPdef, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with ⟨l, -, hl⟩ | hx
    · rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hl
      rcases hl with (hl | rfl) | ⟨y, -, rfl⟩
      · exact ((hW l).1 x hl).1
      · exact hTL _
      · exact mem_of_isAffineModel (hB l) (hcB l y).1
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      exact mem_of_isAffineModel hA (hcA y).1
  have memW : ∀ l, ∀ x ∈ W l, x ∈ P := fun l x hx => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_left _ hx)⟩)
  have memT : ∀ l, T (St.var l) ∈ P := fun l => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))⟩)
  have memB : ∀ l x, cB l x ∈ P := fun l x => by
    rw [hPdef]
    exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have memA : ∀ x, cA x ∈ P := fun x => by
    rw [hPdef]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  set Ψ₀ : Finset Ω := (Ψ ∪ P).filter (· ≠ 0) with hΨ₀def
  have hΨ₀ : ∀ ψ ∈ Ψ₀, ψ ∈ adjoinTuple K₀ T ∧ ψ ≠ 0 := by
    intro ψ hψ
    rw [hΨ₀def, Finset.mem_filter, Finset.mem_union] at hψ
    rcases hψ with ⟨hψ | hψ, h0⟩
    · exact hΨ ψ hψ
    · exact ⟨hPK ψ hψ, h0⟩
  have memΨ : ∀ ψ ∈ Ψ, ψ ∈ Ψ₀ := fun ψ hψ => by
    rw [hΨ₀def, Finset.mem_filter]; exact ⟨Finset.mem_union_left _ hψ, (hΨ ψ hψ).2⟩
  have memP : ∀ x ∈ P, x ≠ 0 → x ∈ Ψ₀ := fun x hx h0 => by
    rw [hΨ₀def, Finset.mem_filter]; exact ⟨Finset.mem_union_right _ hx, h0⟩
  obtain ⟨C₀, hG₀, hD₀, hS₀⟩ := hLocalMonomialization _ hA' Ψ₀ hΨ₀
  have hDA : C₀.HasMonomialDenominators A := hasMonomialDenominators_of_adjoin _ hD₀ (hAG.trans hD₀.1) fun x hx => by
    rcases hx with hx | hx
    · exact ⟨1, A.one_mem, C₀.isMonomial_one, by rw [mul_one]; exact hA.1.1 x hx⟩
    · exact ⟨cA ⟨x, hx⟩, (hcA ⟨x, hx⟩).1, (hS₀ _ (memP _ (memA ⟨x, hx⟩) (hcA ⟨x, hx⟩).2.1)).1, (hcA ⟨x, hx⟩).2.2⟩
  have hDB : ∀ l, C₀.HasMonomialDenominators (B l) := fun l => hasMonomialDenominators_of_adjoin _ hD₀ ((hBLeAdjoin l).trans hD₀.1) fun x hx => by
    rcases hx with hx | hx
    · exact ⟨1, (B l).one_mem, C₀.isMonomial_one, by rw [mul_one]; exact (hB l).1.1 x hx⟩
    · exact ⟨cB l ⟨x, hx⟩, (hcB l ⟨x, hx⟩).1, (hS₀ _ (memP _ (memB l ⟨x, hx⟩) (hcB l ⟨x, hx⟩).2.1)).1,
        (hcB l ⟨x, hx⟩).2.2⟩
  have hc0 : C₀.c = 0 := (corank_eq_numParamCoords hG₀).symm.trans hcor
  have hw : ∀ t z, normValuation Ω ((St.family t).g z) = normValuation Ω z := fun t z => by
    rw [normValuation_apply, normValuation_apply]; exact NNReal.eq ((St.family t).iso z)
  obtain ⟨C₁, hT₁, hst₁⟩ := hExistsStableToricRefinement κg (adjoinTuple K₀ T) C₀ hG₀ hV.2 N a n (fun t => (St.family t).g) hc0 hgauss
    (fun t => ⟨hw t, (St.family t).apply_param_eq, (St.family t).linked, (St.family t).hens_eq⟩)
  obtain ⟨C₂, hLE, hSees, -, hx, hxy, hW', hR⟩ :=
    hToric (adjoinTuple K₀ T) C₁ Ψ (fun ψ hψ => hT₁.1.isMonomial (hS₀ ψ (memΨ ψ hψ)).1)
  have hT₂ : IsToricRefinement C₁ C₂ := ⟨hLE, hx, hxy, hW', hR⟩
  have hLE02 : C₀.IsDominatedBy C₂ := hT₁.1.trans hLE
  have hG₁ : C₁.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₀ hT₁.1
  have hG₂ : C₂.IsCenterOfFiniteType κg := isCenterOfFiniteType_of_isDominatedBy hG₀ hLE02
  have hDB2 : ∀ l, C₂.HasMonomialDenominators (B l) := fun l => (hDB l).of_isDominatedBy hLE02
  have hstab : ∀ t, IsStableAt κg C₂ a (St.family t).g := fun t => by
    have H := fun C (hC : ValuationChart.IsCenterOfFiniteType C κg) => hStabilityCriteriaHold κg (adjoinTuple K₀ T) C hC N a (St.family t).g hgauss (St.family t).iso
      (St.family t).apply_param_eq (St.family t).linked
    exact (H C₂ hG₂).1.mp ((H C₁ hG₁).2.1 C₂ hT₂ ((H C₁ hG₁).1.mpr (hst₁ t)))
  refine ⟨C₂, St.family, hDA.of_isDominatedBy hLE02, hSees,
    fun l B' _ hSg' => hasMonomialDenominators_of_centerLocalization_eq (hDB2 l) ((hSgB l).symm.trans hSg'),
    fun t => ⟨fun _ _ => rfl, hstab t⟩, fun l A' hA' => ?_⟩
  have hco : ∀ (f : adjoinTuple K₀ T) e, A'.coeff e f = (St.Ax l).coeff e f := fun f e => hA'.2.1 f e
  have hth1 : ‖T (St.var l)‖₊ < 1 :=
    (St.var_norm l).trans_lt (lt_of_le_of_lt (min_le_left _ _) (St.Ax l).cap_lt)
  have hz1 : ‖T (St.var l)‖ < 1 := by exact_mod_cast hth1
  have hz : T (St.var l) ∈ C₂.R := by
    by_cases h0 : T (St.var l) = 0
    · rw [h0]; exact C₂.R.zero_mem
    · exact hLE02.centerRing_le (mem_centerRing_of_isAdaptedMonomial (hS₀ _ (memP _ (memT l) h0)) hz1.le)
  have hSg : ((St.Ax l).Sg : Set Ω) ⊆ C₂.R := by rw [hSgB l]; exact centerLocalization_subset_centerRing C₂ (hDB2 l).1
  have hFix : (St.Ax l).NormNonincreasingOnDisc ‖T (St.var l)‖₊ := by rw [St.var_norm l]; exact (hAx κg hBig _ _ (St.axG l) hSm).1
  have hα : ScaledCoeffsIntegral (St.Ax l) C₂ (T (St.var l)) :=
    hSA κg hBig (adjoinTuple K₀ T) N a (St.Ax l) (T (St.var l)) (St.par l) (St.family (St.fam l)) C₂ hFull hgauss
      (St.isAx l) hFix (hstab _) ⟨B l, hB l, by rw [hSgB l]; exact subset_centerLocalization _, hDB2 l⟩ hSg hz hz1
  exact ⟨scaledCoeffsIntegral_congr hco hα, fun hlt => existsScaledCoeffUnit_congr hco
    ((hW l).2 C₂ (fun x hx => hLE02.isMonomial
      (hS₀ x (memP _ (memW l x hx) ((hW l).1 x hx).2)).1) hα hlt)⟩

end StabilizingChartTheoremCorankZero

variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

open Desingularization.LogResolution.PushedBall.StabilizingChartTheoremCorankZero in
theorem stabilizingChartTheoremCorankZero_of_toricRefinement (hAx : FormalFlowRadiusProperties k Ω) (hSA : ScaledCoeffsIntegralOfStable k Ω) (hUnitScaledCoeffWitness : ExistsScaledCoeffUnitOfMonomialWitness k Ω)
    (hExistsStableToricRefinement : ExistsStableRefinementOfCorankZero k Ω (normValuation Ω)) (hStabilityCriteriaHold : StabilityProperties k Ω) (hTor : TorusInvariantIsGaussExtension k Ω)
    (hToric : ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω], IsLargeHahnField k Ω → ToricRefinement k Ω (normValuation Ω)) : StabilizingChartTheoremCorankZero k Ω := by
  intro κg p _ _ _ _ _ hBig K₀ j T hfin hind hall hV hfull hcor N a _ hgauss n St M _ _ g hg A hA Ψ hΨ
  have hκ : ∀ c ∈ κg, c ∈ K₀ := fun c hc =>
    mem_of_isAffineModel hfin.1.choose_spec (hfin.1.choose_spec.1.1 c hc)
  have hgm : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround κg K₀.val = κg := by
    ext x
    simp only [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.movedGround, Subfield.mem_map, Subfield.mem_comap]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hx; exact ⟨⟨x, hκ x hx⟩, hx, rfl⟩
  have hGT := (hTor κg K₀ j T N a hfin hind hgauss fun i => (St.tori i).elim fun t ht => ⟨St.family t, ht⟩).1
  have hF0 : IsFull (normValuation Ω) K₀ :=
    (isFull_iff_isFull_adjoinTuple hfin.1 (fun i => pos_iff_ne_zero.2 (by simpa using hind.ne_zero i)) hGT).2 hfull
  have hK₀ : HasLocalMonomialization κg (normValuation Ω) K₀ := by
    have := hall K₀.val (by rw [IntermediateField.fieldRange_val]; exact hF0)
    rwa [IntermediateField.fieldRange_val, hgm] at this
  have hLocalMonomialization : HasLocalMonomialization κg (normValuation Ω) (adjoinTuple K₀ T) :=
    (hTor κg K₀ j T N a hfin hind hgauss fun i => (St.tori i).elim fun t ht => ⟨St.family t, ht⟩).2 hK₀
  have hth : ∀ l, 0 < (St.Ax l).radius := fun l => (hAx κg hBig _ (St.Ax l) (St.axG l) hV.1.2).2.1 hfull hLocalMonomialization
  have hE : adjoinTuple (adjoinTuple K₀ T) (![] : Fin 0 → Ω) = adjoinTuple K₀ T := by
    simp only [adjoinTuple, Set.range_eq_empty, IntermediateField.adjoin_empty, sup_bot_eq]
  obtain ⟨C, FF', hD, hS, hB', hF, hR⟩ := exists_chart_family_of_eq_adjoinTuple hBig hAx hSA hUnitScaledCoeffWitness hExistsStableToricRefinement hStabilityCriteriaHold (hToric hBig) St hgauss hLocalMonomialization hcor hV hfull A hA Ψ hΨ
    (adjoinTuple (adjoinTuple K₀ T) (![] : Fin 0 → Ω)) le_sup_left hE (Set.range (![] : Fin 0 → Ω))
  refine ⟨0, ![], ![], fun l => Fin.castAdd 0 (St.var l), C, FF', fun i => i.elim0, isGaussTuple_fin_zero _ _ _,
    ?_, hS, fun i => i.elim0, fun l B hB hSg => ?_, fun t => ⟨(hF t).1, fun i => i.elim0, (hF t).2⟩,
    fun _ i => i.elim0, fun l => ?_⟩
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hD
  · simpa only [Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq] using hB' l B hB hSg
  · rw [Fin.append_left, St.var_norm l]
    exact ⟨min_le_left _ _, lt_mul_of_one_lt_right (hth l) hg, fun _ => rfl,
      Or.inl ⟨_, St.var_mem l, rfl⟩, fun A' hA' => by rw [← St.var_norm l]; exact hR l A' hA'⟩

end Desingularization.LogResolution.PushedBall
