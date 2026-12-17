import Desingularization.SemistableReduction.StableCharts.StableHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace CompatibleAutomorphisms
open Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

variable {Z : LaterGaussExtension Y} {g : Ω ≃ₐ[k] Ω}

theorem tuple_mem_adjoinTuple_fieldRange_embedding (i : Fin N) : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd X.e i, by simp⟩)

theorem translationVariables_mem_adjoinTuple_fieldRange (i : Fin X.e) : Y.c i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.natAdd N i, by simp⟩)

theorem apply_tuple_eq_of_isCompatibleAut (hg : IsCompatibleAut Z g) (i : Fin N) : g (a i) = a i := by
  rw [hg.2.1 _ (tuple_mem_adjoinTuple_fieldRange_embedding (Y := Y) i)]
  simpa using Y.Θp.apply_param (Fin.castAdd X.e i)

theorem apply_translationVariables_eq_of_isCompatibleAut (hg : IsCompatibleAut Z g) (i : Fin X.e) : g (Y.c i) = Y.c i := by
  rw [hg.2.1 _ (translationVariables_mem_adjoinTuple_fieldRange (Y := Y) i)]
  simpa using Y.Θp.apply_param (Fin.natAdd N i)

theorem apply_parameter_eq_of_isCompatibleAut (hg : IsCompatibleAut Z g) : g Y.u = Y.u := by
  have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : _ ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  have hQ : Y.u ∈ Y.Q.fieldRange := ⟨⟨Y.u, hu⟩, Y.Q_u _ rfl⟩
  rw [hg.2.1 _ ((le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) hQ)]
  exact Y.families_apply_generator_eq.2

theorem inUnitBallOf_refl (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) : InUnitBallOf Z.R₁.x π π := by
  refine ⟨fun f => by simp, fun i f hf => ?_⟩
  rw [sub_self, norm_zero, hπ.2 i f hf]
  exact norm_pos_iff.2 (Z.R₁.monomialCoordinates_ne_zero i)

theorem point_eq_of_liesOver (π : productChartRing Z.R₁ a →ₐ[k] Ω) (P P' : Point Z) (h : LiesOver Z π P) (h' : LiesOver Z π P') :
    P = P' := by
  have h2 : P.2 = P'.2 := funext fun i => by
    rw [← h.2 i ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩ rfl, ← h'.2 i ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩ rfl]
  have h1 : P.1 = P'.1 := by
    ext z
    have hall := mem_equalizerSubalgebra_of_eq_centerSubalgebra P.1 P'.1 rfl (S := X.C₁.R ⊔ Algebra.adjoin k (Set.range a))
      (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)) z z.2
    · obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra _ _).1 hall
      exact e
    · refine (mem_equalizerSubalgebra _ _).2 ⟨firstChart_le_productChartRing X hf, ?_⟩
      have h3 : f ∈ X.C₃.R := secondChart_le_thirdChart X (firstChart_le_secondChart X hf)
      rw [h.1.1 ⟨f, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ ⟨f, firstChart_le_productChartRing X hf⟩ ⟨_, chart_le_productChartRing Z (extendedEmbedding_mem_chart_localRing Z h3)⟩ hf rfl rfl,
        h'.1.1 ⟨f, mem_adjoinTuple_of_mem_thirdChart Z h3⟩ ⟨f, firstChart_le_productChartRing X hf⟩ ⟨_, chart_le_productChartRing Z (extendedEmbedding_mem_chart_localRing Z h3)⟩ hf rfl rfl]
    · rintro _ ⟨i, rfl⟩
      refine (mem_equalizerSubalgebra _ _).2 ⟨tuple_mem_productChartRing X.C₁ i, ?_⟩
      rw [h.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl,
        h'.1.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl]
  exact Prod.ext h1 h2

theorem exists_liesOver (hB : LargeField k Ω) [CompleteSpace Ω]
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) : ∃ P, LiesOver Z π P := by
  refine ⟨((secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π).comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart), fun i => π ⟨parameterAndGaussVariables Z i, variables_mem_productChartRing Z i⟩),
    ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩⟩
  · have h2 : (f : Ω) ∈ X.C₂.R := firstChart_le_secondChart X hf
    have hS : (f₀ : Ω) ∈ secondChartAdjoinParams X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (e0 ▸ h2)
    show secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨f₀, productChartRing_firstChart_le_secondChart f₀.2⟩ = π f₁
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS]
    have e2 : (⟨(f₀ : Ω), hS⟩ : secondChartAdjoinParams X) = ⟨(f : Ω), (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) h2⟩ :=
      Subtype.ext e0.symm
    rw [e2, secondChartAdjoinPoint_of_mem_localRing Z hGaussTupleAdjoin π _ h2]
    congr 1
    apply Subtype.ext
    rw [e1]
    show Z.Qb _ = Z.Qb f
    congr 1
  · have hS : (f₀ : Ω) ∈ secondChartAdjoinParams X := (le_sup_right (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a)))
      (e0 ▸ Algebra.subset_adjoin ⟨i, rfl⟩)
    show secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨f₀, productChartRing_firstChart_le_secondChart f₀.2⟩ = π f₁
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS]
    have e2 : (⟨(f₀ : Ω), hS⟩ : secondChartAdjoinParams X) = ⟨a i, e0 ▸ hS⟩ := Subtype.ext e0
    rw [e2, secondChartAdjoinPoint_apply_param Z hGaussTupleAdjoin π i]
    exact congrArg π (Subtype.ext e1.symm)
  · exact congrArg π (Subtype.ext hf)

theorem norm_sub_le_max (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

def IsRelativelyClose (z z' : Ω) : Prop := ‖z' - z‖ < ‖z‖

theorem norm_eq_of_isRelativelyClose {z z' : Ω} (h : IsRelativelyClose z z') : ‖z'‖ = ‖z‖ := by
  have e : z' = z + (z' - z) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h), max_eq_left h.le]

theorem isRelativelyClose_mul {z z' y y' : Ω} (h : IsRelativelyClose z z') (h' : IsRelativelyClose y y') : IsRelativelyClose (z * y) (z' * y') := by
  unfold IsRelativelyClose at *
  have e : z' * y' - z * y = z' * (y' - y) + (z' - z) * y := by ring
  rw [e, norm_mul]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, norm_eq_of_isRelativelyClose h]
    exact mul_lt_mul_of_pos_left h' (lt_of_le_of_lt (norm_nonneg _) h)
  · rw [norm_mul]
    exact mul_lt_mul_of_pos_right h (lt_of_le_of_lt (norm_nonneg _) h')

theorem isRelativelyClose_one : IsRelativelyClose (1 : Ω) 1 := by simp [IsRelativelyClose]

theorem isRelativelyClose_pow {z z' : Ω} (h : IsRelativelyClose z z') (n : ℕ) : IsRelativelyClose (z ^ n) (z' ^ n) := by
  induction n with
  | zero => simpa using isRelativelyClose_one
  | succ n ih => rw [pow_succ, pow_succ]; exact isRelativelyClose_mul ih h

theorem isRelativelyClose_prod {ι : Type*} (S : Finset ι) (z z' : ι → Ω) (h : ∀ i ∈ S, IsRelativelyClose (z i) (z' i)) :
    IsRelativelyClose (∏ i ∈ S, z i) (∏ i ∈ S, z' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isRelativelyClose_one
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact isRelativelyClose_mul (h i (Finset.mem_insert_self _ _)) (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

theorem isRelativelyClose_of_isRelativelyClose_mul {f f' v v' : Ω} (hf0 : f ≠ 0) (hv : IsRelativelyClose v v') (hfv : IsRelativelyClose (f * v) (f' * v')) : IsRelativelyClose f f' := by
  unfold IsRelativelyClose at *
  have hv0 : 0 < ‖v‖ := lt_of_le_of_lt (norm_nonneg _) hv
  have e : (f' - f) * v' = (f' * v' - f * v) - f * (v' - v) := by ring
  have h1 : ‖(f' - f) * v'‖ < ‖f‖ * ‖v‖ := by
    rw [e]
    refine lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt ?_ ?_)
    · rw [← norm_mul]; exact hfv
    · rw [norm_mul]; exact mul_lt_mul_of_pos_left hv (norm_pos_iff.2 hf0)
  rw [norm_mul, norm_eq_of_isRelativelyClose hv] at h1
  exact lt_of_mul_lt_mul_right h1 hv0.le

theorem isRelativelyClose_of_isMonomial_of_inUnitBallOf (π π' : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (hs : InUnitBallOf Z.R₁.x π π')
    (f : productChartRing Z.R₁ a) (hf : Z.R₁.IsMonomial (f : Ω)) : IsRelativelyClose (π f) (π' f) := by
  have hfn : ‖π f‖ = ‖(f : Ω)‖ := norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 f hf
  obtain ⟨e, heR, he1, α, hfe⟩ := hf
  have hx0 := Z.R₁.monomialCoordinates_ne_zero
  let Xb : Fin Z.R₁.r → productChartRing Z.R₁ a := fun i => ⟨Z.R₁.x i, chart_le_productChartRing Z (Z.R₁.x_mem i).1⟩
  let U : productChartRing Z.R₁ a := ∏ i, Xb i ^ (α i).toNat
  let V : productChartRing Z.R₁ a := ∏ i, Xb i ^ (-α i).toNat
  let E : productChartRing Z.R₁ a := ⟨e, chart_le_productChartRing Z heR⟩
  have he1' : ‖e‖ = 1 := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) he1; simpa [normValuation_apply] using this
  have hE : ‖π E‖ = 1 := by
    have := norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 E
      ⟨e, heR, he1, 0, by simp [E]⟩
    rw [this]; exact he1'
  have hrX : ∀ i, IsRelativelyClose (π (Xb i)) (π' (Xb i)) := fun i => by
    exact hs.2 i (Xb i) rfl
  have hrE : IsRelativelyClose (π E) (π' E) := by unfold IsRelativelyClose; rw [hE]; exact hs.1 E
  have hrU : IsRelativelyClose (π U) (π' U) := by
    simp only [U, map_prod, map_pow]
    exact isRelativelyClose_prod _ _ _ fun i _ => isRelativelyClose_pow (hrX i) _
  have hrV : IsRelativelyClose (π V) (π' V) := by
    simp only [V, map_prod, map_pow]
    exact isRelativelyClose_prod _ _ _ fun i _ => isRelativelyClose_pow (hrX i) _
  have key : f * V = E * U := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, U, V, E, Xb, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rw [hfe, ToricPointFractions.prod_zpow_eq_div _ hx0 α]
    rw [mul_assoc, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx0 i)
  have hEU := isRelativelyClose_mul hrE hrU
  rw [← map_mul, ← map_mul, ← key, map_mul, map_mul] at hEU
  have hf0 : π f ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfn
    have : (f : Ω) ≠ 0 := by
      rw [hfe]; exact mul_ne_zero (by intro h; rw [h, norm_zero] at he1'; exact zero_ne_one he1')
        (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i))
    exact this (norm_eq_zero.1 hfn.symm)
  exact isRelativelyClose_of_isRelativelyClose_mul hf0 hrV hEU

theorem norm_translate_sub_lt_one_of_inUnitBallOf (π π' : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (hs : InUnitBallOf Z.R₁.x π π')
    (P P' : Point Z) (hP : LiesOver Z π P) (hP' : LiesOver Z π' P') (c c' : Fin X.e → Ω) (hc : ∀ i, ‖c i * P.2 0‖ ≤ 1)
    (hcc : ∀ i, ‖(c - c') i‖₊ * Y.ru < 1) : ∀ i, ‖c' i * P'.2 0 - c i * P.2 0‖ < 1 := by
  intro i
  have hu := isRelativelyClose_of_isMonomial_of_inUnitBallOf π π' hπ hs ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ (isMonomial_variables Z 0)
  rw [hP.2 0 _ rfl, hP'.2 0 _ rfl] at hu
  have hun : ‖P.2 0‖ = ‖Y.u‖ := by
    rw [← hP.2 0 ⟨parameterAndGaussVariables Z 0, variables_mem_productChartRing Z 0⟩ rfl,
      norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ (isMonomial_variables Z 0)]
    simp [variables_zero]
  have e : c' i * P'.2 0 - c i * P.2 0 = (c' i - c i) * P'.2 0 + c i * (P'.2 0 - P.2 0) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, norm_eq_of_isRelativelyClose hu, hun, norm_sub_rev]
    have h1 := hcc i
    have h2 : ‖Y.u‖ = (Y.ru : ℝ) := by rw [← nnnorm_parameter Y]; rfl
    rw [h2]
    have : ((‖(c - c') i‖₊ * Y.ru : ℝ≥0) : ℝ) < 1 := by exact_mod_cast h1
    simpa using this
  · by_cases h0 : c i = 0
    · simp [h0]
    · rw [norm_mul]
      calc ‖c i‖ * ‖P'.2 0 - P.2 0‖ < ‖c i‖ * ‖P.2 0‖ := mul_lt_mul_of_pos_left hu (norm_pos_iff.2 h0)
        _ = ‖c i * P.2 0‖ := (norm_mul _ _).symm
        _ ≤ 1 := hc i

end
end CompatibleAutomorphisms
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
