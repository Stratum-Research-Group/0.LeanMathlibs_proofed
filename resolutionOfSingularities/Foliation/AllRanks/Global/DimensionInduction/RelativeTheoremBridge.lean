import Foliation.AllRanks.Global.DimensionInduction.Statement
import Foliation.AllRanks.Global.LocalGoodness.InvertiblePi

universe u

namespace Foliation.AllRanks.Global.DimensionInduction

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

section Gen

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem mem_nonUnits_iff_seminorm_eq_zero (w : SeminormPoint k L) (x : L) : x ∈ nonUnits w.R ↔ x ∈ w.R ∧ w.v x = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (w.supp x h1).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (w.supp x h1).1 h2⟩

end Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

section Chart

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem eq_inf_of_coe_eq_inter {D : UniformizationData k Ω E} (C : RationalChart D) (O : Subalgebra k E)
    (h : (O : Set E) = (C.S : Set E) ∩ (D.K : Set E)) : O = C.R ⊓ D.K.toSubalgebra := by
  ext x
  have hx : x ∈ (O : Set E) ↔ x ∈ (C.S : Set E) ∩ (D.K : Set E) := by rw [h]
  rw [Algebra.mem_inf]
  refine hx.trans ⟨fun ⟨h1, h2⟩ => ⟨(Algebra.mem_inf.1 h1).1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
  refine Algebra.mem_inf.2 ⟨h1, ?_⟩
  show x ∈ C.chartGaloisExtension
  exact IntermediateField.algebraMap_mem C.chartGaloisExtension (⟨x, h2⟩ : D.K)

theorem chartParameter_ne_zero {D : UniformizationData k Ω E} (C : RationalChart D) (hA : C.MonomialCondition) (i : Fin C.r) : ((C.monomialParam i : C.R) : E) ≠ 0 := by
  intro h
  have h0 : C.monomialParam i = 0 := Subtype.ext h
  exact hA.2.2.2.1 i (by rw [h0, map_zero])

theorem chartUnit_eq_root_mul_monomial {D : UniformizationData k Ω E} (C : RationalChart D) (hA : C.MonomialCondition) (i : Fin D.numBoundary) :
    ((C.boundaryParam i : C.R) : E) = D.n i * ∏ l, ((C.monomialParam l : C.R) : E) ^ (-(C.boundaryExponent i l)) := by
  rw [hA.2.2.2.2.2.2.2.2.2 i, RationalChart.laurentMonomial, mul_assoc, ← Finset.prod_mul_distrib]
  have : ∀ l, ((C.monomialParam l : C.R) : E) ^ (C.boundaryExponent i l) * ((C.monomialParam l : C.R) : E) ^ (-(C.boundaryExponent i l)) = 1 := by
    intro l
    rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (chartParameter_ne_zero C hA l))]
  simp only [this, Finset.prod_const_one, mul_one]

theorem exists_unit_monomial_of_isUnitMulMonomial {D : UniformizationData k Ω E} (C : RationalChart D) {z : E} (h : C.IsUnitMulMonomial z) :
    ∃ u ∈ C.R, u⁻¹ ∈ C.R ∧ ∃ e : Fin C.r → ℕ, z = u * ∏ l, ((C.monomialParam l : C.R) : E) ^ e l := by
  obtain ⟨w, hw, b, hz⟩ := h
  obtain ⟨w', hw'⟩ := hw.exists_right_inv
  have hinv : ((w : C.R) : E)⁻¹ = ((w' : C.R) : E) := by
    have h1 : ((w : C.R) : E) * ((w' : C.R) : E) = 1 := by
      rw [← MulMemClass.coe_mul, hw']; rfl
    exact inv_eq_of_mul_eq_one_right h1
  exact ⟨(w : E), w.2, by rw [hinv]; exact w'.2, b, hz⟩

end Chart

variable (K : IntermediateField k E)

theorem mem_toE_iff_exists {S : Subalgebra k K} {y : E} : y ∈ Statement.mapToExtension K S ↔ ∃ x ∈ S, ((x : K) : E) = y := by
  unfold Statement.mapToExtension
  exact Subalgebra.mem_map

noncomputable def valuationCentreIdeal (A : Subalgebra k K) (w : SeminormPoint k K) (hA : A ≤ w.R) : Ideal (Statement.mapToExtension K A) where
  carrier := {a | ∃ b ∈ nonUnits w.R, ((b : K) : E) = (a : E)}
  zero_mem' := ⟨0, ⟨w.R.zero_mem, fun h => h.2.1 rfl⟩, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx, hxa⟩ ⟨y, hy, hyb⟩
    have hvx := ((mem_nonUnits_iff_seminorm_eq_zero w x).1 hx).2
    have hvy := ((mem_nonUnits_iff_seminorm_eq_zero w y).1 hy).2
    refine ⟨x + y, (mem_nonUnits_iff_seminorm_eq_zero w _).2 ⟨add_mem hx.1 hy.1, le_antisymm ?_ (w.nonneg _)⟩, ?_⟩
    · have := w.add x hx.1 y hy.1
      rw [hvx, hvy, max_self] at this
      exact this
    · show ((x + y : K) : E) = ((a + b : Statement.mapToExtension K A) : E)
      rw [AddMemClass.coe_add, AddMemClass.coe_add, hxa, hyb]
  smul_mem' := by
    rintro c a ⟨x, hx, hxa⟩
    have hvx := ((mem_nonUnits_iff_seminorm_eq_zero w x).1 hx).2
    obtain ⟨c0, hc0A, hc0⟩ := (mem_toE_iff_exists K).1 c.2
    refine ⟨c0 * x, (mem_nonUnits_iff_seminorm_eq_zero w _).2 ⟨mul_mem (hA hc0A) hx.1, ?_⟩, ?_⟩
    · rw [w.mul _ (hA hc0A) _ hx.1, hvx, mul_zero]
    · show ((c0 * x : K) : E) = ((c * a : Statement.mapToExtension K A) : E)
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, hxa, hc0]

noncomputable def toECoeOrZero (A : Subalgebra k K) (g : K) : Statement.mapToExtension K A :=
  if h : g ∈ A then ⟨(g : E), (mem_toE_iff_exists K).2 ⟨g, h, rfl⟩⟩ else 0

theorem coe_toECoeOrZero {A : Subalgebra k K} {g : K} (h : g ∈ A) : ((toECoeOrZero K A g : Statement.mapToExtension K A) : E) = (g : E) := by
  simp [toECoeOrZero, h]

variable (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem relativeResolutionAtFrameOfGlobal : RelativeResolutionAtFrameOfGlobal K F X π := by
  intro hP6 hS
  obtain ⟨s₀, AX, rfl, hc, hsm⟩ := hS.exists_completeSmoothModel
  obtain ⟨nd, hnd⟩ := hS.trdeg
  intro W β hF w s G n m A fπ hAc hAW hcen hfπ hgen hvg Mon Sβ hMon hSβA hβ
  have hAle : A ≤ w.pt.R := by
    obtain ⟨c, ⟨p, -, rfl⟩, hcc⟩ := hcen
    exact le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) hcc.1
  have hw : w.pt ∈ (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).normalizedTubePoints := by
    rw [ofVariety_L_eq_analyticFrameSet]
    exact w.2
  have hMonE : ∀ a ∈ Mon.image (toECoeOrZero K A), a ∉ valuationCentreIdeal K A w.pt hAle := by
    intro a ha hap
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨b, hb, hbg⟩ := hap
    rw [coe_toECoeOrZero K (hMon g hg).1] at hbg
    have : b = g := Subtype.ext hbg
    exact hb.2 (this ▸ (hMon g hg).2)
  let S : EtaleSpreading.RelativeResolutionSituation K F AX π :=
    { model := W, β := β, isFrame := hF, valuationPoint := w.pt, valuationPoint_mem := hw, chartRing := A, isChart_chartRing := hAc, spec_chartRing_subset := hAW, exists_center_mem_spec := hcen,
      fπ := fπ, hfπ := hfπ, pull_eq_span_generator := hgen, numRoots := s, boundaryEquations := G, rootDegree := m, roots := n, isStronglyVeryGood_roots := hvg,
      centerIdeal := valuationCentreIdeal K A w.pt hAle, mem_centerIdeal_iff := fun _ => Iff.rfl, unitElements := Mon.image (toECoeOrZero K A), unitElements_not_mem := hMonE,
      vanishingElements := ∅, vanishingElements_mem := by simp, positiveValues := ∅, positiveValues_spec := by simp }
  obtain ⟨ups, n', hn', hups, Ω, _, _, _, ρ, -, -, W₁, Mon', Pos', Div', C, y₁, hOut⟩ :=
    hP6 AX hS hc hsm hS.involutive nd (Module.finrank K F) hnd rfl S
  obtain ⟨hBM, hMon', -, -, -, -, hRat, -, hy₁, hcent₁, hi, hG1K, ⟨fπ₁, -, hpull₁, hvg₁⟩, hβin, -⟩ := hOut
  have hCA := hRat.2.1

  have hpre : ∀ i, ∃ y ∈ w.pt.R, ((y : K) : E) = ups i ^ m := fun i => (mem_toE_iff_exists K).1 (hups i).1
  choose yU hyR hyE using hpre
  have hGn : ∀ i, n i ^ m = ((G i : K) : E) := hvg.1.1.2.2.1
  refine ⟨yU, n', fun i => ⟨⟨hyR i, ?_, ?_⟩, ?_⟩, W₁, y₁, C.R, C.r, C.chartRootOrder, fun l => ((C.monomialParam l : C.R) : E),
    fun i => ((C.boundaryParam i : C.R) : E), C.boundaryExponent, fun j => ⟨C.kummerRadicands j, hG1K j⟩, fπ₁, hBM, hy₁, hcent₁, hCA.2.1, ?_,
    fun l => (C.monomialParam l).2, fun i => (C.boundaryParam i).2, fun i => chartUnit_eq_root_mul_monomial C hCA i, fun j => rfl, hpull₁, hvg₁, ?_, ?_⟩
  ·
    intro h0
    apply (hups i).2.1
    rw [← hyE i, h0]
    rfl
  ·
    obtain ⟨z, hzR, hzE⟩ := (mem_toE_iff_exists K).1 (hups i).2.2
    have : z = (yU i)⁻¹ := by
      apply Subtype.ext
      rw [hzE, ← hyE i]
      simp
    exact this ▸ hzR
  ·
    show n' i ^ m = (((yU i * G i : K)) : E)
    rw [MulMemClass.coe_mul, hyE i, hn' i, mul_pow, ← hGn i]
  ·
    exact eq_inf_of_coe_eq_inter C (Statement.mapToExtension K y₁) hi
  ·
    intro b hb
    obtain ⟨c, hcA, hcc⟩ := hcen
    have hbβ : b ∈ β c := by
      rw [hβ c hcA]
      exact Submodule.subset_span (Finset.mem_coe.2 hb)
    obtain ⟨g, hg⟩ := hβin c (hAW hcA) hcc b hbβ
    exact ⟨g, g.2, hg⟩
  ·
    intro g hg
    have hu := hCA.2.2.2.2.2.2.2.1 (toECoeOrZero K A g) (hMon' (Finset.mem_image_of_mem _ hg))
    rw [coe_toECoeOrZero K (hMon g hg).1] at hu
    exact exists_unit_monomial_of_isUnitMulMonomial C hu

end Foliation.AllRanks.Global.DimensionInduction
