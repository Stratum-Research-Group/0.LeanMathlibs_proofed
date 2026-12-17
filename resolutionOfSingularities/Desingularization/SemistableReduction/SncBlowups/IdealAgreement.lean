import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSpanAndRadical
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.le_of_mem_spec h

theorem spanIn_spanIn_of_le {A B : Subalgebra k K} (h : A ≤ B) (T : Set K) : Desingularization.LogRegularModels.spanIn B (Desingularization.LogRegularModels.spanIn A T) = Desingularization.LogRegularModels.spanIn B T :=
  Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_spanIn_of_le h T

def logCoordCongrRadical {R : Subalgebra k K} {π₁ π₂ : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R π₁) (h : Desingularization.LogRegularModels.radical R π₁ = Desingularization.LogRegularModels.radical R π₂) : Desingularization.LogRegularModels.LogCoordinates R π₂ :=
  { C with bdry := by obtain ⟨a₀, h1, h2, h3⟩ := C.bdry; exact ⟨a₀, h1, h2, h.symm.trans h3⟩ }

theorem isRegularWithNormalCrossings_of_radical_eq {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R (π' R)) (hs : Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) :
    Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  obtain ⟨C, hC⟩ := hs
  exact ⟨logCoordCongrRadical C h, hC⟩

theorem exceptionalCut_congr {π π' : Desingularization.LogRegularModels.IdealSheaf k K} {ξ R : Subalgebra k K} {r : ℕ} {E E' : Fin r → Desingularization.LogRegularModels.IdealSheaf k K} {c : ℕ}
    (h : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R (π' R)) (hE : ∀ i, E i R = E' i R) (hc : CutWithBoundaryIdeals π ξ R E c) : CutWithBoundaryIdeals π' ξ R E' c := by
  obtain ⟨C, b, hr, hs, hcl, hEi⟩ := hc
  exact ⟨logCoordCongrRadical C h, b, hr, hs, hcl, fun i => (hE i).symm.trans (hEi i)⟩

theorem radical_spanIn (R : Subalgebra k K) (T : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T) = Desingularization.LogRegularModels.radical R T := Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.rad_spanIn R T

theorem isUnitIn_one (R : Subalgebra k K) : Desingularization.LogRegularModels.IsUnitIn R (1 : K) := ⟨one_mem _, one_ne_zero, by simp⟩

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_isUnitIn_mul {R : Subalgebra k K} {b c : K} (hb : b ∈ R) (hc : c ∈ R) (h : Desingularization.LogRegularModels.IsUnitIn R (b * c)) : Desingularization.LogRegularModels.IsUnitIn R b := by
  have hb0 : b ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  have hc0 : c ≠ 0 := fun h0 => h.2.1 (by simp [h0])
  refine ⟨hb, hb0, ?_⟩
  have e : b⁻¹ = c * (b * c)⁻¹ := by field_simp
  rw [e]
  exact mul_mem hc h.2.2

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, Desingularization.LogRegularModels.IsUnitIn R (f i)) :
    Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitIn_one R
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitIn_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isUnitIn_of_isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ∈ R)
    (h : Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, f i)) {i : ι} (hi : i ∈ s) : Desingularization.LogRegularModels.IsUnitIn R (f i) := by
  classical
  rw [← Finset.mul_prod_erase s f hi] at h
  exact isUnitIn_of_isUnitIn_mul (hf i hi) (prod_mem fun j hj => hf j (Finset.mem_of_mem_erase hj)) h

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  have : IsIntegral A (algebraMap A K ⟨x, hx⟩) := isIntegral_algebraMap
  exact Algebra.subset_adjoin this

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {g : K} (h : Desingularization.LogRegularModels.IsUnitIn R g) : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R {g} := by
  have : (1 : K) = (⟨g⁻¹, h.2.2⟩ : R) • g := by
    show (1 : K) = g⁻¹ * g
    rw [inv_mul_cancel₀ h.2.1]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem isUnitIn_of_one_mem_spanIn {R : Subalgebra k K} {g : K} (hg : g ∈ R) (h : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R {g}) : Desingularization.LogRegularModels.IsUnitIn R g := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 h
  have ht' : (t : K) * g = 1 := ht
  have hg0 : g ≠ 0 := fun h0 => by rw [h0, mul_zero] at ht'; exact zero_ne_one ht'
  refine ⟨hg, hg0, ?_⟩
  have : (t : K) = g⁻¹ := eq_inv_of_mul_eq_one_left ht'
  rw [← this]
  exact t.2

theorem eq_zero_of_mem_spanIn_zero {R : Subalgebra k K} {f : K} (h : f ∈ Desingularization.LogRegularModels.spanIn R {(0 : K)}) : f = 0 := by
  unfold Desingularization.LogRegularModels.spanIn at h
  rw [Submodule.span_singleton_eq_bot.2 rfl] at h
  exact h

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_eq_spanIn (I J : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) : mulIdeal I J R = Desingularization.LogRegularModels.spanIn R (I R * J R) := by
  unfold mulIdeal; congr 1; ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor <;> rintro ⟨a, ha, b, hb, e⟩ <;> exact ⟨a, ha, b, hb, e.symm⟩

theorem powIdeal_eq_spanIn (I : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (R : Subalgebra k K) : powIdeal I n R = Desingularization.LogRegularModels.spanIn R (I R ^ n) := by
  unfold powIdeal Desingularization.LogRegularModels.spanIn; rw [Submodule.span_pow]

def IsGeneratedOnChart (A : Subalgebra k K) (V V₀ : Desingularization.LogRegularModels.IdealSheaf k K) : Prop := V₀ A ⊆ A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, V R = Desingularization.LogRegularModels.spanIn R (V₀ A)

theorem agreesOn_of_isGeneratedOn {A : Subalgebra k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {S : Set K} (h : IsGeneratedOn A J S) : IsGeneratedOnChart A J (fun _ => S) := h

theorem isGeneratedOn_of_agreesOn {A : Subalgebra k K} {V V₀ : Desingularization.LogRegularModels.IdealSheaf k K} (h : IsGeneratedOnChart A V V₀) : IsGeneratedOn A V (V₀ A) := h

theorem agreesOn_mulIdeal {A : Subalgebra k K} {I I₀ J J₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hI : IsGeneratedOnChart A I I₀) (hJ : IsGeneratedOnChart A J J₀) :
    IsGeneratedOnChart A (mulIdeal I J) (mulIdeal I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [mulIdeal_eq_spanIn]; exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mul_subset_of_subset hI.1 hJ.1)
  · rw [Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.mulIdeal_eq_spanIn_mul (hI.2 R hR) (hJ.2 R hR), mulIdeal_eq_spanIn, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem agreesOn_addIdeal {A : Subalgebra k K} {I I₀ J J₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hI : IsGeneratedOnChart A I I₀) (hJ : IsGeneratedOnChart A J J₀) :
    IsGeneratedOnChart A (addIdeal I J) (addIdeal I₀ J₀) := by
  refine ⟨?_, fun R hR => ?_⟩
  · exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset (Set.union_subset hI.1 hJ.1)
  · rw [Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.addIdeal_eq_spanIn_union (hI.2 R hR) (hJ.2 R hR)]
    show _ = Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn A _)
    rw [spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem agreesOn_powIdeal {A : Subalgebra k K} {I I₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hI : IsGeneratedOnChart A I I₀) (n : ℕ) :
    IsGeneratedOnChart A (powIdeal I n) (powIdeal I₀ n) := by
  refine ⟨?_, fun R hR => ?_⟩
  · rw [powIdeal_eq_spanIn]; exact Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_subset_of_subset (Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.pow_subset_of_subset hI.1 n)
  · rw [Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.powIdeal_eq_spanIn_pow (hI.2 R hR), powIdeal_eq_spanIn, spanIn_spanIn_of_le (le_of_mem_spec hR)]

theorem agreesOn_starIdeal {A : Subalgebra k K} {J J₀ E E₀ I I₀ : Desingularization.LogRegularModels.IdealSheaf k K} (hJ : IsGeneratedOnChart A J J₀) (hE : IsGeneratedOnChart A E E₀)
    (hI : IsGeneratedOnChart A I I₀) (e b : ℕ) : IsGeneratedOnChart A (weightedBlowupIdeal J E I e b) (weightedBlowupIdeal J₀ E₀ I₀ e b) :=
  agreesOn_mulIdeal hJ (agreesOn_addIdeal hE (agreesOn_addIdeal (agreesOn_mulIdeal (agreesOn_powIdeal hJ e) hI) (agreesOn_powIdeal hJ (e + b))))

theorem mem_radical_of_forall_mem_spec (hB : SubalgebraSpectrumProperties k) {A : Subalgebra k K} {T : Set K} (hT : T ⊆ A) {x : K}
    (h : ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R T)) : x ∈ Desingularization.LogRegularModels.radical A T := by
  have h' : ∀ R ∈ Desingularization.LogRegularModels.spec A, x ∈ Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.radical A T) := fun R hR => by
    rw [← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.rad_spanIn_eq_of_mem_spec hB hR hT]; exact h R hR
  rw [← Desingularization.SemistableReduction.BirationalAlgebra.ChartGradings.spanIn_rad hT]
  exact hB.span_local.2 h'

theorem mem_integralClosure_of_forall_mem_spec (hB : SubalgebraSpectrumProperties k) (hI : IntegralClosureProperties k) {A : Subalgebra k K} {X : Set K} {w : K}
    (h : ∀ R ∈ Desingularization.LogRegularModels.spec A, w ∈ Desingularization.LogRegularModels.integralClosureIdeal R X) : w ∈ Desingularization.LogRegularModels.integralClosureIdeal A X := by
  refine hI.val.2 fun V hV hAV => ?_
  obtain ⟨R, ⟨hR, hdom⟩, -⟩ := hB.centre (hB.val hV).1 hAV
  exact hI.val.1 (h R hR) V hV hdom.1

theorem mem_integralClosure_of_le (hI : IntegralClosureProperties k) {A R : Subalgebra k K} (hAR : A ≤ R) {X : Set K} {w : K} (h : w ∈ Desingularization.LogRegularModels.integralClosureIdeal A X) :
    w ∈ Desingularization.LogRegularModels.integralClosureIdeal R X :=
  hI.val.2 fun V hV hRV => hI.val.1 h V hV (hAR.trans hRV)

theorem mem_spanIn_singleton_mul_iff {V : Subalgebra k K} {X : Set K} {u w : K} (hu : u ≠ 0) :
    w ∈ Desingularization.LogRegularModels.spanIn V ({u} * X) ↔ w / u ∈ Desingularization.LogRegularModels.spanIn V X := by
  have e : ({u} * X : Set K) = (LinearMap.mulLeft V u) '' X := by
    rw [Set.singleton_mul]; rfl
  unfold Desingularization.LogRegularModels.spanIn
  rw [e, Submodule.span_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : (LinearMap.mulLeft V u) y / u = y := by
      rw [LinearMap.mulLeft_apply]; field_simp
    rw [this]
    exact hy
  · intro hw
    refine ⟨w / u, hw, ?_⟩
    rw [LinearMap.mulLeft_apply]
    field_simp

theorem mem_integralClosure_singleton_mul_iff (hI : IntegralClosureProperties k) {R : Subalgebra k K} {X : Set K} {u w : K} (hu : u ≠ 0) :
    w ∈ Desingularization.LogRegularModels.integralClosureIdeal R ({u} * X) ↔ w / u ∈ Desingularization.LogRegularModels.integralClosureIdeal R X := by
  rw [hI.val, hI.val]
  exact forall_congr' fun V => forall_congr' fun _ => forall_congr' fun _ => mem_spanIn_singleton_mul_iff hu

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncOfFiniteCoverBlowup
