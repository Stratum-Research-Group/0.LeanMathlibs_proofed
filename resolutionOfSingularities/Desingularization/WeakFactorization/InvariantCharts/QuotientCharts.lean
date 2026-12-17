import Desingularization.WeakFactorization.InvariantCharts.HilbertBasisOfWeightKernel
import Desingularization.WeakFactorization.InvariantCharts.DegreeZeroParts
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.InvariantCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)

theorem one_mem_deg_zero : (1 : L) ∈ F.homogeneousPart 0 := by
  simpa using map_mem_deg_zero F 1

theorem mul_mem_deg {a b : ℤ} {x y : L} (hx : x ∈ F.homogeneousPart a) (hy : y ∈ F.homogeneousPart b) : x * y ∈ F.homogeneousPart (a + b) := by
  obtain ⟨g, rfl⟩ := (mem_deg_iff F a x).1 hx
  obtain ⟨g', rfl⟩ := (mem_deg_iff F b y).1 hy
  rw [mem_deg_iff]
  refine ⟨g * g', ?_⟩
  rw [map_mul, zpow_add₀ (parameter_ne_zero F)]
  ring

theorem pow_mem_deg {a : ℤ} {x : L} (hx : x ∈ F.homogeneousPart a) (m : ℕ) : x ^ m ∈ F.homogeneousPart (m * a) := by
  induction m with
  | zero => simpa using one_mem_deg_zero F
  | succ m ih =>
    have e : ((m + 1 : ℕ) : ℤ) * a = (m : ℤ) * a + a := by push_cast; ring
    rw [pow_succ, e]
    exact mul_mem_deg F ih hx

theorem prod_mem_deg {ι : Type*} (s : Finset ι) (f : ι → L) (w : ι → ℤ) (h : ∀ i ∈ s, f i ∈ F.homogeneousPart (w i)) :
    ∏ i ∈ s, f i ∈ F.homogeneousPart (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_deg_zero F
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_deg F (h j (Finset.mem_insert_self j s)) (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma exists_homogeneous_generators {A : Subalgebra k L} (hfg : A.FG) (hA : F.grading.IsInvariant A) :
    ∃ T : Finset L, (∀ t ∈ T, ∃ l : ℤ, t ∈ F.homogeneousPart l) ∧ Algebra.adjoin k (T : Set L) = A := by
  classical
  obtain ⟨s, hs⟩ := hfg
  have key : ∀ x ∈ A, ∃ T : Finset L, (∀ t ∈ T, (∃ l : ℤ, t ∈ F.homogeneousPart l) ∧ t ∈ A) ∧
      x ∈ Submodule.span k (T : Set L) := by
    intro x hx
    have hx' : x ∈ ⨆ l, F.grading.pc l ⊓ Subalgebra.toSubmodule A := hA hx
    clear hx
    refine Submodule.iSup_induction (fun l => F.grading.pc l ⊓ Subalgebra.toSubmodule A)
      (motive := fun x => ∃ T : Finset L, (∀ t ∈ T, (∃ l : ℤ, t ∈ F.homogeneousPart l) ∧ t ∈ A) ∧
        x ∈ Submodule.span k (T : Set L)) hx' ?_ ?_ ?_
    · intro l y hy
      refine ⟨{y}, ?_, Submodule.subset_span (by simp)⟩
      intro t ht
      rw [Finset.mem_singleton] at ht
      subst ht
      have h1 := hy.1
      rw [component_eq_deg] at h1
      exact ⟨⟨l 0, h1⟩, (Subalgebra.mem_toSubmodule A).1 hy.2⟩
    · exact ⟨∅, by simp, Submodule.zero_mem _⟩
    · rintro y y' ⟨T, hT, hyT⟩ ⟨T', hT', hyT'⟩
      refine ⟨T ∪ T', ?_, ?_⟩
      · intro t ht
        rcases Finset.mem_union.1 ht with h | h
        exacts [hT t h, hT' t h]
      · rw [Finset.coe_union]
        exact Submodule.add_mem _ (Submodule.span_mono Set.subset_union_left hyT)
          (Submodule.span_mono Set.subset_union_right hyT')
  have key' : ∀ x ∈ s, ∃ T : Finset L, (∀ t ∈ T, (∃ l : ℤ, t ∈ F.homogeneousPart l) ∧ t ∈ A) ∧
      x ∈ Submodule.span k (T : Set L) := fun x hx => key x (hs ▸ Algebra.subset_adjoin hx)
  choose T hT hxT using key'
  refine ⟨s.attach.biUnion (fun x => T x.1 x.2), ?_, ?_⟩
  · intro t ht
    obtain ⟨x, -, ht⟩ := Finset.mem_biUnion.1 ht
    exact (hT x.1 x.2 t ht).1
  · apply le_antisymm
    · rw [Algebra.adjoin_le_iff]
      intro t ht
      obtain ⟨x, -, ht⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 ht)
      exact (hT x.1 x.2 t ht).2
    · rw [← hs, Algebra.adjoin_le_iff]
      intro x hx
      have h2 : Submodule.span k (↑(T x hx) : Set L) ≤
          Subalgebra.toSubmodule (Algebra.adjoin k (↑(s.attach.biUnion (fun x => T x.1 x.2)) : Set L)) := by
        rw [Submodule.span_le]
        intro t ht
        exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, ht⟩))
      exact h2 (hxT x hx)

private lemma degreeZero_adjoin_fg {ι : Type*} [Fintype ι] (g : ι → L) (w : ι → ℤ)
    (hg : ∀ j, g j ∈ F.homogeneousPart (w j)) : (F.degreeZero (Algebra.adjoin k (Set.range g))).FG := by
  classical
  obtain ⟨mono, hmono⟩ : ∃ f : (ι → ℕ) → L, ∀ m, f m = ∏ j, g j ^ m j := ⟨_, fun _ => rfl⟩
  have hdeg : ∀ m : ι → ℕ, mono m ∈ F.homogeneousPart (∑ j, w j * (m j : ℤ)) := by
    intro m
    have e : ∑ j, w j * (m j : ℤ) = ∑ j, (m j : ℤ) * w j := Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    rw [hmono, e]
    exact prod_mem_deg F Finset.univ (fun j => g j ^ m j) (fun j => (m j : ℤ) * w j)
      (fun j _ => pow_mem_deg F (hg j) (m j))
  have hmono_add : ∀ a b : ι → ℕ, mono (a + b) = mono a * mono b := by
    intro a b
    simp only [hmono, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  have hmono_zero : mono 0 = 1 := by simp [hmono]
  have hmem : ∀ m, mono m ∈ Algebra.adjoin k (Set.range g) := by
    intro m
    rw [hmono]
    exact Subalgebra.prod_mem _ (fun j _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _)
  have hHdeg : ∀ h ∈ hilbertBasis w, ∃ c : K, F.embedding c = mono h := by
    intro h hh
    obtain ⟨hk, -, -⟩ := hh
    have h0 : ∑ j, w j * (h j : ℤ) = 0 := mem_weightKernel_iff.1 hk
    have h1 := hdeg h
    rw [h0] at h1
    obtain ⟨c, hc⟩ := (mem_deg_zero_iff F _).1 h1
    exact ⟨c, hc.symm⟩
  let G : Set K := {c | ∃ h ∈ hilbertBasis w, F.embedding c = mono h}
  have hGfin : G.Finite := by
    refine (Set.Finite.preimage (F.embedding.toRingHom.injective.injOn) ((hilbertBasis_finite w).image mono)).subset ?_
    rintro c ⟨h, hh, hc⟩
    exact ⟨h, hh, hc.symm⟩
  refine ⟨hGfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro c ⟨h, -, hc⟩
    rw [SetLike.mem_coe, GradedExtension.degreeZero, Subalgebra.mem_comap, hc]
    exact hmem h
  · intro y hy
    rw [GradedExtension.degreeZero, Subalgebra.mem_comap] at hy
    have hy0 : F.embedding y ∈ F.homogeneousPart 0 := map_mem_deg_zero F y
    have hspan : F.embedding y ∈ Submodule.span k (Submonoid.closure (Set.range g) : Set L) := by
      have h1 := (Subalgebra.mem_toSubmodule _).2 hy
      rwa [Algebra.adjoin_eq_span] at h1
    have hclos : ∀ m ∈ (Submonoid.closure (Set.range g) : Set L), ∃ a : ι → ℕ, m = mono a := by
      intro m hm
      obtain ⟨a, rfl⟩ := Submonoid.mem_closure_range_iff.1 hm
      refine ⟨⇑a, ?_⟩
      rw [hmono, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hM : ∀ m ∈ (Submonoid.closure (Set.range g) : Set L), ∃ l : ℤ, m ∈ F.homogeneousPart l := by
      intro m hm
      obtain ⟨a, rfl⟩ := hclos m hm
      exact ⟨_, hdeg a⟩
    have h2 := mem_span_deg_zero_part F _ hM hy0 hspan
    have h3 : Submodule.span k ((Submonoid.closure (Set.range g) : Set L) ∩ F.homogeneousPart 0) ≤
        Subalgebra.toSubmodule ((Algebra.adjoin k G).map F.embedding) := by
      rw [Submodule.span_le]
      rintro m ⟨hm, hm0⟩
      obtain ⟨a, rfl⟩ := hclos m hm
      rw [SetLike.mem_coe, Subalgebra.mem_toSubmodule]
      by_cases hz : mono a = 0
      · rw [hz]
        exact Subalgebra.zero_mem _
      have hw : ∑ j, w j * (a j : ℤ) = 0 := by
        by_contra hne
        exact hz (eq_zero_of_mem_deg_of_mem_deg F hne (hdeg a) hm0)
      have ha : a ∈ AddSubmonoid.closure (hilbertBasis w) :=
        mem_closure_hilbertBasis w a (mem_weightKernel_iff.2 hw)
      clear hz hw hm hm0
      induction ha using AddSubmonoid.closure_induction with
      | mem h hh =>
        obtain ⟨c, hc⟩ := hHdeg h hh
        rw [← hc]
        exact Subalgebra.mem_map.2 ⟨c, Algebra.subset_adjoin ⟨h, hh, hc⟩, rfl⟩
      | zero =>
        rw [hmono_zero]
        exact Subalgebra.one_mem _
      | add a b _ _ iha ihb =>
        rw [hmono_add]
        exact Subalgebra.mul_mem _ iha ihb
    obtain ⟨y', hy', hyy⟩ := Subalgebra.mem_map.1 ((Subalgebra.mem_toSubmodule _).1 (h3 h2))
    have hyy' : y' = y := F.embedding.toRingHom.injective hyy
    exact hyy' ▸ hy'

private lemma quotient_fg_aux {A : Subalgebra k L} (hfg : A.FG) (hA : F.grading.IsInvariant A) : (F.degreeZero A).FG := by
  classical
  obtain ⟨T, hT, rfl⟩ := exists_homogeneous_generators F hfg hA
  choose w hw using hT
  have h := degreeZero_adjoin_fg F (fun t : T => (t : L)) (fun t => w t.1 t.2) (fun t => hw t.1 t.2)
  have e : Set.range (fun t : T => (t : L)) = (T : Set L) := by
    ext x
    simp
  rw [e] at h
  exact h

theorem quotient_fg (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hfg : A.FG) (hA : F.grading.IsInvariant A) : (F.degreeZero A).FG := by
  exact quotient_fg_aux F hfg hA

def quotientHom (A : Subalgebra k L) : F.degreeZero A →+* A where
  toFun y := ⟨F.embedding y, y.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

private lemma isChart_quotient_aux {A : Subalgebra k L} (hA : Desingularization.LogRegularModels.IsAffineChart A)
    (hInv : F.grading.IsInvariant A) {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V)
    (hVA : V ≤ F.degreeZero A) : Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A) := by
  obtain ⟨hAfg, -, hAint⟩ := hA
  obtain ⟨-, hVfrac, -⟩ := hV
  unfold Desingularization.LogRegularModels.IsAffineChart
  refine ⟨quotient_fg_aux F hAfg hInv, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hVfrac x
    exact ⟨a, hVA ha, b, hVA hb, hb0, rfl⟩
  · have hint : IsIntegral A (F.embedding.toRingHom x) :=
      IsIntegral.map_of_comp_eq (quotientHom F A) F.embedding.toRingHom (by ext y; rfl) hx
    rw [GradedExtension.degreeZero, Subalgebra.mem_comap]
    exact hAint _ hint

theorem isChart_quotient (hG : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k) {A : Subalgebra k L} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hInv : F.grading.IsInvariant A)
    {V : Subalgebra k K} (hV : Desingularization.LogRegularModels.IsAffineChart V) (hVA : V ≤ F.degreeZero A) : Desingularization.LogRegularModels.IsAffineChart (F.degreeZero A) := by
  exact isChart_quotient_aux F hA hInv hV hVA

theorem le_normalize (A : Subalgebra k L) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  rw [Desingularization.LogRegularModels.normalization]
  exact Algebra.subset_adjoin (isIntegral_algebraMap : IsIntegral A (algebraMap A L ⟨x, hx⟩))

theorem le_quotient_normalizedDegreeChart (V : Subalgebra k K) (E : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (n d : ℕ) (h : L) :
    V ≤ F.degreeZero (chartAlgebra F.embedding F.gradingElement V E n d h) := by
  intro v hv
  rw [GradedExtension.degreeZero, Subalgebra.mem_comap, BirationalCobordism.chartAlgebra]
  apply le_normalize
  apply Algebra.subset_adjoin
  exact Set.mem_union_left _ (Subalgebra.mem_map.2 ⟨v, hv, rfl⟩)

section
variable (k)
variable (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L)

theorem quotient_charts (hD : BasicOpenChart k F Y I a₀ b₀ J0 Jinf D) : QuotientsAreCharts k F Y I a₀ b₀ J0 Jinf D := by
  unfold BirationalCobordism.QuotientsAreCharts
  unfold BirationalCobordism.BasicOpenChart at hD
  intro hC a _ _
  refine ⟨1, one_pos, ?_⟩
  intro d e _ hd _ A hAmem
  obtain ⟨V, hV, hVY, h, hprod, rfl⟩ := hAmem
  obtain ⟨hAc, hInv, -⟩ := hD hC V hV hVY d e hd h hprod
  exact isChart_quotient_aux F hAc hInv hV (le_quotient_normalizedDegreeChart F V _ _ d h)
end

end Desingularization.WeakFactorization.InvariantCharts
