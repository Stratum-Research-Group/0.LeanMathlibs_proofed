import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.BoundaryTubes
open Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem spanIn_one (R : Subalgebra k K) : spanIn R {(1 : K)} = (R : Set K) := by
  ext x
  simp only [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

theorem spanIn_spanIn_of_le {A R : Subalgebra k K} (h : A ≤ R) (X : Set K) :
    spanIn R (spanIn A X) = spanIn R X := by
  apply le_antisymm (α := Set K)
  · intro x hx
    simp only [spanIn, SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    simp only [SetLike.mem_coe] at hy ⊢
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a z _ hz =>
      have : a • z = (⟨(a : K), h a.2⟩ : R) • z := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [this]; exact Submodule.smul_mem _ _ hz
  · intro x hx
    simp only [spanIn, SetLike.mem_coe] at hx ⊢
    exact Submodule.span_mono (fun y hy => Submodule.subset_span hy) hx

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : spanIn R (spanIn R X) = spanIn R X :=
  spanIn_spanIn_of_le le_rfl X

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 := by
  have h0 : (0 : K) ∈ w.R := w.R.zero_mem
  refine (w.supp 0 h0).2 ?_
  rintro ⟨-, h, -⟩; exact h rfl

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (w.R.pow_mem hx n) _ hx, ih, pow_succ]

theorem mem_point_and_toFun_le_pow_of_mem_pow (w : LocalSeminorm k K) (T : Set K) (M : ℝ) (hM : 0 ≤ M) (hT : ∀ f ∈ T, f ∈ w.R ∧ w.v f ≤ M) :
    ∀ e : ℕ, ∀ g ∈ T ^ e, g ∈ w.R ∧ w.v g ≤ M ^ e := by
  intro e
  induction e with
  | zero =>
    intro g hg
    rw [pow_zero, Set.mem_one] at hg
    subst hg; exact ⟨w.R.one_mem, by rw [w.one, pow_zero]⟩
  | succ e ih =>
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hg
    obtain ⟨haR, hav⟩ := ih a ha
    obtain ⟨hbR, hbv⟩ := hT b hb
    refine ⟨w.R.mul_mem haR hbR, ?_⟩
    rw [w.mul _ haR _ hbR, pow_succ]
    exact mul_le_mul hav hbv (w.nonneg _) (pow_nonneg hM _)

theorem exists_iSup_eq_of_pos (T : Finset K) (φ : K → ℝ) (hφ : ∀ x, 0 ≤ φ x) (hpos : 0 < ⨆ f ∈ T, φ f) :
    ∃ g ∈ T, (⨆ f ∈ T, φ f) = φ g ∧ ∀ f ∈ T, φ f ≤ φ g := by
  rcases T.eq_empty_or_nonempty with hT | hT
  · exfalso
    have : (⨆ f ∈ T, φ f) = 0 := by
      have : ∀ f : K, (⨆ (_ : f ∈ T), φ f) = 0 := by
        intro f
        have : ¬ f ∈ T := by rw [hT]; exact Finset.notMem_empty f
        have : IsEmpty (f ∈ T) := ⟨this⟩
        exact Real.iSup_of_isEmpty _
      simp only [this, ciSup_const]
    linarith
  obtain ⟨g, hg, hmax⟩ := T.exists_max_image φ hT
  refine ⟨g, hg, ?_, hmax⟩
  have hin : ∀ f : K, (⨆ (_ : f ∈ T), φ f) ≤ φ g := by
    intro f
    by_cases hf : f ∈ T
    · rw [ciSup_pos hf]; exact hmax f hf
    · have : IsEmpty (f ∈ T) := ⟨hf⟩
      rw [Real.iSup_of_isEmpty]; exact hφ g
  apply le_antisymm
  · exact ciSup_le hin
  · have hb : BddAbove (Set.range fun f : K => ⨆ (_ : f ∈ T), φ f) :=
      ⟨φ g, by rintro _ ⟨f, rfl⟩; exact hin f⟩
    refine le_trans ?_ (le_ciSup hb g)
    rw [ciSup_pos hg]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm
