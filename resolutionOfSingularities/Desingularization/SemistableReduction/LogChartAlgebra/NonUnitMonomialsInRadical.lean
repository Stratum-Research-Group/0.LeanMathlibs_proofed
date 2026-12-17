import Desingularization.SemistableReduction.LogChartAlgebra.FaceGeneralization
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace StratumMonomials

def NonUnitMonomialsInRadical (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (R : Subalgebra k K), IsPoint R → ∀ C : Desingularization.LogRegularModels.LogCoordinates R (π R),
  Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R ⊆ Desingularization.LogRegularModels.radical R {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = laurentMonomial C.e a}

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  ext x
  simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn, Submodule.span_eq]

theorem isUnit_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) :=
  ⟨pow_mem ha.1 n, pow_ne_zero n ha.2.1, by rw [← inv_pow]; exact pow_mem ha.2.2 n⟩

theorem spanIn_subset_nonUnits (hB : SubalgebraSpectrumProperties k) {R R' : Subalgebra k K} (hR' : IsLocalSubalgebra R') (h : R ≤ R') {S : Set K}
    (hS : S ⊆ Desingularization.LogRegularModels.nonUnits R') : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.nonUnits R' := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  have hsp : ∀ u ∈ Desingularization.LogRegularModels.nonUnits R', ∀ v ∈ Desingularization.LogRegularModels.nonUnits R', u + v ∈ Desingularization.LogRegularModels.nonUnits R' := fun u hu v hv => by
    rw [← hB.nonU_add hR']
    exact add_mem (Submodule.subset_span hu) (Submodule.subset_span hv)
  have hsm : ∀ a ∈ R', ∀ v ∈ Desingularization.LogRegularModels.nonUnits R', a * v ∈ Desingularization.LogRegularModels.nonUnits R' := fun a ha v hv => by
    rw [← hB.nonU_add hR']
    have : (⟨a, ha⟩ : R') • v = a * v := Subalgebra.smul_def _ _
    rw [← this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hv)
  induction hx using Submodule.span_induction with
  | mem x hx => exact hS hx
  | zero => exact ⟨R'.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact hsp x hx y hy
  | smul a x _ hx => rw [Subalgebra.smul_def]; exact hsm _ (h a.2) x hx

theorem mem_nonUnits_of_pow_mem {R' : Subalgebra k K} {m : K} (hm : m ∈ R') {n : ℕ} (h : m ^ n ∈ Desingularization.LogRegularModels.nonUnits R') : m ∈ Desingularization.LogRegularModels.nonUnits R' :=
  ⟨hm, fun hU => h.2 (isUnit_pow hU n)⟩

theorem eq_zero_of_add_eq_zero_of_mem_monoid {R : Subalgebra k K} {πR : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R πR) {a b : Fin C.r → ℤ} (ha : a ∈ C.Q)
    (hb : b ∈ C.Q) (hab : a + b = 0) : a = 0 := by
  have : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hab
  subst this
  exact EtaleLogCharts.eq_zero_of_neg_mem C ha hb

end StratumMonomials

namespace StratumMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_generization_isUnit_and_monomials_nonUnit (hB : SubalgebraSpectrumProperties k) (hG : ExistsLogChartNearPoint k) (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) (hR : IsPoint R)
    (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) (i : Fin C.c) :
    ∃ R' : Subalgebra k K, R ≤ R' ∧ IsLocalSubalgebra R' ∧ Desingularization.LogRegularModels.IsUnitIn R' (C.y i) ∧
      ∀ a ∈ C.Q, a ≠ 0 → laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R' := by
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  set m : K := ((∏ i, C.e i ^ a₀ i : Kˣ) : K) with hm
  have hmR : m ∈ R := by
    by_cases h0 : a₀ = 0
    · simp [hm, h0, R.one_mem]
    · have : m ∈ Desingularization.LogRegularModels.nonUnits R := by
        rw [C.maxl]
        exact Submodule.subset_span (Set.mem_union_left _ ⟨a₀, ha₀Q, h0, rfl⟩)
      exact this.1
  obtain ⟨f, hfA, hfU, hsub⟩ := hB.spread hRA (Set.finite_singleton m) (Set.singleton_subset_iff.mpr hmR)
  obtain ⟨hA'c, hA'spec⟩ := hB.away_chart hA hfA hfU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A f) := by rw [hA'spec]; exact ⟨hRA, hfU⟩
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun R' => Desingularization.LogRegularModels.spanIn R' {m}
  let C' : Desingularization.LogRegularModels.LogCoordinates R (π' R) := { C with bdry := ⟨a₀, ha₀Q, hord, radical_spanIn R {m}⟩ }
  obtain ⟨s, hsA, hsU, a₀', hLC⟩ :=
    hG K π' (away A f) R hA'c hRA' ⟨{m}, Set.finite_singleton m, hsub, fun _ _ => rfl⟩ C'
  obtain ⟨hBc, hBspec⟩ := hB.away_chart hA'c hsA hsU.2.1
  have hRB : R ∈ Desingularization.LogRegularModels.spec (away (away A f) s) := by rw [hBspec]; exact ⟨hRA', hsU⟩
  obtain ⟨-, -, -, -, ⟨hPB, het⟩, hind, -⟩ := hLC
  obtain ⟨p, hp, hRp⟩ := hRB
  subst hRp
  have hFQ : (⊥ : AddSubmonoid (Fin C.r → ℤ)) ≤ C.Q := bot_le
  have hface : ∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ (⊥ : AddSubmonoid (Fin C.r → ℤ)) →
      a ∈ (⊥ : AddSubmonoid (Fin C.r → ℤ)) := fun a ha b hb h =>
    AddSubmonoid.mem_bot.2 (eq_zero_of_add_eq_zero_of_mem_monoid C ha hb (AddSubmonoid.mem_bot.1 h))
  let φ := FaceProjection.faceProjectionRingHom hind hFQ hface
  have hmem : ∀ a (ha : a ∈ C.Q), (⟨laurentMonomial C.e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k C.e C.Q C.y C.W ha⟩ :
      monomialSubalgebra (k := k) C.e C.Q C.y C.W) ∈ RingHom.ker φ ↔ a ≠ 0 := by
    intro a ha
    rw [RingHom.mem_ker]
    have h := FaceProjection.faceProjection_monomialFamily_eq_or hind (⊥ : AddSubmonoid (Fin C.r → ℤ)) (⟨a, ha⟩, 0)
    have h1 : FaceProjection.monomialFamily C.e C.Q C.y C.W (⟨a, ha⟩, 0) = laurentMonomial C.e a := by simp [FaceProjection.monomialFamily]
    rw [h1] at h
    show FaceProjection.faceProjection hind ⊥ (laurentMonomial C.e a) = 0 ↔ a ≠ 0
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h3]
      exact ⟨fun h => absurd h (FaceProjection.laurentMonomial_ne_zero C.e a), fun h => absurd (AddSubmonoid.mem_bot.1 h2) h⟩
    · rw [h3]; exact ⟨fun _ h => h2 (AddSubmonoid.mem_bot.2 h), fun _ => rfl⟩
  have hyP : C.y i ∈ monomialSubalgebra (k := k) C.e C.Q C.y C.W := Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
  have hy : (⟨C.y i, hyP⟩ : monomialSubalgebra (k := k) C.e C.Q C.y C.W) ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker]
    have hfam : FaceProjection.monomialFamily C.e C.Q C.y C.W ((0 : C.Q), Finsupp.single (Sum.inl i) 1) = C.y i := by
      simp [FaceProjection.monomialFamily, FaceProjection.laurentMonomial_zero]
    have hy0 : C.y i ≠ 0 := by
      have := hind.ne_zero ((0 : C.Q), Finsupp.single (Sum.inl i) 1)
      rw [← hfam]; exact this
    show FaceProjection.faceProjection hind ⊥ (C.y i) ≠ 0
    rw [← hfam, FaceProjection.faceProjection_monomialFamily_of_mem hind ⊥ _ (by simp)]
    rw [hfam]; exact hy0
  have hle : RingHom.ker φ ≤ Ideal.span (FaceProjection.nonFaceMonomials k C.e C.Q C.y C.W ⊥) := by
    intro x hx
    have h0 : FaceProjection.faceProjection hind ⊥ (x : K) = 0 := hx
    have h := FaceProjection.sub_faceProjection_mem_map_span_nonFaceMonomials hind (F := ⊥) (FaceProjection.mem_span_monomialFamily_of_mem k C.e C.Q C.y C.W x.2)
    rw [h0, sub_zero] at h
    obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.1 h
    have : z = x := Subtype.ext hzx
    subst this; exact hz
  let P := monomialSubalgebra (k := k) C.e C.Q C.y C.W
  let B := away (away A f) s
  have hPB' : P ≤ B := hPB
  have het' : IsEtaleInclusion P B hPB' := het
  let _ : Algebra P B := (Subalgebra.inclusion hPB').toRingHom.toAlgebra
  have : Algebra.Etale P B := het'
  have : Algebra.HasGoingDown P B := inferInstance
  have hle2 : RingHom.ker φ ≤ p.comap (algebraMap P B) := by
    refine hle.trans (Ideal.span_le.2 ?_)
    rintro x ⟨a, ha, haF, hx⟩
    show algebraMap P B x ∈ p
    by_contra h
    have hU : Desingularization.LogRegularModels.IsUnitIn (Desingularization.LogRegularModels.localizationAt B p) (laurentMonomial C.e a) := by rw [← hx]; exact isUnitIn_localizationAt h
    exact (EtaleLogCharts.laurentMonomial_mem_nonunits C ha (fun h0 => haF (AddSubmonoid.mem_bot.2 h0))).2 hU
  have : (p.comap (algebraMap P B)).IsPrime := Ideal.IsPrime.comap _
  have : p.LiesOver (p.comap (algebraMap P B)) := ⟨rfl⟩
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hqp, hq, hlies⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := RingHom.ker φ) p hle2
  refine ⟨Desingularization.LogRegularModels.localizationAt B q, FaceProjection.localizationAt_antitone hqp, (hB.spec_iff.mp ⟨q, hq, rfl⟩).1, ?_, ?_⟩
  · have hyq : algebraMap P B ⟨C.y i, hyP⟩ ∉ q := fun h => hy (by rw [hlies.over]; exact h)
    exact isUnitIn_localizationAt hyq
  · intro a ha h0
    have hmq : algebraMap P B ⟨laurentMonomial C.e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k C.e C.Q C.y C.W ha⟩ ∈ q := by
      have := (hmem a ha).2 h0
      rw [hlies.over] at this; exact this
    exact ⟨le_localizationAt B q (algebraMap P B ⟨laurentMonomial C.e a, FaceProjection.laurentMonomial_mem_monomialSubalgebra k C.e C.Q C.y C.W ha⟩).2, FaceProjection.not_isUnitIn_localizationAt_of_mem hq hmq⟩
end StratumMonomials
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
