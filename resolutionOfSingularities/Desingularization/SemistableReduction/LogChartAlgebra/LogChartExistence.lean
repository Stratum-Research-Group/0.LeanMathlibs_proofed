import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.spanIn R X := by
  simp only [Desingularization.LogRegularModels.spanIn, Submodule.span_coe_eq_restrictScalars, Submodule.restrictScalars_self]

theorem rad_spanIn (R : Subalgebra k K) (X : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R X) = Desingularization.LogRegularModels.radical R X := by
  simp only [Desingularization.LogRegularModels.radical, spanIn_spanIn]

theorem exists_away_monomialSubalgebra_le_and_rad_eq (hB : SubalgebraSpectrumProperties k) {π : Desingularization.LogRegularModels.IdealSheaf k K} {A R : Subalgebra k K} (hA : Desingularization.LogRegularModels.IsAffineChart A) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    {S : Set K} (hSf : S.Finite) (hS : IsGeneratedOn A π S) (C : Desingularization.LogRegularModels.LogCoordinates R (π R)) {a₀ : Fin C.r → ℤ}
    (ha₀ : a₀ ∈ C.Q) (hrad : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀}) :
    ∃ f ∈ A, Desingularization.LogRegularModels.IsUnitIn R f ∧ monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ away A f ∧
      ∀ R' ∈ Desingularization.LogRegularModels.spec (away A f), Desingularization.LogRegularModels.radical R' (π R') = Desingularization.LogRegularModels.radical R' {laurentMonomial C.e a₀} := by
  have hAR : A ≤ R := le_of_mem_spec hB hR
  have hSR : S ⊆ R := fun x hx => hAR (hS.1 hx)
  have hm0 : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀
  have hπR : π R = Desingularization.LogRegularModels.spanIn R S := hS.2 R hR
  have h1 : ∀ s ∈ S, ∃ t ∈ R, ∃ n : ℕ, s ^ n = t * laurentMonomial C.e a₀ := by
    intro s hs
    have : s ∈ Desingularization.LogRegularModels.radical R (π R) := ⟨hSR hs, 1, by rw [pow_one, hπR, spanIn_spanIn]; exact Submodule.subset_span hs⟩
    rw [hrad] at this
    obtain ⟨-, n, hn⟩ := this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    exact ⟨a, a.2, n, by rw [← ha]; exact Subalgebra.smul_def a _⟩
  have h2 : laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
    rw [hrad]; exact ⟨hm0, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, N, hN⟩ := h2
  have hN2 : laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R S := by
    have := (congrArg (fun X => laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R X) hπR).mp hN
    rwa [spanIn_spanIn] at this
  have hN' : laurentMonomial C.e a₀ ^ N ∈ Submodule.span R S := hN2
  obtain ⟨L, fc, g, hfg⟩ := Submodule.mem_span_set'.1 hN'
  choose! tt htt nn hnn using h1
  obtain ⟨G, hG, -⟩ := C.fg.exists_minimal_closure_eq
  let T : Set K := (laurentMonomial C.e '' (G : Set (Fin C.r → ℤ))) ∪ Set.range C.y ∪ Set.range C.W ∪ {laurentMonomial C.e a₀} ∪
    (tt '' S) ∪ Set.range (fun i => (fc i : K))
  have hTf : T.Finite :=
    ((((G.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (hSf.image _) |>.union (Set.finite_range _)
  have hTR : T ⊆ R := by
    rintro x (((((⟨g, hg, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hx) | ⟨s, hs, rfl⟩) | ⟨i, rfl⟩)
    · exact laurentMonomial_mem C (hG ▸ AddSubmonoid.subset_closure hg)
    · exact y_mem C i
    · exact W_mem C i
    · rw [hx]; exact hm0
    · exact htt s hs
    · exact (fc i).2
  obtain ⟨f, hfA, hfU, hTf'⟩ := hB.spread hR hTf hTR
  refine ⟨f, hfA, hfU, ?_, ?_⟩
  · refine monomialSubalgebra_le _ _ _ _ _ (laurentMonomial_mem_of_closure_eq _ _ hG fun g hg => hTf' ?_) (fun i => hTf' ?_)
      (fun i => hTf' ?_)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
  · intro R' hR'
    have hf0 : f ≠ 0 := hfU.2.1
    have hR'A : R' ∈ Desingularization.LogRegularModels.spec A := by
      rw [(hB.away_chart hA hfA hf0).2] at hR'; exact hR'.1
    have hle : away A f ≤ R' := le_of_mem_spec hB hR'
    have hSR' : S ⊆ R' := fun x hx => hle (le_away A f (hS.1 hx))
    have hm0' : laurentMonomial C.e a₀ ∈ R' := hle (hTf' (Or.inl (Or.inl (Or.inr rfl))))
    rw [hS.2 R' hR'A, rad_spanIn]
    refine rad_eq_of_mem_rad hSR' (by simpa using hm0') ?_ ?_
    · intro s hs
      refine ⟨hSR' hs, nn s, Submodule.mem_span_singleton.2 ⟨⟨tt s, hle (hTf' ?_)⟩, ?_⟩⟩
      · exact Or.inl (Or.inr ⟨s, hs, rfl⟩)
      · rw [Subalgebra.smul_def, hnn s hs]; rfl
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      refine ⟨hm0', N, ?_⟩
      rw [← hfg]
      refine Submodule.sum_mem _ fun i _ => ?_
      have hfi : (fc i : K) ∈ R' := hle (hTf' (Or.inr ⟨i, rfl⟩))
      have := Submodule.smul_mem (Submodule.span R' S) (⟨fc i, hfi⟩ : R') (Submodule.subset_span (g i).2)
      rw [Subalgebra.smul_def] at this ⊢
      exact this
end

section
variable (k : Type u) [Field k]

def MonomialsLinearIndependent : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra k K) (πR : Set K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → ∀ C : Desingularization.LogRegularModels.LogCoordinates R πR, monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ A →
  Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) C.e C.Q C.y C.W

def EtaleOverMonomialSubalgebra : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (A R : Subalgebra k K) (πR : Set K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → ∀ C : Desingularization.LogRegularModels.LogCoordinates R πR, ∀ h : monomialSubalgebra (k := k) C.e C.Q C.y C.W ≤ A,
  Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) C.e C.Q C.y C.W →
  ∃ t ∈ A, Desingularization.LogRegularModels.IsUnitIn R t ∧ IsEtaleInclusion (monomialSubalgebra (k := k) C.e C.Q C.y C.W) (away A t) (h.trans (le_away A t))

theorem existsLogChartNearPoint_of_monomialsLinearIndependent (hB : SubalgebraSpectrumProperties k) (hI : MonomialsLinearIndependent k) (hE : EtaleOverMonomialSubalgebra k) : ExistsLogChartNearPoint k := by
  intro K _ _ π A R hA hR ⟨S, hSf, hS⟩ C
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  obtain ⟨f, hfA, hfU, hP, hrad'⟩ := exists_away_monomialSubalgebra_le_and_rad_eq hB hA hR hSf hS C ha₀ hrad
  have hf0 : f ≠ 0 := hfU.2.1
  have hBc := hB.away_chart hA hfA hf0
  have hRB : R ∈ Desingularization.LogRegularModels.spec (away A f) := by rw [hBc.2]; exact ⟨hR, hfU⟩
  have hInd := hI K (away A f) R (π R) hBc.1 hRB C hP
  obtain ⟨t, htB, htU, hEt⟩ := hE K (away A f) R (π R) hBc.1 hRB C hP hInd
  obtain ⟨n, hn, heq⟩ := exists_away_away_eq hB hfA hf0 htB htU.2.1
  refine ⟨f * (f ^ n * t), A.mul_mem hfA hn, isU_mul hfU (isU_mul (isU_pow hfU n) htU), a₀, ?_⟩
  rw [← heq]
  have hBt := hB.away_chart hBc.1 htB htU.2.1
  refine ⟨hBt.1, C.fg, C.sat, C.gen, ⟨_, hEt⟩, hInd, ha₀, hord, fun R' hR' => ?_⟩
  rw [hBt.2] at hR'
  exact hrad' R' hR'.1
end

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts
