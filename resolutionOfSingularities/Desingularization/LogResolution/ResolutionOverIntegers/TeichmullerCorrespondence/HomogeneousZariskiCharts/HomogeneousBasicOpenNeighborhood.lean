import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GlobalDivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ}

def IsTrueOnHomogeneousBasicOpenNhd (G : TorusGrading Λ K j) (A R : Subalgebra Λ K) (Φ : Subalgebra Λ K → Prop) : Prop :=
  ∃ D : Finset K, (∀ d ∈ D, d ∈ A ∧ IsHomogeneous G d ∧ IsUnitIn R d) ∧ ∀ R' ∈ spec A, (∀ d ∈ D, IsUnitIn R' d) → Φ R'

section
variable {G : TorusGrading Λ K j} {A R : Subalgebra Λ K}

theorem IsTrueOnHomogeneousBasicOpenNhd.mono {Φ Ψ : Subalgebra Λ K → Prop} (h : IsTrueOnHomogeneousBasicOpenNhd G A R Φ) (hΦ : ∀ R' ∈ spec A, Φ R' → Ψ R') :
    IsTrueOnHomogeneousBasicOpenNhd G A R Ψ := by
  obtain ⟨D, hD, hΦ'⟩ := h
  exact ⟨D, hD, fun R' hR' hu => hΦ R' hR' (hΦ' R' hR' hu)⟩

theorem IsTrueOnHomogeneousBasicOpenNhd.of_forall {Φ : Subalgebra Λ K → Prop} (h : ∀ R' ∈ spec A, Φ R') : IsTrueOnHomogeneousBasicOpenNhd G A R Φ :=
  ⟨∅, by simp, fun R' hR' _ => h R' hR'⟩

theorem IsTrueOnHomogeneousBasicOpenNhd.and {Φ Ψ : Subalgebra Λ K → Prop} (h1 : IsTrueOnHomogeneousBasicOpenNhd G A R Φ) (h2 : IsTrueOnHomogeneousBasicOpenNhd G A R Ψ) :
    IsTrueOnHomogeneousBasicOpenNhd G A R (fun R' => Φ R' ∧ Ψ R') := by
  classical
  obtain ⟨D1, hD1, hΦ⟩ := h1
  obtain ⟨D2, hD2, hΨ⟩ := h2
  refine ⟨D1 ∪ D2, fun d hd => ?_, fun R' hR' hu => ⟨hΦ R' hR' fun d hd => hu d (Finset.mem_union_left _ hd),
    hΨ R' hR' fun d hd => hu d (Finset.mem_union_right _ hd)⟩⟩
  rcases Finset.mem_union.1 hd with h | h
  · exact hD1 d h
  · exact hD2 d h

theorem IsTrueOnHomogeneousBasicOpenNhd.forall_mem {ι : Type*} (s : Finset ι) {Φ : ι → Subalgebra Λ K → Prop} (h : ∀ i ∈ s, IsTrueOnHomogeneousBasicOpenNhd G A R (Φ i)) :
    IsTrueOnHomogeneousBasicOpenNhd G A R (fun R' => ∀ i ∈ s, Φ i R') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsTrueOnHomogeneousBasicOpenNhd.of_forall fun _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert a s ha ih =>
    have h1 := (h a (Finset.mem_insert_self a s)).and (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine h1.mono fun R' _ hR i hi => ?_
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · exact hR.1
    · exact hR.2 i hi'

theorem IsTrueOnHomogeneousBasicOpenNhd.forall_of_fintype {ι : Type*} [Fintype ι] {Φ : ι → Subalgebra Λ K → Prop} (h : ∀ i, IsTrueOnHomogeneousBasicOpenNhd G A R (Φ i)) :
    IsTrueOnHomogeneousBasicOpenNhd G A R (fun R' => ∀ i, Φ i R') :=
  (IsTrueOnHomogeneousBasicOpenNhd.forall_mem Finset.univ fun i _ => h i).mono fun _ _ hR i => hR i (Finset.mem_univ i)

theorem IsTrueOnHomogeneousBasicOpenNhd.isUnitIn {a : K} (ha : a ∈ A) (hh : IsHomogeneous G a) (hu : IsUnitIn R a) : IsTrueOnHomogeneousBasicOpenNhd G A R (fun R' => IsUnitIn R' a) :=
  ⟨{a}, by simpa using ⟨ha, hh, hu⟩, fun _ _ h => h a (Finset.mem_singleton_self a)⟩

theorem IsTrueOnHomogeneousBasicOpenNhd.mem_spanIn (hg : GradingProperties Λ) (hA : G.IsHomogeneous A) (hR : R ∈ spec A) {T : Set K} (hT : ∀ t ∈ T, IsHomogeneous G t) {x : K}
    (hx : IsHomogeneous G x) (h : x ∈ spanIn R T) : IsTrueOnHomogeneousBasicOpenNhd G A R (fun R' => x ∈ spanIn R' T) := by
  obtain ⟨d, hdA, hdh, hdU, hdx⟩ := hg.denom hA hR hT hx h
  refine ⟨{d}, by simpa using ⟨hdA, hdh, hdU⟩, fun R' hR' hu => ?_⟩
  have hdU' := hu d (Finset.mem_singleton_self d)
  have h1 : d * x ∈ spanIn R' T := AwayLocalization.spanIn_mono (AwayLocalization.le_of_mem_spec hR') T hdx
  have h2 := mul_mem_spanIn hdU'.2.2 h1
  rwa [inv_mul_cancel_left₀ hdU'.2.1] at h2

theorem isHomogeneous_prod (s : Finset K) (h : ∀ d ∈ s, IsHomogeneous G d) : IsHomogeneous G (∏ d ∈ s, d) :=
  Finset.prod_induction (fun d => d) (IsHomogeneous G) (fun _ _ ⟨l, hl⟩ ⟨l', hl'⟩ => ⟨l + l', G.mul l l' _ _ hl hl'⟩)
    ⟨0, G.one⟩ h

theorem isHomogeneous_pow {x : K} (h : IsHomogeneous G x) (n : ℕ) : IsHomogeneous G (x ^ n) := by
  induction n with
  | zero => exact ⟨0, by simpa using G.one⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih; obtain ⟨l', hl'⟩ := h
    exact ⟨l + l', by rw [pow_succ]; exact G.mul l l' _ _ hl hl'⟩

theorem IsTrueOnHomogeneousBasicOpenNhd.elim (hg : GradingProperties Λ) (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAi : G.IsHomogeneous A) (hR : R ∈ spec A)
    {Φ : Subalgebra Λ K → Prop} (h : IsTrueOnHomogeneousBasicOpenNhd G A R Φ) :
    ∃ f, f ∈ A ∧ f ≠ 0 ∧ IsUnitIn R f ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away A f) ∧ G.IsHomogeneous (away A f) ∧
      spec (away A f) = {R' ∈ spec A | IsUnitIn R' f} ∧ ∀ R' ∈ spec (away A f), Φ R' := by
  classical
  obtain ⟨D, hD, hΦ⟩ := h
  have hfA : ∏ d ∈ D, d ∈ A := Subalgebra.prod_mem _ fun d hd => (hD d hd).1
  have hfU : IsUnitIn R (∏ d ∈ D, d) := isUnitIn_prod D (fun d => d) fun d hd => (hD d hd).2.2
  have hfh : IsHomogeneous G (∏ d ∈ D, d) := isHomogeneous_prod D fun d hd => (hD d hd).2.1
  obtain ⟨hch, hsp⟩ := AwayLocalization.isNormalAffineChart_away hA hfA hfU.2.1
  refine ⟨_, hfA, hfU.2.1, hfU, hch, ?_, hsp, fun R' hR' => ?_⟩
  · obtain ⟨l, hl⟩ := hfh
    exact hg.adjoin hAi (S := {(∏ d ∈ D, d)⁻¹}) fun g hg' => by
      rw [Set.mem_singleton_iff] at hg'; exact ⟨-l, hg' ▸ G.inv l _ hl⟩
  · rw [hsp] at hR'
    obtain ⟨hR'A, hR'U⟩ := hR'
    refine hΦ R' hR'A fun d hd => ?_
    have hAR := AwayLocalization.le_of_mem_spec hR'A
    rw [← Finset.mul_prod_erase D (fun d => d) hd] at hR'U
    exact NormalAffineChart.IsUnitIn.of_mul_left hR'U (hAR (hD d hd).1)
      (hAR (Subalgebra.prod_mem _ fun d' hd' => (hD d' (Finset.mem_of_mem_erase hd')).1))

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
