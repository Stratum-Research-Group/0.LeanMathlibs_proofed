import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousBasicOpenNeighborhood
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousParts
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ}

theorem isHomogeneous_of_cover (G : TorusGrading Λ K j) (A₀ : Subalgebra Λ K)
    (hX : ∀ R ∈ spec A₀, ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ spec A₀) : G.IsHomogeneous A₀ := by
  intro x hx
  have hle : ∀ A : Subalgebra Λ K, spec A ⊆ spec A₀ → A₀ ≤ A := fun A hA y hy =>
    NormalAffineChart.mem_iff_forall_mem_spec.2 fun R hR => NormalAffineChart.le_of_mem_spec (hA hR) hy
  have hR₀ : localizationAt A₀ ⊥ ∈ spec A₀ := ⟨⊥, Ideal.isPrime_bot, rfl⟩
  obtain ⟨A', -, hA'inv, -, hA'sub⟩ := hX _ hR₀
  obtain ⟨s, c, hc, -, hsum⟩ := GradingProperties.exists_sum_piece_of_mem_homogeneousPart G (hA'inv (hle A' hA'sub hx))
  have key : ∀ l ∈ s, c l ∈ A₀ := by
    intro l hl
    rw [NormalAffineChart.mem_iff_forall_mem_spec]
    intro R hR
    obtain ⟨A, -, hAinv, hRA, hAsub⟩ := hX R hR
    have := GradingProperties.piece_mem_of_sum_mem_of_le_homogeneousPart G (N := Subalgebra.toSubmodule A) hAinv s c (fun l => (hc l).1)
      (by rw [← hsum]; exact hle A hAsub hx) l hl
    exact NormalAffineChart.le_of_mem_spec hRA this
  rw [hsum]
  exact Submodule.sum_mem _ fun l hl => GradingProperties.mem_homogeneousPart_of_mem_piece G (hc l).1 (key l hl)

section
variable {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {S : Set K} {J : IdealSheaf Λ K} {r : ℕ} {P : Fin r → Ideal A}

theorem exists_away_isLocalEquationChart (hm0 : MonomialIdealIntersectColonPrime Λ) (hg : GradingProperties Λ) (d : GlobalDivisorData G A S J r P) (hAn : IsNoetherianRing A)
    {X : PointSpace Λ K} (hX : X = spec A) {p : Ideal A} (hp : p.IsPrime) (hsnc : IsStrictNormalCrossingsPrincipal J (localizationAt A p)) :
    ∃ f, f ∈ A ∧ f ≠ 0 ∧ IsUnitIn (localizationAt A p) f ∧ ∃ x, IsLocalEquationChart G X J (fun i => localizationAt A (P i))
      (fun i => orderAlong J (localizationAt A (P i))) (away A f) x := by
  classical
  have hRp : localizationAt A p ∈ spec A := ⟨p, hp, rfl⟩
  obtain ⟨y, hyg, hy1, hJ⟩ := exists_local_generators_prod_pow_orderAlong hm0 d hp hsnc
  have hyh : ∀ i, IsHomogeneous G (y i) := fun i => by
    by_cases hi : P i ≤ p
    · exact (hyg i hi).1.2
    · rw [hy1 i hi]; exact ⟨0, G.one⟩
  have hyA : ∀ i, y i ∈ A := fun i => by
    by_cases hi : P i ≤ p
    · exact idealSet_subset _ (hyg i hi).1.1
    · rw [hy1 i hi]; exact one_mem _
  have hy0 : ∀ i, y i ≠ 0 := fun i => by
    by_cases hi : P i ≤ p
    · exact (hyg i hi).2.1
    · rw [hy1 i hi]; exact one_ne_zero
  have hmh : IsHomogeneous G (∏ i, y i ^ orderAlong J (localizationAt A (P i))) :=
    Finset.prod_induction _ (IsHomogeneous G) (fun _ _ ⟨l, hl⟩ ⟨l', hl'⟩ => ⟨l + l', G.mul l l' _ _ hl hl'⟩)
      ⟨0, G.one⟩ fun i _ => isHomogeneous_pow (hyh i) _
  have s1 : IsTrueOnHomogeneousBasicOpenNhd G A (localizationAt A p) (fun R' => ∏ i, y i ^ orderAlong J (localizationAt A (P i)) ∈ spanIn R' S) :=
    IsTrueOnHomogeneousBasicOpenNhd.mem_spanIn hg d.inv hRp d.hom hmh (by rw [hJ]; exact mem_spanIn_of_mem rfl)
  have s2 : IsTrueOnHomogeneousBasicOpenNhd G A (localizationAt A p)
      (fun R' => ∀ s ∈ d.fin.toFinset, s ∈ spanIn R' {∏ i, y i ^ orderAlong J (localizationAt A (P i))}) :=
    IsTrueOnHomogeneousBasicOpenNhd.forall_mem _ fun s hs => IsTrueOnHomogeneousBasicOpenNhd.mem_spanIn hg d.inv hRp
      (fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact hmh) (d.hom s (d.fin.mem_toFinset.1 hs))
      (by rw [← hJ]; exact mem_spanIn_of_mem (d.fin.mem_toFinset.1 hs))
  have s3 : IsTrueOnHomogeneousBasicOpenNhd G A (localizationAt A p) (fun R' => ∀ i, P i ≤ p → idealSet (P i) ⊆ spanIn R' {y i}) := by
    refine IsTrueOnHomogeneousBasicOpenNhd.forall_of_fintype fun i => ?_
    by_cases hi : P i ≤ p
    · obtain ⟨T, hT, hTf, hPT⟩ := exists_finite_homogeneous_generators hAn (d.isHomogeneousIdeal i)
      refine (IsTrueOnHomogeneousBasicOpenNhd.forall_mem hTf.toFinset fun h hh => IsTrueOnHomogeneousBasicOpenNhd.mem_spanIn hg d.inv hRp (T := {y i})
        (fun t ht => by rw [Set.mem_singleton_iff.1 ht]; exact hyh i) (hT (hTf.mem_toFinset.1 hh)).2 ?_).mono
        fun R' hR' hall _ => ?_
      · rw [← (hyg i hi).2.2]; exact mem_spanIn_of_mem (hT (hTf.mem_toFinset.1 hh)).1
      · intro z hz
        have h1 := AwayLocalization.spanIn_mono (AwayLocalization.le_of_mem_spec hR') T (hPT hz)
        exact spanIn_subset_spanIn (fun t ht => hall t (hTf.mem_toFinset.2 ht)) h1
    · exact IsTrueOnHomogeneousBasicOpenNhd.of_forall fun _ _ h => absurd h hi
  have s4 : IsTrueOnHomogeneousBasicOpenNhd G A (localizationAt A p) (fun R' => ∀ i, ¬ P i ≤ p → ∃ a ∈ idealSet (P i), IsUnitIn R' a) := by
    refine IsTrueOnHomogeneousBasicOpenNhd.forall_of_fintype fun i => ?_
    by_cases hi : P i ≤ p
    · exact IsTrueOnHomogeneousBasicOpenNhd.of_forall fun _ _ h => absurd hi h
    · obtain ⟨a, ha, hap, hah⟩ := exists_homogeneous_mem_not_mem (d.isHomogeneousIdeal i) hi
      exact (IsTrueOnHomogeneousBasicOpenNhd.isUnitIn a.2 hah (isUnitIn_localizationAt hap)).mono fun R' _ hu _ => ⟨a, ⟨a, ha, rfl⟩, hu⟩
  obtain ⟨f, hfA, hf0, hfU, hch, hinv, hsp, hΦ⟩ := IsTrueOnHomogeneousBasicOpenNhd.elim hg d.chart d.inv hRp ((s1.and s2).and (s3.and s4))
  refine ⟨f, hfA, hf0, hfU, y, ?_⟩
  unfold IsLocalEquationChart
  refine ⟨hch, hinv, ?_, fun i => ⟨AwayLocalization.le_away A f (hyA i), hy0 i, hyh i⟩, ?_, ?_⟩
  · rw [hX, hsp]; exact fun R' hR' => hR'.1
  · intro R' hR'
    obtain ⟨⟨h1, h2⟩, -⟩ := hΦ R' hR'
    have hR'A : R' ∈ spec A := by rw [hsp] at hR'; exact hR'.1
    rw [d.gen R' hR'A]
    apply Set.Subset.antisymm
    · exact spanIn_subset_spanIn fun s hs => h2 s (d.fin.mem_toFinset.2 hs)
    · exact spanIn_subset_spanIn (Set.singleton_subset_iff.2 h1)
  · intro R' hR' i
    obtain ⟨-, h3, h4⟩ := hΦ R' hR'
    have hR'A : R' ∈ spec A := by rw [hsp] at hR'; exact hR'.1
    obtain ⟨p', hp', rfl⟩ := hR'A
    have hPi : (P i).IsPrime := (d.min i).1.1
    show (localizationAt A p' ≤ localizationAt A (P i) → _) ∧ (¬ localizationAt A p' ≤ localizationAt A (P i) → _)
    rw [localizationAt_le_localizationAt_iff hp' hPi]
    by_cases hi : P i ≤ p
    · have hspan : spanIn (localizationAt A p') (idealSet (P i)) = spanIn (localizationAt A p') {y i} :=
        Set.Subset.antisymm (spanIn_subset_spanIn (h3 i hi))
          (spanIn_subset_spanIn (Set.singleton_subset_iff.2 (mem_spanIn_of_mem (hyg i hi).1.1)))
      refine ⟨fun hle => by rw [localizationAt_inter_nonUnitsIn_eq_spanIn hp' hPi hle, hspan], fun hnle => ?_⟩
      obtain ⟨a, ha, hap⟩ := SetLike.not_le_iff_exists.1 hnle
      have hau := isUnitIn_localizationAt hap
      have hain : (a : K) ∈ spanIn (localizationAt A p') {y i} := hspan ▸ mem_spanIn_of_mem ⟨a, ha, rfl⟩
      obtain ⟨s, hs, hse⟩ := mem_spanIn_singleton_iff.1 hain
      rw [hse, mul_comm] at hau
      exact NormalAffineChart.IsUnitIn.of_mul_left hau (le_localizationAt A p' (hyA i)) hs
    · rw [hy1 i hi]
      obtain ⟨_, ⟨b, hb, rfl⟩, hbU⟩ := h4 i hi
      have hbp : b ∉ p' := fun hb' => (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp' b).1 hb' hbU
      exact ⟨fun hle => absurd (hle hb) hbp, fun _ => NormalAffineChart.isUnitIn_one _⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
