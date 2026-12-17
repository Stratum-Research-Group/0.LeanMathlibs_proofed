import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
import Desingularization.LogResolution.LogChartAlgebra.GradedCharts
import Desingularization.LogResolution.LogChartAlgebra.EtaleLogCharts
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.FrobeniusFinite
open scoped BigOperators

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.HomogeneousGeneratingSet
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

universe u

theorem exists_finset_span_pow_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ s : Finset k, ∀ c : k, ∃ a : k → k, c = ∑ i ∈ s, a i ^ p * i := by
  classical
  have h := Desingularization.LogResolution.FrobeniusFinite.finite_frobenius_of_charP k p
  obtain ⟨s, hs⟩ := @Module.Finite.fg_top k k _ _ (frobenius k p).toAlgebra.toModule h
  refine ⟨s, fun c => ?_⟩
  have hc : c ∈ @Submodule.span k k _ _ (frobenius k p).toAlgebra.toModule (s : Set k) := by
    rw [hs]; trivial
  obtain ⟨a, ha⟩ := (@Submodule.mem_span_finset k k _ _ (frobenius k p).toAlgebra.toModule s c).1 hc
  refine ⟨a, ?_⟩
  rw [← ha.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (frobenius k p) (a i) * i = _
  rw [frobenius_def]

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def trivialGrading (k K : Type u) [Field k] [Field K] [Algebra k K] : Desingularization.LogRegularModels.TorusGrading k K 0 where
  pc := fun _ => ⊤
  one := trivial
  mul := fun _ _ _ _ _ _ => trivial
  inv := fun _ _ _ => trivial
  indep := by
    rw [iSupIndep_def]
    intro i
    have : (⨆ (j : Fin 0 → ℤ) (_ : j ≠ i), (⊤ : Submodule k K)) = ⊥ := by
      refine le_antisymm (iSup₂_le fun j hj => absurd (Subsingleton.elim j i) hj) bot_le
    rw [this]; exact disjoint_bot_right
  frac := fun x => ⟨x, Submodule.mem_iSup_of_mem 0 trivial, 1, Submodule.mem_iSup_of_mem 0 trivial,
    one_ne_zero, (div_one x).symm⟩

theorem isHomogeneous_trivialGrading (x : K) : IsHomogeneous (trivialGrading k K) x := ⟨0, trivial⟩

theorem trivialGrading_isInvariant (A : Subalgebra k K) : (trivialGrading k K).IsInvariant A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.2 ⟨trivial, hx⟩)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

def generatingSet (q : ℕ) (B : Set K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) : Set K :=
  {x | ∃ a ∈ B, x = a ^ q} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪ Set.range y ∪ Set.range W

theorem generatingSet_mono (q : ℕ) {B B' : Set K} (h : B ⊆ B') {r c d : ℕ} (e : Fin r → Kˣ)
    (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) :
    generatingSet q B e Q y W ⊆ generatingSet q B' e Q y W := by
  rintro x (((⟨a, ha, rfl⟩ | hx) | hx) | hx)
  · exact Or.inl (Or.inl (Or.inl ⟨a, h ha, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem mem_of_sum_mem_of_isHomogeneous (G : Desingularization.LogRegularModels.TorusGrading k K j) {N : Set K}
    (hN : ∀ z ∈ N, ∃ (t : Finset (Fin j → ℤ)) (d : (Fin j → ℤ) → K), (∀ m, d m ∈ G.pc m ∧ d m ∈ N) ∧
      (∀ m ∉ t, d m = 0) ∧ z = ∑ m ∈ t, d m)
    {ι : Type*} (s : Finset ι) (w : ι → (Fin j → ℤ)) (hw : Set.InjOn w s) (u : ι → K)
    (hu : ∀ i ∈ s, u i ∈ G.pc (w i)) (hz : (∑ i ∈ s, u i) ∈ N) : ∀ i ∈ s, u i ∈ N := by
  classical
  obtain ⟨t, d, hd, hd0, hsum⟩ := hN _ hz
  intro i0 hi0
  have ht : ∑ m ∈ t, d m = d (w i0) + ∑ m ∈ t.erase (w i0), d m := by
    by_cases hm : w i0 ∈ t
    · exact (Finset.add_sum_erase t d hm).symm
    · rw [hd0 _ hm, zero_add, Finset.erase_eq_of_notMem hm]
  have hs : ∑ i ∈ s, u i = u i0 + ∑ i ∈ s.erase i0, u i := (Finset.add_sum_erase s u hi0).symm
  have hD : u i0 - d (w i0) = (∑ m ∈ t.erase (w i0), d m) - ∑ i ∈ s.erase i0, u i := by
    have := hsum; rw [hs, ht] at this
    linear_combination this
  have h1 : u i0 - d (w i0) ∈ G.pc (w i0) := Submodule.sub_mem _ (hu i0 hi0) (hd _).1
  have h2 : u i0 - d (w i0) ∈ ⨆ (m) (_ : m ≠ w i0), G.pc m := by
    rw [hD]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun m hm => ?_) (Submodule.sum_mem _ fun i hi => ?_)
    · exact (le_iSup₂ (f := fun m (_ : m ≠ w i0) => G.pc m) m (Finset.ne_of_mem_erase hm)) (hd m).1
    · have hne : w i ≠ w i0 := fun h => Finset.ne_of_mem_erase hi (hw (Finset.mem_of_mem_erase hi) hi0 h)
      exact (le_iSup₂ (f := fun m (_ : m ≠ w i0) => G.pc m) (w i) hne) (hu i (Finset.mem_of_mem_erase hi))
  have h0 := Submodule.disjoint_def.mp (G.indep (w i0)) _ h1 h2
  rw [sub_eq_zero.mp h0]
  exact (hd _).2

theorem exists_sum_component_of_mem_closure_generatingSet (G : Desingularization.LogRegularModels.TorusGrading k K j) (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : Subalgebra k K} (hGA : G.IsInvariant A) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (hQ : ∀ a ∈ Q, IsHomogeneous G (laurentMonomial e a)) (hy : ∀ i, IsHomogeneous G (y i))
    (hW : ∀ i, IsHomogeneous G (W i)) :
    ∀ z ∈ Subring.closure (generatingSet p (A : Set K) e Q y W), ∃ (t : Finset (Fin j → ℤ)) (dd : (Fin j → ℤ) → K),
      (∀ m, dd m ∈ G.pc m ∧ dd m ∈ Subring.closure (generatingSet p (A : Set K) e Q y W)) ∧
      (∀ m ∉ t, dd m = 0) ∧ z = ∑ m ∈ t, dd m := by
  classical
  set N := Subring.closure (generatingSet p (A : Set K) e Q y W) with hNdef
  let H : Set K := {h | h ∈ N ∧ IsHomogeneous G h}
  have step1 : ∀ x ∈ H, ∀ z ∈ AddSubgroup.closure H, x * z ∈ AddSubgroup.closure H := by
    intro x hx z hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz' => exact AddSubgroup.subset_closure ⟨N.mul_mem hx.1 hz'.1, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_mul hx.2 hz'.2⟩
    | zero => rw [mul_zero]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [mul_neg]; exact AddSubgroup.neg_mem _ ha
  have step2 : ∀ x ∈ AddSubgroup.closure H, ∀ z ∈ AddSubgroup.closure H, x * z ∈ AddSubgroup.closure H := by
    intro x hx z hz
    induction hx using AddSubgroup.closure_induction with
    | mem x hx' => exact step1 x hx' z hz
    | zero => rw [zero_mul]; exact AddSubgroup.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact AddSubgroup.add_mem _ ha hb
    | neg a _ ha => rw [neg_mul]; exact AddSubgroup.neg_mem _ ha
  let Sb : Subring K :=
    { carrier := AddSubgroup.closure H
      mul_mem' := fun ha hb => step2 _ ha _ hb
      one_mem' := AddSubgroup.subset_closure ⟨N.one_mem, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_one G⟩
      add_mem' := fun ha hb => AddSubgroup.add_mem _ ha hb
      zero_mem' := AddSubgroup.zero_mem _
      neg_mem' := fun ha => AddSubgroup.neg_mem _ ha }
  have hX : generatingSet p (A : Set K) e Q y W ⊆ Sb := by
    intro x hx
    have hxN : x ∈ N := Subring.subset_closure hx
    rcases hx with (((⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨s, cc, hcc, rfl⟩ := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.exists_eq_sum_component_of_mem hGA ha
      show (∑ l ∈ s, cc l) ^ p ∈ AddSubgroup.closure H
      rw [sum_pow_char]
      refine AddSubgroup.sum_mem _ fun l _ => AddSubgroup.subset_closure ⟨?_, ?_⟩
      · exact Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨cc l, (hcc l).2, rfl⟩)))
      · exact Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_pow ⟨l, (hcc l).1⟩ p
    · exact AddSubgroup.subset_closure ⟨hxN, hQ a ha⟩
    · exact AddSubgroup.subset_closure ⟨hxN, hy i⟩
    · exact AddSubgroup.subset_closure ⟨hxN, hW i⟩
  have hle : (N : Set K) ⊆ AddSubgroup.closure H := Subring.closure_le.2 hX
  have dec : ∀ z ∈ AddSubgroup.closure H, ∃ (t : Finset (Fin j → ℤ)) (dd : (Fin j → ℤ) → K),
      (∀ m, dd m ∈ G.pc m ∧ dd m ∈ N) ∧ (∀ m ∉ t, dd m = 0) ∧ z = ∑ m ∈ t, dd m := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem h hh =>
      obtain ⟨l, hl⟩ := hh.2
      refine ⟨{l}, fun m => if m = l then h else 0, fun m => ?_, fun m hm => ?_, ?_⟩
      · by_cases hm : m = l
        · subst hm; simp only [if_true]; exact ⟨hl, hh.1⟩
        · simp only [hm, if_false]; exact ⟨Submodule.zero_mem _, N.zero_mem⟩
      · simp only [Finset.mem_singleton] at hm; simp [hm]
      · simp
    | zero => exact ⟨∅, fun _ => 0, fun m => ⟨Submodule.zero_mem _, N.zero_mem⟩, fun _ _ => rfl, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨t, d1, hd1, hd10, rfl⟩ := iha
      obtain ⟨t', d2, hd2, hd20, rfl⟩ := ihb
      refine ⟨t ∪ t', fun m => d1 m + d2 m, fun m => ⟨Submodule.add_mem _ (hd1 m).1 (hd2 m).1,
        N.add_mem (hd1 m).2 (hd2 m).2⟩, fun m hm => ?_, ?_⟩
      · simp only [Finset.mem_union, not_or] at hm; simp [hd10 m hm.1, hd20 m hm.2]
      · rw [Finset.sum_add_distrib,
          Finset.sum_subset Finset.subset_union_left (fun m _ hm => hd10 m hm),
          Finset.sum_subset Finset.subset_union_right (fun m _ hm => hd20 m hm)]
    | neg a _ iha =>
      obtain ⟨t, d1, hd1, hd10, rfl⟩ := iha
      refine ⟨t, fun m => -d1 m, fun m => ⟨Submodule.neg_mem _ (hd1 m).1, N.neg_mem (hd1 m).2⟩,
        fun m hm => by simp [hd10 m hm], ?_⟩
      rw [Finset.sum_neg_distrib]
  exact fun z hz => dec z (hle hz)
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem pow_mem_component (G : Desingularization.LogRegularModels.TorusGrading k K j) {x : K} {l : Fin j → ℤ} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem exists_finite_subset_mem_closure_generatingSet (q : ℕ) {B : Set K} {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) {z : K} (hz : z ∈ Subring.closure (generatingSet q B e Q y W)) :
    ∃ F : Set K, F.Finite ∧ F ⊆ B ∧ z ∈ Subring.closure (generatingSet q F e Q y W) := by
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with (((⟨a, ha, rfl⟩ | hx) | hx) | hx)
    · exact ⟨{a}, Set.finite_singleton a, Set.singleton_subset_iff.2 ha,
        Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨a, rfl, rfl⟩)))⟩
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subring.subset_closure (Or.inl (Or.inl (Or.inr hx)))⟩
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subring.subset_closure (Or.inl (Or.inr hx))⟩
    · exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subring.subset_closure (Or.inr hx)⟩
  | zero => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subring.zero_mem _⟩
  | one => exact ⟨∅, Set.finite_empty, Set.empty_subset _, Subring.one_mem _⟩
  | add a b _ _ iha ihb =>
    obtain ⟨F, hF, hFB, ha⟩ := iha
    obtain ⟨F', hF', hFB', hb⟩ := ihb
    refine ⟨F ∪ F', hF.union hF', Set.union_subset hFB hFB', Subring.add_mem _ ?_ ?_⟩
    · exact Subring.closure_mono (generatingSet_mono q Set.subset_union_left e Q y W) ha
    · exact Subring.closure_mono (generatingSet_mono q Set.subset_union_right e Q y W) hb
  | neg a _ iha =>
    obtain ⟨F, hF, hFB, ha⟩ := iha
    exact ⟨F, hF, hFB, Subring.neg_mem _ ha⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨F, hF, hFB, ha⟩ := iha
    obtain ⟨F', hF', hFB', hb⟩ := ihb
    refine ⟨F ∪ F', hF.union hF', Set.union_subset hFB hFB', Subring.mul_mem _ ?_ ?_⟩
    · exact Subring.closure_mono (generatingSet_mono q Set.subset_union_left e Q y W) ha
    · exact Subring.closure_mono (generatingSet_mono q Set.subset_union_right e Q y W) hb

theorem exists_mul_pow_mem_closure_generatingSet_of_mem_away (hB : LocalizationAxioms k) (q : ℕ) {A : Subalgebra k K} {b : K} (hb : b ∈ A) (hb0 : b ≠ 0)
    {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) {z : K}
    (hz : z ∈ Subring.closure (generatingSet q (away A b : Set K) e Q y W)) :
    ∃ n : ℕ, z * (b ^ n) ^ q ∈ Subring.closure (generatingSet q (A : Set K) e Q y W) := by
  set N := Subring.closure (generatingSet q (A : Set K) e Q y W)
  have hbp : ∀ m : ℕ, (b ^ m) ^ q ∈ N := fun m =>
    Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨b ^ m, A.pow_mem hb m, rfl⟩)))
  let Nb : Subring K :=
    { carrier := {z | ∃ n : ℕ, z * (b ^ n) ^ q ∈ N}
      mul_mem' := by
        rintro x x' ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : x * x' * (b ^ (n + m)) ^ q = (x * (b ^ n) ^ q) * (x' * (b ^ m) ^ q) := by ring
        rw [this]; exact N.mul_mem hn hm
      one_mem' := ⟨0, by simpa using N.one_mem⟩
      add_mem' := by
        rintro x x' ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        have : (x + x') * (b ^ (n + m)) ^ q =
            (x * (b ^ n) ^ q) * (b ^ m) ^ q + (x' * (b ^ m) ^ q) * (b ^ n) ^ q := by ring
        rw [this]; exact N.add_mem (N.mul_mem hn (hbp m)) (N.mul_mem hm (hbp n))
      zero_mem' := ⟨0, by simpa using N.zero_mem⟩
      neg_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, by rw [neg_mul]; exact N.neg_mem hn⟩ }
  have hX : generatingSet q (away A b : Set K) e Q y W ⊆ Nb := by
    intro x hx
    rcases hx with (((⟨a, ha, rfl⟩ | hx) | hx) | hx)
    · obtain ⟨n, hn⟩ := (hB.mem_away hb hb0).1 ha
      exact ⟨n, by rw [← mul_pow, mul_comm]; exact Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, hn, rfl⟩)))⟩
    · exact ⟨0, by rw [pow_zero, one_pow, mul_one]; exact Subring.subset_closure (Or.inl (Or.inl (Or.inr hx)))⟩
    · exact ⟨0, by rw [pow_zero, one_pow, mul_one]; exact Subring.subset_closure (Or.inl (Or.inr hx))⟩
    · exact ⟨0, by rw [pow_zero, one_pow, mul_one]; exact Subring.subset_closure (Or.inr hx)⟩
  exact Subring.closure_le.2 hX hz

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem exists_isHomogeneous_isUnitIn_mul_pow_mem_closure (hB : LocalizationAxioms k) (G : Desingularization.LogRegularModels.TorusGrading k K j) (p : ℕ) [Fact p.Prime] [CharP K p] {A R : Subalgebra k K}
    (hGA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (hQ : ∀ a ∈ Q, IsHomogeneous G (laurentMonomial e a)) (hy : ∀ i, IsHomogeneous G (y i))
    (hW : ∀ i, IsHomogeneous G (W i)) {x : K} (hx : IsHomogeneous G x)
    (hxR : x ∈ Subring.closure (generatingSet p (R : Set K) e Q y W)) :
    ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ x * h ^ p ∈ Subring.closure (generatingSet p (A : Set K) e Q y W) := by
  classical
  obtain ⟨F, hF, hFR, hxF⟩ := exists_finite_subset_mem_closure_generatingSet p e Q y W hxR
  obtain ⟨b, hbA, hbU, hFb⟩ := hB.spread hR hF hFR
  have hb0 : b ≠ 0 := hbU.2.1
  have hx' : x ∈ Subring.closure (generatingSet p (away A b : Set K) e Q y W) :=
    Subring.closure_mono (generatingSet_mono p hFb e Q y W) hxF
  obtain ⟨n, hn⟩ := exists_mul_pow_mem_closure_generatingSet_of_mem_away hB p hbA hb0 e Q y W hx'
  obtain ⟨s, cc, hcc, hsum⟩ := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.exists_eq_sum_component_of_mem hGA (A.pow_mem hbA n)
  obtain ⟨w, hw⟩ := hx
  have hsplit : x * (b ^ n) ^ p = ∑ l ∈ s, x * cc l ^ p := by
    rw [hsum, sum_pow_char, Finset.mul_sum]
  have hinj : Set.InjOn (fun l : Fin j → ℤ => w + p • l) (s : Set (Fin j → ℤ)) := by
    intro l1 _ l2 _ h
    have h' : p • l1 = p • l2 := add_left_cancel h
    exact smul_right_injective (Fin j → ℤ) (Nat.Prime.ne_zero Fact.out) h'
  have hcomp := mem_of_sum_mem_of_isHomogeneous G (exists_sum_component_of_mem_closure_generatingSet G p hGA e Q y W hQ hy hW) s (fun l => w + p • l) hinj
    (fun l => x * cc l ^ p) (fun l _ => G.mul _ _ _ _ hw (pow_mem_component G (hcc l).1 p)) (hsplit ▸ hn)
  have hRl : IsLocalSubring R := (hB.spec_iff.1 hR).1
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hex : ∃ l ∈ s, Desingularization.LogRegularModels.IsUnitIn R (cc l) := by
    by_contra hno
    push Not at hno
    have h1 := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.sum_mem_nonUnits hB hRl s cc (fun l hl => ⟨hAR (hcc l).2, hno l hl⟩)
    rw [← hsum] at h1
    exact h1.2 (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isUnitIn_pow hbU n)
  obtain ⟨l, hl, hlU⟩ := hex
  exact ⟨cc l, (hcc l).2, ⟨l, (hcc l).1⟩, hlU, hcomp l hl⟩

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem exists_isHomogeneous_away_subset_closure_generatingSet (hB : LocalizationAxioms k) (G : Desingularization.LogRegularModels.TorusGrading k K j) (p : ℕ) [Fact p.Prime] [CharP K p] (sb : Finset k)
    (hsb : ∀ c : k, ∃ a : k → k, c = ∑ i ∈ sb, a i ^ p * i) {A R : Subalgebra k K}
    (hGA : G.IsInvariant A) (hR : R ∈ Desingularization.LogRegularModels.spec A) (T : Finset K) (hT : Algebra.adjoin k (T : Set K) = A)
    (hTh : ∀ t ∈ T, IsHomogeneous G t) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (hQ : ∀ a ∈ Q, IsHomogeneous G (laurentMonomial e a)) (hy : ∀ i, IsHomogeneous G (y i))
    (hW : ∀ i, IsHomogeneous G (W i)) (hL : (R : Set K) ⊆ Subring.closure (generatingSet p (R : Set K) e Q y W)) :
    ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ ∀ f ∈ A, f * h ≠ 0 →
      (away A (f * h) : Set K) ⊆ Subring.closure (generatingSet p (away A (f * h) : Set K) e Q y W) := by
  classical
  set X : Finset K := T ∪ sb.image (algebraMap k K) with hXdef
  have hXA : ∀ x ∈ X, x ∈ A ∧ IsHomogeneous G x := by
    intro x hx
    rcases Finset.mem_union.1 hx with ht | hi
    · exact ⟨hT ▸ Algebra.subset_adjoin ht, hTh x ht⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hi
      refine ⟨A.algebraMap_mem i, 0, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ G.one
  have hAR : A ≤ R := (hB.spec_iff.1 hR).2.1
  have hx : ∀ x ∈ X, ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧
      x * h ^ p ∈ Subring.closure (generatingSet p (A : Set K) e Q y W) := fun x hx =>
    exists_isHomogeneous_isUnitIn_mul_pow_mem_closure hB G p hGA hR e Q y W hQ hy hW (hXA x hx).2 (hL (hAR (hXA x hx).1))
  choose! hh hhA hhH hhU hhN using hx
  refine ⟨∏ x ∈ X, hh x, A.prod_mem fun x hx => hhA x hx, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_prod X hh hhH,
    Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isUnitIn_prod X hh hhU, ?_⟩
  intro f hf hs0
  set s := f * ∏ x ∈ X, hh x with hsdef
  have hsA : s ∈ A := A.mul_mem hf (A.prod_mem fun x hx => hhA x hx)
  have hAs : A ≤ away A s := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.le_away A s
  have hNN : Subring.closure (generatingSet p (A : Set K) e Q y W) ≤
      Subring.closure (generatingSet p (away A s : Set K) e Q y W) :=
    Subring.closure_mono (generatingSet_mono p (fun z hz => hAs hz) e Q y W)
  have hf0 : f ≠ 0 := left_ne_zero_of_mul hs0
  have hinv : ∀ x ∈ X, (hh x)⁻¹ ∈ away A s := by
    intro x hxX
    have hP : hh x * ∏ z ∈ X.erase x, hh z ≠ 0 := by
      rw [Finset.mul_prod_erase X hh hxX]; exact right_ne_zero_of_mul hs0
    have hx0 : hh x ≠ 0 := left_ne_zero_of_mul hP
    have hE0 : ∏ z ∈ X.erase x, hh z ≠ 0 := right_ne_zero_of_mul hP
    have : (hh x)⁻¹ = (f * ∏ z ∈ X.erase x, hh z) * s⁻¹ := by
      rw [hsdef, ← Finset.mul_prod_erase X hh hxX]
      field_simp
    rw [this]
    exact (away A s).mul_mem ((away A s).mul_mem (hAs hf)
      ((away A s).prod_mem fun z hz => hAs (hhA z (Finset.mem_of_mem_erase hz))))
      (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.inv_mem_away A s)
  set N' := Subring.closure (generatingSet p (away A s : Set K) e Q y W) with hN'
  have hxN : ∀ x ∈ X, x ∈ N' := by
    intro x hxX
    have hx0 : hh x ≠ 0 := (hhU x hxX).2.1
    have : x = (x * hh x ^ p) * ((hh x)⁻¹) ^ p := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
    rw [this]
    exact N'.mul_mem (hNN (hhN x hxX)) (Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, hinv x hxX, rfl⟩))))
  have hk : ∀ cc : k, algebraMap k K cc ∈ N' := by
    intro cc
    obtain ⟨a, ha⟩ := hsb cc
    rw [ha, map_sum]
    refine N'.sum_mem fun i hi => ?_
    rw [map_mul, map_pow]
    exact N'.mul_mem (Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, (away A s).algebraMap_mem (a i), rfl⟩))))
      (hxN _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
  let Na : Subalgebra k K := { N'.toSubsemiring with algebraMap_mem' := hk }
  have hANa : A ≤ Na := by
    rw [← hT]
    exact Algebra.adjoin_le (fun t ht => hxN t (Finset.mem_union_left _ ht))
  have hsinv : s⁻¹ ∈ Na := by
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
    have : s⁻¹ = s ^ (p - 1) * (s⁻¹) ^ p := by
      obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ (s⁻¹), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs0, one_pow,
        one_mul]
    rw [this]
    exact N'.mul_mem (N'.pow_mem (hANa hsA) _)
      (Subring.subset_closure (Or.inl (Or.inl (Or.inl ⟨_, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.inv_mem_away A s, rfl⟩))))
  exact fun z hz => Desingularization.LogResolution.BirationalAlgebra.GradingProperties.away_le_of_inv_mem hANa hsinv hz

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}

theorem isHomogeneous_zpow (G : Desingularization.LogRegularModels.TorusGrading k K j) {x : K} (hx : IsHomogeneous G x) (n : ℤ) : IsHomogeneous G (x ^ n) := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_pow hx m
  | negSucc m => rw [zpow_negSucc]; exact Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_inv (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_pow hx _)

theorem isHomogeneous_laurentMonomial (G : Desingularization.LogRegularModels.TorusGrading k K j) {r : ℕ} (e : Fin r → Kˣ) (he : ∀ i, IsHomogeneous G (e i : K)) (a : Fin r → ℤ) :
    IsHomogeneous G (laurentMonomial e a) := by
  unfold laurentMonomial
  rw [Units.coe_prod]
  refine Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_prod _ _ fun i _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  exact isHomogeneous_zpow G (he i) _

theorem exists_isHomogeneous_isUnitIn_mul_mem (hGr : GradingProperties k) (G : Desingularization.LogRegularModels.TorusGrading k K j) {A R : Subalgebra k K} (hGA : G.IsInvariant A)
    (hR : R ∈ Desingularization.LogRegularModels.spec A) {T1 : Set K} (hT1 : T1.Finite) (hT1R : T1 ⊆ R) (hh : ∀ x ∈ T1, IsHomogeneous G x) :
    ∃ f ∈ A, IsHomogeneous G f ∧ Desingularization.LogRegularModels.IsUnitIn R f ∧ ∀ x ∈ T1, f * x ∈ A := by
  classical
  have hx : ∀ x ∈ T1, ∃ h ∈ A, IsHomogeneous G h ∧ Desingularization.LogRegularModels.IsUnitIn R h ∧ h * x ∈ A := by
    intro x hxT
    obtain ⟨h, hA, hH, hU, hm⟩ := hGr.denom (S := {1}) hGA hR
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_one G) (hh x hxT)
      (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.mem_spanIn_singleton_one_iff.2 (hT1R hxT))
    exact ⟨h, hA, hH, hU, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.mem_spanIn_singleton_one_iff.1 hm⟩
  choose! hd hdA hdH hdU hdm using hx
  set X := hT1.toFinset
  refine ⟨∏ x ∈ X, hd x, A.prod_mem fun x hx => hdA x (hT1.mem_toFinset.1 hx),
    Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_prod X hd fun x hx => hdH x (hT1.mem_toFinset.1 hx),
    Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isUnitIn_prod X hd fun x hx => hdU x (hT1.mem_toFinset.1 hx), fun x hxT => ?_⟩
  have hxX : x ∈ X := hT1.mem_toFinset.2 hxT
  rw [← Finset.mul_prod_erase X hd hxX, mul_comm (hd x), mul_assoc]
  exact A.mul_mem (A.prod_mem fun z hz => hdA z (hT1.mem_toFinset.1 (Finset.mem_of_mem_erase hz))) (hdm x hxT)

section
variable {R : Subalgebra k K} {πR : Set K} (C : LogCoordinatesFFinite R πR)

theorem laurentMonomial_mem {a : Fin C.r → ℤ} (ha : a ∈ C.Q) : laurentMonomial C.e a ∈ R := by
  by_cases h0 : a = 0
  · rw [h0, LogChartNearPoint.laurentMonomial_zero]; exact R.one_mem
  · have : laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R := by
      rw [C.maxl]; exact Submodule.subset_span (Or.inl ⟨a, ha, h0, rfl⟩)
    exact this.1

theorem parameters_mem (i : Fin C.c) : C.y i ∈ R := by
  have : C.y i ∈ Desingularization.LogRegularModels.nonUnits R := by rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact this.1

theorem residueFieldPBasisLift_mem (i : Fin C.d) : C.W i ∈ R := C.res.1 i

end
end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.HomogeneousGeneratingSet

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.HomogeneousGeneratingSet

universe u

def LogCoordinatesGenerate (k : Type u) [Field k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (R : Subalgebra k K), IsPoint R → ∀ C : LogCoordinatesFFinite R (π R), IsGeneratedByPthPowersAndMonomials R C.e C.Q C.y C.W

theorem logCoordinatesGenerate_of_logCoordPBasisTaylorIntegral {k : Type u} [Field k] (h : LogCoordPBasisTaylorIntegral k) : LogCoordinatesGenerate k :=
  fun K _ _ π R hR C => (h K π R hR C).1

theorem homogeneousLogChartOfHomogeneousGenerators_of_logCoordinatesGenerate (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hGP : LogCoordinatesGenerate k) : HomogeneousLogChartOfHomogeneousGenerators k := by
  intro K _ _ j G π A R hA hGA hR hSx C heh hyh hWh
  obtain ⟨S, hSf, hSh, hS⟩ := hSx
  have hB := Desingularization.LogResolution.BirationalAlgebra.localizationAxioms k
  have hGr : GradingProperties k := Desingularization.LogResolution.BirationalAlgebra.gradingProperties (k := k) hB
  have hCK : CharP K p := (Algebra.charP_iff k K p).1 inferInstance
  have hq : ringExpChar K = p := ringExpChar.eq K p
  obtain ⟨a₀, ha₀, hord, hrad⟩ := C.bdry
  have hrad' : Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial C.e a₀} := hrad
  have hAR : A ≤ R := LogChartNearPoint.le_of_mem_spec hB hR
  have hL : (R : Set K) ⊆ Subring.closure (generatingSet p (R : Set K) C.e C.Q C.y C.W) := by
    have := hGP K π R ⟨A, hA, hR⟩ C
    unfold IsGeneratedByPthPowersAndMonomials at this; rw [hq] at this; exact this
  have hQh : ∀ a ∈ C.Q, IsHomogeneous G (laurentMonomial C.e a) := fun a _ => isHomogeneous_laurentMonomial G C.e heh a
  obtain ⟨T, hTf, hTh, hTA⟩ := hGr.gens hGA hA.1
  obtain ⟨sb, hsb⟩ := exists_finset_span_pow_of_frobeniusFinite k p
  obtain ⟨h, hhA, hhH, hhU, hgen⟩ := exists_isHomogeneous_away_subset_closure_generatingSet hB G p sb hsb hGA hR hTf.toFinset
    (by rw [hTf.coe_toFinset]; exact hTA.symm) (fun t ht => hTh t (hTf.mem_toFinset.1 ht))
    C.e C.Q C.y C.W hQh hyh hWh hL
  have hm0R : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀
  have hm0 : laurentMonomial C.e a₀ ≠ 0 := LogChartNearPoint.laurentMonomial_ne_zero _ _
  have hSR : S ⊆ R := fun x hx => hAR (hS.1 hx)
  have hπR : π R = Desingularization.LogRegularModels.spanIn R S := hS.2 R hR
  have h1 : ∀ x ∈ S, ∃ n : ℕ, x ^ n / laurentMonomial C.e a₀ ∈ R := by
    intro x hx
    have hxr : x ∈ Desingularization.LogRegularModels.radical R (π R) :=
      ⟨hSR hx, 1, by rw [pow_one, hπR, LogChartNearPoint.spanIn_spanIn]; exact Submodule.subset_span hx⟩
    rw [hrad'] at hxr
    obtain ⟨-, n, hn⟩ := hxr
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hn
    refine ⟨n, ?_⟩
    have ha' : (a : K) * laurentMonomial C.e a₀ = x ^ n := ha
    rw [← ha', mul_div_assoc, div_self hm0, mul_one]; exact a.2
  choose! nn hnn using h1
  have h2 : laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical R (π R) := by
    rw [hrad']; exact ⟨hm0R, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, N, hN⟩ := h2
  have hN2 : laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R S := by
    have := (congrArg (fun X => laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R X) hπR).mp hN
    rwa [LogChartNearPoint.spanIn_spanIn] at this
  obtain ⟨h1, h1A, h1H, h1U, h1m⟩ := hGr.denom hGA hR hSh (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_pow (hQh a₀ ha₀) N) hN2
  obtain ⟨Gf, hGf, -⟩ := C.fg.exists_minimal_closure_eq
  let T1 : Set K := (laurentMonomial C.e '' (Gf : Set (Fin C.r → ℤ))) ∪ Set.range C.y ∪ Set.range C.W ∪
    (fun x => x ^ nn x / laurentMonomial C.e a₀) '' S
  have hT1f : T1.Finite :=
    (((Gf.finite_toSet.image _).union (Set.finite_range _)).union (Set.finite_range _)).union (hSf.image _)
  have hT1R : T1 ⊆ R := by
    rintro x (((⟨g, hg, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact laurentMonomial_mem C (hGf ▸ AddSubmonoid.subset_closure hg)
    · exact parameters_mem C i
    · exact residueFieldPBasisLift_mem C i
    · exact hnn x hx
  have hT1h : ∀ x ∈ T1, IsHomogeneous G x := by
    rintro x (((⟨g, hg, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨x, hx, rfl⟩)
    · exact hQh g (hGf ▸ AddSubmonoid.subset_closure hg)
    · exact hyh i
    · exact hWh i
    · show IsHomogeneous G (x ^ nn x / laurentMonomial C.e a₀)
      rw [div_eq_mul_inv]
      exact Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_mul (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_pow (hSh x hx) _) (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_inv (hQh a₀ ha₀))
  obtain ⟨f1, f1A, f1H, f1U, hf1⟩ := exists_isHomogeneous_isUnitIn_mul_mem hGr G hGA hR hT1f hT1R hT1h
  have hfA : f1 * h1 ∈ A := A.mul_mem f1A h1A
  have hsA : f1 * h1 * h ∈ A := A.mul_mem hfA hhA
  have hsU : Desingularization.LogRegularModels.IsUnitIn R (f1 * h1 * h) := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isUnitIn_mul (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isUnitIn_mul f1U h1U) hhU
  have hs0 : f1 * h1 * h ≠ 0 := hsU.2.1
  have hBc := hB.away_chart hA hsA hs0
  have hAs : A ≤ away A (f1 * h1 * h) := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.le_away A _
  have hsi := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.inv_mem_away A (f1 * h1 * h)
  have hf0 : f1 ≠ 0 := f1U.2.1
  have hh10 : h1 ≠ 0 := h1U.2.1
  have hh0 : h ≠ 0 := hhU.2.1
  have hf1i : f1⁻¹ ∈ away A (f1 * h1 * h) := by
    have : f1⁻¹ = h1 * h * (f1 * h1 * h)⁻¹ := by field_simp
    rw [this]; exact (away A _).mul_mem ((away A _).mul_mem (hAs h1A) (hAs hhA)) hsi
  have hh1i : h1⁻¹ ∈ away A (f1 * h1 * h) := by
    have : h1⁻¹ = f1 * h * (f1 * h1 * h)⁻¹ := by field_simp
    rw [this]; exact (away A _).mul_mem ((away A _).mul_mem (hAs f1A) (hAs hhA)) hsi
  have hT1s : ∀ x ∈ T1, x ∈ away A (f1 * h1 * h) := by
    intro x hx
    have : x = (f1 * x) * f1⁻¹ := by field_simp
    rw [this]; exact (away A _).mul_mem (hAs (hf1 x hx)) hf1i
  have hQs : ∀ a ∈ C.Q, laurentMonomial C.e a ∈ away A (f1 * h1 * h) :=
    LogChartNearPoint.laurentMonomial_mem_of_closure_eq _ _ hGf fun g hg => hT1s _ (Or.inl (Or.inl (Or.inl ⟨g, hg, rfl⟩)))
  refine ⟨f1 * h1 * h, hsA, Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_mul (Desingularization.LogResolution.BirationalAlgebra.GradingProperties.isHomogeneous_mul f1H h1H) hhH, hsU, a₀, hBc.1, C.fg,
    C.sat, C.gen, ⟨?_, ?_⟩, C.dim, ha₀, hord, ?_⟩
  · exact LogChartNearPoint.monomialSubalgebra_le _ _ _ _ _ hQs (fun i => hT1s _ (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))
      (fun i => hT1s _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  · unfold IsGeneratedByPthPowersAndMonomials; rw [hq]; exact hgen (f1 * h1) hfA hs0
  · intro R' hR'
    rw [hBc.2] at hR'
    have hR'A := hR'.1
    have hAR' : A ≤ R' := LogChartNearPoint.le_of_mem_spec hB hR'A
    have hsR' : away A (f1 * h1 * h) ≤ R' := Desingularization.LogResolution.BirationalAlgebra.GradingProperties.away_le_of_inv_mem hAR' hR'.2.2.2
    have hSR' : S ⊆ R' := fun x hx => hAR' (hS.1 hx)
    have hm0' : laurentMonomial C.e a₀ ∈ R' := hsR' (hQs a₀ ha₀)
    rw [hS.2 R' hR'A, LogChartNearPoint.radical_spanIn]
    refine LogChartNearPoint.radical_eq_of_subset_radical hSR' (Set.singleton_subset_iff.2 hm0') ?_ ?_
    · intro x hx
      refine ⟨hSR' hx, nn x, Submodule.mem_span_singleton.2
        ⟨⟨x ^ nn x / laurentMonomial C.e a₀, hsR' (hT1s _ (Or.inr ⟨x, hx, rfl⟩))⟩, ?_⟩⟩
      show x ^ nn x / laurentMonomial C.e a₀ * laurentMonomial C.e a₀ = x ^ nn x
      exact div_mul_cancel₀ _ hm0
    · intro x hx
      rw [Set.mem_singleton_iff] at hx; subst hx
      refine ⟨hm0', N, ?_⟩
      have h1R' : h1 * laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn R' S := (hB.span_local.1 h1m) R' hR'A
      have hi : h1⁻¹ ∈ R' := hsR' hh1i
      have h3 : h1⁻¹ * (h1 * laurentMonomial C.e a₀ ^ N) ∈ Desingularization.LogRegularModels.spanIn R' S := by
        have := Submodule.smul_mem (Submodule.span R' S) (⟨h1⁻¹, hi⟩ : R') h1R'
        exact this
      rwa [← mul_assoc, inv_mul_cancel₀ hh10, one_mul] at h3

theorem goodPointHasLogChartRing_of_logCoordinatesGenerate (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hGP : LogCoordinatesGenerate k) : GoodPointHasLogChartRing k := by
  intro K _ _ π A R hA hR hSx C
  obtain ⟨S, hSf, hS⟩ := hSx
  obtain ⟨s, hsA, -, hsU, a₀, h⟩ := homogeneousLogChartOfHomogeneousGenerators_of_logCoordinatesGenerate k p hGP K (trivialGrading k K) π A R hA
    (trivialGrading_isInvariant A) hR ⟨S, hSf, fun f _ => isHomogeneous_trivialGrading f, hS⟩ C (fun _ => isHomogeneous_trivialGrading _) (fun _ => isHomogeneous_trivialGrading _)
    (fun _ => isHomogeneous_trivialGrading _)
  exact ⟨s, hsA, hsU, a₀, h⟩

theorem goodPointHasLogChartRing_of_logCoordPBasisTaylorIntegral (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hLA : LogCoordPBasisTaylorIntegral k) : GoodPointHasLogChartRing k :=
  goodPointHasLogChartRing_of_logCoordinatesGenerate k p (logCoordinatesGenerate_of_logCoordPBasisTaylorIntegral hLA)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
