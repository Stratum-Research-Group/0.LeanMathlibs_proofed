import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.ArtinSchreierStep
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData

instance instIsDomainSeries : IsDomain (series j P) := NoZeroDivisors.to_isDomain _

lemma of_quotient {W : Fin j → series j P} (hQ : IsQuotient p W) : IsAdmissible 0 W := isAdmissible_zero_iff.2 hQ.1

lemma apply_succ (T : Twist j P) (l : ℕ) : T.invariantDomain p (l + 1) =
    fun m => subst (T.invariantDomain p l) (subst (artinSchreier p (T.a l) (T.π l) : Fin j → series j P) (T.v (l + 1) m)) := rfl

theorem chain_of_le (T : Twist j P) (hQ : ∀ l ≤ T.r, IsQuotient p (T.invariantDomain p l)) :
    ∀ n l, T.r ≤ l + n → l ≤ T.r → ∀ h : series j P, IsBounded h →
      ∃ h' : series j P, IsBounded h' ∧ comparison (T.invariantDomain p T.r) h = comparison (T.invariantDomain p l) h' := by
  intro n
  induction n with
  | zero =>
    intro l h1 h2 h hh
    have : l = T.r := by omega
    subst this
    exact ⟨h, hh, rfl⟩
  | succ n ih =>
    intro l h1 h2 h hh
    rcases eq_or_lt_of_le h2 with e | e
    · subst e
      exact ⟨h, hh, rfl⟩
    · obtain ⟨h1', hb1, he1⟩ := ih (l + 1) (by omega) e h hh
      obtain ⟨h2', hb2, he2⟩ := extensionStep_le (of_quotient (hQ l h2)) (T.π_lt l).2 (T.aut (l + 1))
        (apply_succ T l) hb1
      exact ⟨h2', hb2, he1.trans he2⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TowerData Desingularization.SemistableReduction.RegularModels.HullDynamics.AdmissibleRetraction

theorem isChain (T : Twist j P) (hQ : ∀ l ≤ T.r, IsQuotient p (T.invariantDomain p l)) :
    ∃ N : IntermediateField (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P)))) (FractionRing (series j P)),
      FiniteDimensional (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P)))) N ∧
      Algebra.IsSeparable (Subfield.closure (algebraMap (series j P) (FractionRing (series j P)) ''
        (seriesImage (T.invariantDomain p T.r) : Set (series j P)))) N ∧
      algebraMap (series j P) (FractionRing (series j P)) '' (seriesImage (T.invariantDomain p 0) : Set (series j P)) ⊆ N := by
  set K := FractionRing (series j P)
  set ι := algebraMap (series j P) K
  set B : Subfield K := Subfield.closure (ι '' (seriesImage (T.invariantDomain p T.r) : Set (series j P)))
  have : CharP (series j P) p := charP_powerSeries p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective (series j P) K) p
  have hι := IsFractionRing.injective (series j P) K
  set S : ℕ → Set K := fun l => ι '' (seriesImage (T.invariantDomain p l) : Set (series j P))
  set x : ℕ → K := fun l => ι (T.invariantDomain p l (T.a l))
  obtain ⟨h0, h1, h2⟩ := extension_chain (F := B) p (r := T.r) S x
    (fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, rfl⟩)
    (fun l hl => by
      rintro y ⟨z, hz, rfl⟩
      have hQl := hQ l hl.le
      obtain ⟨h, hh, rfl⟩ := (mem_imageOfIntegers (adjoin_subfield hQl)).1 hz
      obtain ⟨G, hG, he⟩ := extensionStep_lt (of_quotient hQl) (T.π_lt l).2 (T.aut (l + 1)) (apply_succ T l) hh
      have hQ1 := hQ (l + 1) hl
      rw [he, map_sum]
      refine sum_mem fun e _ => ?_
      rw [map_mul, _root_.map_pow]
      have hxm : x l ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
      have hgm : ι (comparison (T.invariantDomain p (l + 1)) (G e)) ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_left _ ⟨_, (mem_imageOfIntegers (adjoin_subfield hQ1)).2 ⟨G e, hG e, rfl⟩, rfl⟩)
      exact mul_mem hgm (pow_mem hxm _))
    (fun l hl => by
      have hQl := hQ l hl.le
      have hQ1 := hQ (l + 1) hl
      obtain ⟨b, hb, he⟩ := extensionStep_root (of_quotient hQl) (T.π_lt l).2 (T.aut (l + 1)) (apply_succ T l)
      refine ⟨ι (C (T.π l ^ (p - 1))), ⟨_, (mem_imageOfIntegers (adjoin_subfield hQ1)).2 ⟨C (T.π l ^ (p - 1)), hasBoundedCoeffs_C _,
        (comp_C _ _).symm⟩, rfl⟩, ι (comparison (T.invariantDomain p (l + 1)) b), ⟨_, (mem_imageOfIntegers (adjoin_subfield hQ1)).2 ⟨b, hb, rfl⟩, rfl⟩,
        ?_, ?_⟩
      · intro h0
        have h1 : (C (T.π l ^ (p - 1)) : series j P) = 0 := hι (by rw [h0, _root_.map_zero])
        have h2 := congrArg constantCoeff h1
        rw [constantCoeff_C, _root_.map_zero] at h2
        exact pow_ne_zero _ (T.π_lt l).1 h2
      · simp only [x]
        rw [← _root_.map_pow, ← map_mul, ← map_sub, ← map_sub, he, sub_self, _root_.map_zero])
  exact ⟨_, h1, h2, h0⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FiniteTower
