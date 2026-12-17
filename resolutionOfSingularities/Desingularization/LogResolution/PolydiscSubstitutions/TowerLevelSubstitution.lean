import Desingularization.LogResolution.PolydiscSubstitutions.ArtinSchreierTowerCoordinates
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

instance instIsDomainPolydiscSeries : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _

lemma isAdmissibleSubst_zero_of_isQuotientPolydisc {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hQ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p W) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 W := isAdmissibleSubst_zero_iff.2 hQ.1

lemma levelCoords_succ (T : ArtinSchreierTower j P) (l : ℕ) : T.levelCoords p (l + 1) =
    fun m => subst (T.levelCoords p l) (subst (artinSchreierSubst p (T.a l) (T.π l) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (T.v (l + 1) m)) := rfl

theorem exists_comp_numLevels_eq_comp (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∀ n l, T.r ≤ l + n → l ≤ T.r → ∀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h →
      ∃ h' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h' ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p T.r) h = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p l) h' := by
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
      obtain ⟨h2', hb2, he2⟩ := exists_comp_subst_artinSchreierSubst_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc (hQ l h2)) (T.π_lt l).2 (T.aut (l + 1))
        (levelCoords_succ T l) hb1
      exact ⟨h2', hb2, he1.trans he2⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] [CharP P p]
open Desingularization.LogResolution.FiberSystems.ArtinSchreierTower Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_finiteDimensional_isSeparable_substImage (T : ArtinSchreierTower j P) (hQ : ∀ l ≤ T.r, Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p (T.levelCoords p l)) :
    ∃ N : IntermediateField (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)),
      FiniteDimensional (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      Algebra.IsSeparable (Subfield.closure (algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ''
        (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))) N ∧
      algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) '' (substImage (T.levelCoords p 0) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ⊆ N := by
  set K := FractionRing (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  set ι := algebraMap (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set B : Subfield K := Subfield.closure (ι '' (substImage (T.levelCoords p T.r) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_polydiscSeries p
  have : CharP K p := charP_of_injective_algebraMap (IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K) p
  have hι := IsFractionRing.injective (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) K
  set S : ℕ → Set K := fun l => ι '' (substImage (T.levelCoords p l) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  set x : ℕ → K := fun l => ι (T.levelCoords p l (T.a l))
  obtain ⟨h0, h1, h2⟩ := Desingularization.NilpotentDerivations.SeparableTowers.subset_adjoin_finiteDimensional_isSeparable_of_root_tower (F := B) p (r := T.r) S x
    (fun y hy => ⟨⟨y, Subfield.subset_closure hy⟩, rfl⟩)
    (fun l hl => by
      rintro y ⟨z, hz, rfl⟩
      have hQl := hQ l hl.le
      obtain ⟨h, hh, rfl⟩ := (mem_substImage (isAdmissible_of_isQuotientPolydisc hQl)).1 hz
      obtain ⟨G, hG, he⟩ := exists_comp_eq_sum_mul_pow (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l) hh
      have hQ1 := hQ (l + 1) hl
      rw [he, map_sum]
      refine sum_mem fun e _ => ?_
      rw [map_mul, map_pow]
      have hxm : x l ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_right _ (Set.mem_singleton _))
      have hgm : ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) (G e)) ∈ Subring.closure (S (l + 1) ∪ {x l}) :=
        Subring.subset_closure (Set.mem_union_left _ ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨G e, hG e, rfl⟩, rfl⟩)
      exact mul_mem hgm (pow_mem hxm _))
    (fun l hl => by
      have hQl := hQ l hl.le
      have hQ1 := hQ (l + 1) hl
      obtain ⟨b, hb, he⟩ := exists_pow_sub_mul_eq_comp (isAdmissibleSubst_zero_of_isQuotientPolydisc hQl) (T.π_lt l).2 (T.aut (l + 1)) (levelCoords_succ T l)
      refine ⟨ι (C (T.π l ^ (p - 1))), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨C (T.π l ^ (p - 1)), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _,
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C _ _).symm⟩, rfl⟩, ι (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (T.levelCoords p (l + 1)) b), ⟨_, (mem_substImage (isAdmissible_of_isQuotientPolydisc hQ1)).2 ⟨b, hb, rfl⟩, rfl⟩,
        ?_, ?_⟩
      · intro h0
        have h1 : (C (T.π l ^ (p - 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := hι (by rw [h0, map_zero])
        have h2 := congrArg constantCoeff h1
        rw [constantCoeff_C, map_zero] at h2
        exact pow_ne_zero _ (T.π_lt l).1 h2
      · simp only [x]
        rw [← map_pow, ← map_mul, ← map_sub, ← map_sub, he, sub_self, map_zero])
  exact ⟨_, h1, h2, h0⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.AdmissiblePullback
