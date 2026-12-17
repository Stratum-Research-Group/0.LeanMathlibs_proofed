import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltIdeal.BoundednessConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnsModP
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnLocus
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section
open Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization

variable {p : ℕ} [hp : Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n))
  (γ : Fin χ.n → ℕ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord (l : Fin χ.n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S := Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)}) (χ.C.coord l)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus (m : Fin s) : Set (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S) := ⋃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltCoordZeroLocus p χ.C l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff (m : Fin s) (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) :
    (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m ↔ ∃ l ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ x.asIdeal := by
  refine Set.mem_iUnion₂.trans ?_
  simp only [exists_prop]
  exact exists_congr fun l => and_congr_right fun _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_zeroLocus_globalSection_iff x _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_comap_of_mem (m : Fin s) (Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) {l : Fin χ.n} (hl : l ∈ L m) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ Q) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.MeetsColumnModP (p := p) χ.C L m (Q.comap (Ideal.Quotient.mk _)) := by
  refine ⟨l, hl, ?_, hQ⟩
  rw [Ideal.mem_comap, map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_prime_eq_zero]
  exact Q.zero_mem

variable {X χ L γ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.eq_of_mem_column_of_mem (h : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) (m : Fin s)
    {l l' : Fin χ.n} (hl : l ∈ L m) (hl' : l' ∈ L m) (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ x.asIdeal) (hx' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l' ∈ x.asIdeal) :
    l = l' := by
  classical
  obtain ⟨H, -, hHP, ⟨l'', hl'', -, htH⟩, hmin, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_minimal_prime_meeting_one_column X χ L γ h _ m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_comap_of_mem X χ L m _ hl hx)
  have hx'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l'' ∈ x.asIdeal := hHP htH
  have key : ∀ j ∈ L m, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ j ∈ x.asIdeal → j = l'' := by
    intro j hj hxj
    by_contra hne
    obtain ⟨Q, hQ, hQx, hjQ, hnQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_prime_separating_coords χ.C tb x.asIdeal j l'' hne hxj hx''
    exact hnQ (hmin _ (Ideal.comap_isPrime _ _) (Ideal.comap_mono hQx) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_comap_of_mem X χ L m Q hj hjQ) htH)
  exact (key l hl hx).trans (key l' hl' hx').symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.column_disjoint_at_point (h : χ.IsStrictWithColours X L γ) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p χ.S) (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) {m m' : Fin s}
    (hmm : m ≠ m') {l : Fin χ.n} (hl : l ∈ L m) (hl' : l ∈ L m') (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltCoord X χ l ∈ x.asIdeal) : False := by
  obtain ⟨H, -, hHP, ⟨l'', hl'', hpH, htH⟩, -, hno⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_minimal_prime_meeting_one_column X χ L γ h _ m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_comap_of_mem X χ L m _ hl hx)
  have e : l'' = l := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.eq_of_mem_column_of_mem h tb x m hl'' hl (hHP htH) hx
  subst e
  exact hno m' (Ne.symm hmm) ⟨l'', hl', hpH, htH⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_generization_separating_columns (h : χ.IsStrictWithColours X L γ) (x : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S)) {m m' : Fin s} (hmm : m' ≠ m)
    (hxm : (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m) :
    ∃ x' : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p χ.S), x'.asIdeal ≤ x.asIdeal ∧
      (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m ∧ (show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.tiltSpec p χ.S from x') ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.tiltColumnLocus X χ L m' := by
  obtain ⟨l, hl, hx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m x).1 hxm
  obtain ⟨H, hHp, hHP, ⟨l'', hl'', hpH, htH⟩, -, hno⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.exists_minimal_prime_meeting_one_column X χ L γ h _ m (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.meetsColumnModP_comap_of_mem X χ L m _ hl hx)
  have hpH' : Ideal.span {((p : ℕ) : χ.S)} ≤ H := (Ideal.span_singleton_le_iff_mem _).2 hpH
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.quotientPoint _ H hpH', ?_, ?_, ?_⟩
  · change H.map _ ≤ _
    calc H.map (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : χ.S)})) ≤
        (x.asIdeal.comap (Ideal.Quotient.mk _)).map (Ideal.Quotient.mk _) := Ideal.map_mono hHP
      _ = x.asIdeal := Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m _).2 ⟨l'', hl'', Ideal.mem_map_of_mem _ htH⟩
  · intro hc
    obtain ⟨j, hj, hjx⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.mem_tiltColumnLocus_iff X χ L m' _).1 hc
    have : χ.C.coord j ∈ H := by
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.comap_quotientPoint _ H hpH']; exact hjx
    exact hno m' hmm ⟨j, hj, hpH, this⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.ColumnLocus
