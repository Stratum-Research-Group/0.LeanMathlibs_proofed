import Desingularization.LogResolution.PurelyInseparableApproximation.GenericPointRetraction
import Desingularization.CompleteValuedFields.UltrametricSeminorm
open MvPowerSeries

universe u v
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {V : Type v} [AddCommGroup V] [Module P V]

def spanInitialSegment {d : ℕ} (e : Fin d → V) (i : Fin d) : Submodule P V := Submodule.span P (e '' {j | j < i})

lemma spanInitialSegment_castSucc {d : ℕ} (e : Fin (d + 1) → V) (j : Fin d) :
    spanInitialSegment (P := P) e j.castSucc = spanInitialSegment (P := P) (fun i : Fin d => e i.castSucc) j := by
  unfold spanInitialSegment; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, ?_⟩, ?_, ?_⟩
    · have : (i : ℕ) < j := hi; omega
    · show (⟨i, _⟩ : Fin d) < j; exact hi
    · rfl
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, rfl⟩

lemma spanInitialSegment_last {d : ℕ} (e : Fin (d + 1) → V) :
    spanInitialSegment (P := P) e (Fin.last d) = Submodule.span P (Set.range fun i : Fin d => e i.castSucc) := by
  unfold spanInitialSegment; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Fin.lt_last_iff_ne_last.1 hi |> fun h => Fin.val_lt_last h⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩

theorem exists_orthogonal_basis_of_sphericallyComplete (hP : Desingularization.AbsorbingWords.SphericallyComplete P) {ν : V → ℝ} (h : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := P) ν) :
    ∀ (d : ℕ) (e : Fin d → V), ∃ f : Fin d → V,
      Submodule.span P (Set.range f) = Submodule.span P (Set.range e) ∧
      (∀ i, f i - e i ∈ spanInitialSegment (P := P) e i) ∧
      (∀ i, spanInitialSegment (P := P) f i = spanInitialSegment (P := P) e i) ∧
      ∀ (c : Fin d → P) (i : Fin d), ‖c i‖ * ν (f i) ≤ ν (∑ j, c j • f j) := by
  intro d
  induction d with
  | zero => intro e; exact ⟨e, rfl, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ d ih =>
    intro e
    obtain ⟨f', hf'span, hf'fl, hf'Fl, hf'⟩ := ih (fun i => e i.castSucc)
    set W := Submodule.span P (Set.range (fun i : Fin d => e i.castSucc))
    obtain ⟨s₀, hs₀, hmin⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_mem_forall_le_of_isSphericallyCompleteOn h W (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isSphericallyCompleteOn_span hP h d _) (e (Fin.last d))
    set g := e (Fin.last d) - s₀
    have hmin' : ∀ s ∈ W, ν g ≤ ν (g - s) := fun s hs => by
      have := hmin (s₀ + s) (W.add_mem hs₀ hs)
      simpa [g, sub_sub] using this
    refine ⟨Fin.snoc f' g, ?_, ?_, ?_, ?_⟩
    · ext y
      rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_span_range_iff_exists_add_smul_last, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_span_range_iff_exists_add_smul_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hf'span]
      constructor
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w - a • s₀, W.sub_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w + a • s₀, W.add_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, spanInitialSegment_last]
        have : g - e (Fin.last d) = -s₀ := by simp only [g]; abel
        rw [this]; exact W.neg_mem hs₀
      · rw [Fin.snoc_castSucc, spanInitialSegment_castSucc]; exact hf'fl j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [spanInitialSegment_last, spanInitialSegment_last]; simp only [Fin.snoc_castSucc]; exact hf'span
      · rw [spanInitialSegment_castSucc, spanInitialSegment_castSucc]; simp only [Fin.snoc_castSucc]; exact hf'Fl j
    · intro c i
      have hsum : ∑ j, c j • (Fin.snoc f' g : Fin (d + 1) → V) j =
          (∑ j : Fin d, c j.castSucc • f' j) + c (Fin.last d) • g := by
        rw [Fin.sum_univ_castSucc]; simp
      have hW : (∑ j : Fin d, c j.castSucc • f' j) ∈ W := by
        rw [← hf'span]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hsum, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_add_smul_eq_max_of_forall_le h W g hmin' _ hW]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        exact (hf' (fun j => c j.castSucc) i).trans (le_max_left _ _)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

def boundedSeries (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] :
    Submodule E (MvPowerSeries σ E) where
  carrier := {f | HasBoundedCoeffs f}
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  smul_mem' a _ hf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul a hf

lemma isUltrametricSeminorm_supNorm_boundedSeries : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := E) (fun f : boundedSeries σ E => Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ E)) where
  add x y := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le x.2 y.2
  smul a x := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul a x.2

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
