import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.RingGenerators
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.UltrametricOrthogonality
open MvPowerSeries

universe u v
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {V : Type v} [AddCommGroup V] [Module P V]

def flagSpace {d : ℕ} (e : Fin d → V) (i : Fin d) : Submodule P V := Submodule.span P (e '' {j | j < i})

lemma flag_castSucc {d : ℕ} (e : Fin (d + 1) → V) (j : Fin d) :
    flagSpace (P := P) e j.castSucc = flagSpace (P := P) (fun i : Fin d => e i.castSucc) j := by
  unfold flagSpace; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, ?_⟩, ?_, ?_⟩
    · have : (i : ℕ) < j := hi; omega
    · show (⟨i, _⟩ : Fin d) < j; exact hi
    · rfl
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, rfl⟩

lemma flag_last {d : ℕ} (e : Fin (d + 1) → V) :
    flagSpace (P := P) e (Fin.last d) = Submodule.span P (Set.range fun i : Fin d => e i.castSucc) := by
  unfold flagSpace; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Fin.lt_last_iff_ne_last.1 hi |> fun h => Fin.val_lt_last h⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩

theorem isOrthogonal_flag (hP : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete P) {ν : V → ℝ} (h : UltrametricNorm (P := P) ν) :
    ∀ (d : ℕ) (e : Fin d → V), ∃ f : Fin d → V,
      Submodule.span P (Set.range f) = Submodule.span P (Set.range e) ∧
      (∀ i, f i - e i ∈ flagSpace (P := P) e i) ∧
      (∀ i, flagSpace (P := P) f i = flagSpace (P := P) e i) ∧
      ∀ (c : Fin d → P) (i : Fin d), ‖c i‖ * ν (f i) ≤ ν (∑ j, c j • f j) := by
  intro d
  induction d with
  | zero => intro e; exact ⟨e, rfl, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ d ih =>
    intro e
    obtain ⟨f', hf'span, hf'fl, hf'Fl, hf'⟩ := ih (fun i => e i.castSucc)
    set W := Submodule.span P (Set.range (fun i : Fin d => e i.castSucc))
    obtain ⟨s₀, hs₀, hmin⟩ := attains_min h W (span_sphere hP h d _) (e (Fin.last d))
    set g := e (Fin.last d) - s₀
    have hmin' : ∀ s ∈ W, ν g ≤ ν (g - s) := fun s hs => by
      have := hmin (s₀ + s) (W.add_mem hs₀ hs)
      simpa [g, sub_sub] using this
    refine ⟨Fin.snoc f' g, ?_, ?_, ?_, ?_⟩
    · ext y
      rw [mem_span_snoc, mem_span_snoc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hf'span]
      constructor
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w - a • s₀, W.sub_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w + a • s₀, W.add_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, flag_last]
        have : g - e (Fin.last d) = -s₀ := by simp only [g]; abel
        rw [this]; exact W.neg_mem hs₀
      · rw [Fin.snoc_castSucc, flag_castSucc]; exact hf'fl j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [flag_last, flag_last]; simp only [Fin.snoc_castSucc]; exact hf'span
      · rw [flag_castSucc, flag_castSucc]; simp only [Fin.snoc_castSucc]; exact hf'Fl j
    · intro c i
      have hsum : ∑ j, c j • (Fin.snoc f' g : Fin (d + 1) → V) j =
          (∑ j : Fin d, c j.castSucc • f' j) + c (Fin.last d) • g := by
        rw [Fin.sum_univ_castSucc]; simp
      have hW : (∑ j : Fin d, c j.castSucc • f' j) ∈ W := by
        rw [← hf'span]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hsum, isOrtho_of_min h W g hmin' _ hW]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        exact (hf' (fun j => c j.castSucc) i).trans (le_max_left _ _)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

def boundedSubmodule (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] :
    Submodule E (MvPowerSeries σ E) where
  carrier := {f | IsBounded f}
  add_mem' := hasBoundedCoeffs_add
  zero_mem' := hasBoundedCoeffs_zero
  smul_mem' a _ hf := hasBoundedCoeffs_smul a hf

lemma not_bddAbove : UltrametricNorm (P := E) (fun f : boundedSubmodule σ E => supNorm (f : MvPowerSeries σ E)) where
  add x y := supNorm_add_le x.2 y.2
  smul a x := supNorm_smul a x.2

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.FlagBases
