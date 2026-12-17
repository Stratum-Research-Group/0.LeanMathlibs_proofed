import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

theorem sum_castLE_eq_sum_of_eq_zero {β : Type*} [AddCommMonoid β] {N M : ℕ} (hLenLe : N ≤ M) (f : Fin M → β)
    (hf : ∀ l : Fin M, N ≤ (l : ℕ) → f l = 0) : ∑ l : Fin N, f (Fin.castLE hLenLe l) = ∑ l, f l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hLenLe
  rw [Fin.sum_univ_add]
  have hz : ∑ l : Fin d, f (Fin.natAdd N l) = 0 := Finset.sum_eq_zero fun l _ => hf _ (by simp)
  rw [hz, add_zero]; rfl

theorem isOrthonormalFlagBasis_castLE (T : UltrametricSetting p η n n' j) {M N : ℕ} (hLenLe : N ≤ M) {h : Fin M → K}
    {A : Matrix (Fin M) (Fin M) P} (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) :
    IsOrthonormalFlagBasis T (fun l => h (Fin.castLE hLenLe l)) (A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe)) := by
  have hx : ∀ a : Fin N, ∑ l : Fin N, A (Fin.castLE hLenLe a) (Fin.castLE hLenLe l) * η (h (Fin.castLE hLenLe l))
      = ∑ l, A (Fin.castLE hLenLe a) l * η (h l) := fun a =>
    sum_castLE_eq_sum_of_eq_zero hLenLe (fun l => A (Fin.castLE hLenLe a) l * η (h l)) (fun l hl => by
      rw [hOrthonormalFlag.tri _ _ (by rw [Fin.lt_def, Fin.val_castLE]; omega), zero_mul])
  refine ⟨fun a l => hOrthonormalFlag.mem _ _, fun a => hOrthonormalFlag.diag _, fun a l hal => hOrthonormalFlag.tri _ _ ?_, fun a => ?_, ?_⟩
  · rw [Fin.lt_def, Fin.val_castLE, Fin.val_castLE]; exact hal
  · simp only [Matrix.submatrix_apply]; rw [hx a]; exact hOrthonormalFlag.le _
  · intro c hc a
    let c' : Fin M → P := fun b => if hb : (b : ℕ) < N then c ⟨b, hb⟩ else 0
    have hc' : ∀ b, c' b ∈ T.K' := fun b => by
      dsimp only [c']; split_ifs
      · exact hc _
      · exact T.K'.zero_mem
    have hcc : ∀ b : Fin N, c' (Fin.castLE hLenLe b) = c b := fun b => by
      simp [c', b.isLt]
    have hsum : ∑ b : Fin M, c' b * ∑ l, A b l * η (h l) =
        ∑ b : Fin N, c b * ∑ l : Fin N, A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe) b l *
          η (h (Fin.castLE hLenLe l)) := by
      rw [← sum_castLE_eq_sum_of_eq_zero hLenLe (fun b => c' b * ∑ l, A b l * η (h l)) (fun b hb => by
        simp [c', not_lt.2 hb])]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply]; rw [hx b, hcc b]
    have key := hOrthonormalFlag.orth c' hc' (Fin.castLE hLenLe a)
    rw [hsum, hcc a] at key
    exact key

theorem exists_linearIndependent_extend_span (T : UltrametricSetting p η n n' j) {r : ℕ} (h₀ : Fin r → K)
    (hli : LinearIndependent T.K' (fun s => η (h₀ s))) (S : Finset K) :
    ∃ (N : ℕ) (hr : r ≤ N) (w : Fin N → K), (∀ s, w (Fin.castLE hr s) = h₀ s) ∧
      (∀ l : Fin N, r ≤ (l : ℕ) → w l ∈ S) ∧ LinearIndependent T.K' (fun a => η (w a)) ∧
      ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (w a)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨r, le_rfl, h₀, fun s => by simp, fun l hl => absurd l.2 (by omega), hli, by simp⟩
  | insert g S hg ih =>
    obtain ⟨N, hr, w, h1, h2, h3, h4⟩ := ih
    by_cases hin : η g ∈ Submodule.span T.K' (Set.range fun a => η (w a))
    · refine ⟨N, hr, w, h1, fun l hl => Finset.mem_insert_of_mem (h2 l hl), h3, ?_⟩
      intro g' hg'
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact hin
      · exact h4 g' hg'
    · refine ⟨N + 1, hr.trans (Nat.le_succ N), (Fin.snoc w g : Fin (N + 1) → K), ?_, ?_, ?_, ?_⟩
      · intro s
        have hs : Fin.castLE (hr.trans (Nat.le_succ N)) s = Fin.castSucc (Fin.castLE hr s) :=
          Fin.ext rfl
        rw [hs, Fin.snoc_castSucc, h1]
      · intro l hl
        induction l using Fin.lastCases with
        | last => simp [Fin.snoc_last]
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact Finset.mem_insert_of_mem (h2 i (by simpa using hl))
      · have hf : (fun a => η ((Fin.snoc w g : Fin (N + 1) → K) a)) =
            Fin.snoc (fun a => η (w a)) (η g) := by
          funext a
          induction a using Fin.lastCases with
          | last => simp
          | cast i => simp
        rw [hf, linearIndependent_finSnoc]
        exact ⟨h3, hin⟩
      · have hmono : Submodule.span T.K' (Set.range fun a => η (w a)) ≤
            Submodule.span T.K' (Set.range fun a => η ((Fin.snoc w g : Fin (N + 1) → K) a)) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨a, rfl⟩
          exact ⟨a.castSucc, by simp⟩
        intro g' hg'
        rcases Finset.mem_insert.1 hg' with rfl | hg'
        · exact Submodule.subset_span ⟨Fin.last N, by simp⟩
        · exact hmono (h4 g' hg')

theorem exists_isOrthonormalFlagBasis_extend_span (hW : ExistsOrthonormalFlagBasis k p) (T : UltrametricSetting p η n n' j) (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {r : ℕ} (h₀ : Fin r → K)
    (hli : LinearIndependent T.K' (fun s => η (h₀ s))) (S : Finset K) :
    ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P), IsOrthonormalFlagBasis T h A ∧
      (∀ s, h (Fin.castLE hr s) = h₀ s) ∧ (∀ l : Fin M, r ≤ (l : ℕ) → h l ∈ S) ∧
      ∀ g ∈ S, η g ∈ Submodule.span T.K' (Set.range fun a => η (h a)) := by
  obtain ⟨N, hrN, w, h1, h2, h3, h4⟩ := exists_linearIndependent_extend_span T h₀ hli S
  obtain ⟨M, hLenLe, h, A, hOrthonormalFlag, hpre, -⟩ := hW K P η n n' j T hB N w ∅ h3
  refine ⟨N, hrN, fun l => h (Fin.castLE hLenLe l), A.submatrix (Fin.castLE hLenLe) (Fin.castLE hLenLe),
    isOrthonormalFlagBasis_castLE T hLenLe hOrthonormalFlag, ?_, ?_, ?_⟩
  · intro s
    show h (Fin.castLE hLenLe (Fin.castLE hrN s)) = h₀ s
    rw [hpre]; exact h1 s
  · intro l hl
    show h (Fin.castLE hLenLe l) ∈ S
    rw [hpre]; exact h2 l hl
  · intro g hg
    simp only [hpre]
    exact h4 g hg

theorem mem_span_rows_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (l : Fin M) :
    η (h l) ∈ Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m)) := by
  induction l using WellFoundedLT.induction with
  | _ l ih =>
  set V := Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m))
  have hx : (∑ m, A l m * η (h m)) ∈ V := Submodule.subset_span ⟨l, rfl⟩
  have hrest : (∑ m ∈ Finset.univ.erase l, A l m * η (h m)) ∈ V := by
    refine Submodule.sum_mem _ fun m hm => ?_
    rcases lt_trichotomy m l with hlt | heq | hgt
    · exact V.smul_mem (⟨A l m, hOrthonormalFlag.mem l m⟩ : T.K') (ih m hlt)
    · exact absurd heq (Finset.ne_of_mem_erase hm)
    · rw [hOrthonormalFlag.tri l m hgt, zero_mul]; exact V.zero_mem
  have hsplit := Finset.add_sum_erase Finset.univ (fun m => A l m * η (h m)) (Finset.mem_univ l)
  have hd := hOrthonormalFlag.diag l
  have hmem : (A l l)⁻¹ ∈ T.K' := T.K'.inv_mem (hOrthonormalFlag.mem l l)
  have key : η (h l) = (A l l)⁻¹ *
      ((∑ m, A l m * η (h m)) - ∑ m ∈ Finset.univ.erase l, A l m * η (h m)) := by
    rw [← hsplit]; field_simp [hd.2]; ring
  rw [key]
  exact V.smul_mem (⟨(A l l)⁻¹, hmem⟩ : T.K') (V.sub_mem hx hrest)

theorem exists_bounded_coords_of_isOrthonormalFlagBasis (T : UltrametricSetting p η n n' j) {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hOrthonormalFlag : IsOrthonormalFlagBasis T h A) (z : P) (hz : z ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    ∃ c : Fin M → P, (∀ a, c a ∈ T.K' ∧ ‖c a‖ ≤ ‖z‖) ∧ z = ∑ a, c a * ∑ l, A a l * η (h l) := by
  have hle : Submodule.span T.K' (Set.range fun a => η (h a)) ≤
      Submodule.span T.K' (Set.range fun a => ∑ m, A a m * η (h m)) :=
    Submodule.span_le.2 (by rintro _ ⟨l, rfl⟩; exact mem_span_rows_of_isOrthonormalFlagBasis T hOrthonormalFlag l)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hle hz)
  have hz' : z = ∑ a, (c a : P) * ∑ l, A a l * η (h l) := by
    rw [← hc]; rfl
  refine ⟨fun a => (c a : P), fun a => ⟨(c a).2, ?_⟩, hz'⟩
  rw [hz']
  exact hOrthonormalFlag.orth (fun a => (c a : P)) (fun a => (c a).2) a

end
end Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring
