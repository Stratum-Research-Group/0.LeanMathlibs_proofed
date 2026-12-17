import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthonormalPowerBasis
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.OrthonormalPowerBasis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]

def basisMonomial (u : σ → E) (e : σ → ℕ) : E := ∏ m, u m ^ e m

def boxBasis (u : σ → E) (q : ℕ) (I : σ → Fin q) : E := basisMonomial u fun m => (I m : ℕ)

lemma basisMonomial_add (u : σ → E) (e f : σ → ℕ) : basisMonomial u (e + f) = basisMonomial u e * basisMonomial u f := by
  simp [basisMonomial, pow_add, Finset.prod_mul_distrib]

lemma basisMonomial_smul (u : σ → E) (q : ℕ) (e : σ → ℕ) : basisMonomial u (q • e) = basisMonomial u e ^ q := by
  simp only [basisMonomial, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow, ← pow_mul]
  exact Finset.prod_congr rfl fun m _ => by rw [mul_comm]

lemma isOrthonormalPowBasis_of_equiv {q : ℕ} {T T' : Type} [Fintype T] [Fintype T'] {β : T → E} {γ : T' → E}
    {F : Set E} (h : IsOrthonormalPowBasis q β F) (e : T ≃ T') (he : ∀ t, γ (e t) = β t) : IsOrthonormalPowBasis q γ F := by
  have hs : ∀ a : T' → E, ∑ t', γ t' * a t' ^ q = ∑ t, β t * a (e t) ^ q := by
    intro a
    rw [← Equiv.sum_comp e]
    simp [he]
  refine ⟨fun t' => ?_, fun t' => ?_, fun x => ?_, fun a t' => ?_, fun x hx a ha t' => ?_⟩
  · rw [← e.apply_symm_apply t', he]
    exact h.le1 _
  · rw [← e.apply_symm_apply t', he]
    exact h.mem _
  · obtain ⟨a, ha⟩ := h.span x
    refine ⟨fun t' => a (e.symm t'), ?_⟩
    rw [hs]
    simpa using ha
  · rw [hs]
    simpa using h.orth (fun t => a (e t)) (e.symm t')
  · rw [hs] at ha
    simpa using h.comp x hx (fun t => a (e t)) ha (e.symm t')

def digitSplitEquiv (q r : ℕ) (hq : 0 < q) : (σ → Fin q) × (σ → Fin r) ≃ (σ → Fin (q * r)) where
  toFun x := fun m => ⟨(x.1 m : ℕ) + q * (x.2 m : ℕ), by
    have h1 := (x.1 m).2; have h2 := (x.2 m).2; nlinarith⟩
  invFun I := (fun m => ⟨(I m : ℕ) % q, Nat.mod_lt _ hq⟩,
    fun m => ⟨(I m : ℕ) / q, Nat.div_lt_of_lt_mul (I m).2⟩)
  left_inv x := by
    refine Prod.ext (funext fun m => Fin.ext ?_) (funext fun m => Fin.ext ?_)
    · simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (x.1 m).2]
    · simp [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (x.1 m).2]
  right_inv I := by
    funext m; exact Fin.ext (by simp [Nat.mod_add_div])

variable {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma isOrthonormalPowBasis_boxBasis_pow_one {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : IsOrthonormalPowBasis (p ^ 1) (boxBasis u p) (⊤ : Subfield E) := by
  have hle : ∀ m, ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2
  refine ⟨fun I => ?_, fun _ => trivial, fun x => ?_, fun a J => ?_, fun _ _ _ _ _ => trivial⟩
  · simp only [boxBasis, basisMonomial, norm_prod, norm_pow]
    exact Finset.prod_le_one₀ (fun _ _ => by positivity)
      fun m _ => pow_le_one₀ (norm_nonneg _) (hle m)
  · obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨a, by simpa [boxBasis, basisMonomial] using ha⟩
  · simpa [boxBasis, basisMonomial] using (hu.2 a J).1

lemma isOrthonormalPowBasis_boxBasis_pow_succ {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    ∀ N : ℕ, IsOrthonormalPowBasis (p ^ (N + 1)) (boxBasis u (p ^ (N + 1))) (⊤ : Subfield E)
  | 0 => isOrthonormalPowBasis_of_equiv (isOrthonormalPowBasis_boxBasis_pow_one hu) (Equiv.arrowCongr (Equiv.refl σ) (finCongr (pow_one p).symm))
      fun x => by simp [boxBasis]
  | N + 1 => by
    have h := IsOrthonormalPowBasis.mul_pow_pow (isOrthonormalPowBasis_boxBasis_pow_succ hu N) (isOrthonormalPowBasis_boxBasis_pow_one hu)
    rw [show 1 + (N + 1) = N + 1 + 1 by omega] at h
    have hq : 0 < p ^ (N + 1) := pow_pos hp.out.pos _
    refine isOrthonormalPowBasis_of_equiv h ((digitSplitEquiv (p ^ (N + 1)) p hq).trans
      (Equiv.arrowCongr (Equiv.refl σ) (finCongr (pow_succ p (N + 1)).symm))) fun x => ?_
    simp only [boxBasis, ← basisMonomial_smul, ← basisMonomial_add]
    congr 1

lemma eq_of_isOrthonormalPowBasis_sum_eq {q : ℕ} {T : Type} [Fintype T] {β : T → E} {F : Set E} (h : IsOrthonormalPowBasis q β F)
    (N : ℕ) (hqN : q = p ^ N) (a b : T → E)
    (hab : ∑ t, β t * a t ^ q = ∑ t, β t * b t ^ q) : a = b := by
  funext t
  have h1 := h.orth (a - b) t
  have h2 : ∑ t, β t * (a - b) t ^ q = 0 := by
    simp only [Pi.sub_apply, hqN, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    rw [← hqN, hab, sub_self]
  rw [h2, norm_zero] at h1
  have h3 : ‖(a - b) t‖ ^ q = 0 := le_antisymm h1 (by positivity)
  have h4 := pow_eq_zero_iff (n := q) (by subst hqN; exact (pow_pos hp.out.pos N).ne') |>.1 h3
  simpa [sub_eq_zero] using h4

end
end Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMap
