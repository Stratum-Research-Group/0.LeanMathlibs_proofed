import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.OrthonormalSystem
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OrthonormalReduction

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type} [Fintype σ] [DecidableEq σ]

def monomial (u : σ → E) (e : σ → ℕ) : E := ∏ m, u m ^ e m

def basis (u : σ → E) (q : ℕ) (I : σ → Fin q) : E := monomial u fun m => (I m : ℕ)

lemma monomial_add (u : σ → E) (e f : σ → ℕ) : monomial u (e + f) = monomial u e * monomial u f := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

lemma monomial_smul (u : σ → E) (q : ℕ) (e : σ → ℕ) : monomial u (q • e) = monomial u e ^ q := by
  simp only [monomial, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow, ← pow_mul]
  exact Finset.prod_congr rfl fun m _ => by rw [mul_comm]

lemma eq_of_transport {q : ℕ} {T T' : Type} [Fintype T] [Fintype T'] {β : T → E} {γ : T' → E}
    {F : Set E} (h : OrthonormalSystem q β F) (e : T ≃ T') (he : ∀ t, γ (e t) = β t) : OrthonormalSystem q γ F := by
  have hs : ∀ a : T' → E, ∑ t', γ t' * a t' ^ q = ∑ t, β t * a (e t) ^ q := by
    intro a; rw [← Equiv.sum_comp e]; simp [he]
  refine ⟨fun t' => ?_, fun t' => ?_, fun x => ?_, fun a t' => ?_, fun x hx a ha t' => ?_⟩
  · rw [← e.apply_symm_apply t', he]; exact h.le1 _
  · rw [← e.apply_symm_apply t', he]; exact h.mem _
  · obtain ⟨a, ha⟩ := h.span x
    refine ⟨fun t' => a (e.symm t'), ?_⟩
    rw [hs]; simpa using ha
  · rw [hs]; simpa using h.orth (fun t => a (e t)) (e.symm t')
  · rw [hs] at ha
    simpa using h.comp x hx (fun t => a (e t)) ha (e.symm t')

def splitEquiv (q r : ℕ) (hq : 0 < q) : (σ → Fin q) × (σ → Fin r) ≃ (σ → Fin (q * r)) where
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

lemma eq_on_base {u : σ → E} (hu : IsOrthogonalBasis p u) : OrthonormalSystem (p ^ 1) (basis u p) (⊤ : Subfield E) := by
  have hle : ∀ m, ‖u m‖ ≤ 1 := (hu.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2
  refine ⟨fun I => ?_, fun _ => trivial, fun x => ?_, fun a J => ?_, fun _ _ _ _ _ => trivial⟩
  · simp only [basis, monomial, norm_prod, norm_pow]
    exact Finset.prod_le_one₀ (fun _ _ => by positivity) fun m _ => pow_le_one₀ (norm_nonneg _) (hle m)
  · obtain ⟨a, ha⟩ := hu.1 x
    exact ⟨a, by simpa [basis, monomial] using ha⟩
  · simpa [basis, monomial] using (hu.2 a J).1

lemma eq_on_level {u : σ → E} (hu : IsOrthogonalBasis p u) :
    ∀ N : ℕ, OrthonormalSystem (p ^ (N + 1)) (basis u (p ^ (N + 1))) (⊤ : Subfield E)
  | 0 => eq_of_transport (eq_on_base hu) (Equiv.arrowCongr (Equiv.refl σ) (finCongr (pow_one p).symm))
      fun x => by simp [basis]
  | N + 1 => by
    have h := OrthonormalSystem.prod_mul_pow (eq_on_level hu N) (eq_on_base hu)
    rw [show 1 + (N + 1) = N + 1 + 1 by omega] at h
    have hq : 0 < p ^ (N + 1) := pow_pos hp.out.pos _
    refine eq_of_transport h ((splitEquiv (p ^ (N + 1)) p hq).trans
      (Equiv.arrowCongr (Equiv.refl σ) (finCongr (pow_succ p (N + 1)).symm))) fun x => ?_
    simp only [basis, ← monomial_smul, ← monomial_add]
    congr 1

lemma eq_of_unique {q : ℕ} {T : Type} [Fintype T] {β : T → E} {F : Set E} (h : OrthonormalSystem q β F)
    (N : ℕ) (hqN : q = p ^ N) (a b : T → E)
    (hab : ∑ t, β t * a t ^ q = ∑ t, β t * b t ^ q) : a = b := by
  funext t
  have h1 := h.orth (a - b) t
  have h2 : ∑ t, β t * (a - b) t ^ q = 0 := by
    simp only [Pi.sub_apply, hqN, sub_pow_char_pow, mul_sub, Finset.sum_sub_distrib]
    rw [← hqN, hab, sub_self]
  rw [h2, norm_zero] at h1
  have : ‖(a - b) t‖ ^ q = 0 := le_antisymm h1 (by positivity)
  have := pow_eq_zero_iff (n := q) (by subst hqN; exact (pow_pos hp.out.pos N).ne') |>.1 this
  simpa [sub_eq_zero] using this

end
end Desingularization.SemistableReduction.RegularModels.HullDynamics.TaylorExpansionUniqueness
