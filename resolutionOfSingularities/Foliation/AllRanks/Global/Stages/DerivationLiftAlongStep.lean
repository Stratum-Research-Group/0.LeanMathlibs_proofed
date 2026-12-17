import Foliation.AllRanks.Global.Stages.StageDataStep
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse

noncomputable section

namespace Foliation.AllRanks.Global.Stages.DerivationLift

open Resolution Polynomial

universe u v

section PDer

variable {E : Type u} [Field E]

def IsDerivationAlong {M : Type v} [CommRing M] (π : M →+* E) (d : M → E) : Prop :=
  (∀ a b, d (a + b) = d a + d b) ∧ ∀ a b, d (a * b) = π a * d b + π b * d a

def DerivationAlongUnique {M M' : Type v} [CommRing M] [CommRing M'] (σ : M →+* M') (π' : M' →+* E) : Prop :=
  ∀ d : M' → E, DerivationLift.IsDerivationAlong π' d → (∀ f, d (σ f) = 0) → ∀ x, d x = 0

def HasTangentLift {M : Type v} [CommRing M] (Δ : DerivationDatum M) (π : M →+* E) (θ : E → E) : Prop :=
  ∃ Th : Fin Δ.rank → M, (∀ m, π (Δ.action Th m) = θ (π m)) ∧ ∀ f ∈ Δ.ideal, Δ.action Th f ∈ Δ.ideal

theorem isDerivationAlong_sub {M : Type v} [CommRing M] {π : M →+* E} {d₁ d₂ : M → E} (h₁ : DerivationLift.IsDerivationAlong π d₁)
    (h₂ : DerivationLift.IsDerivationAlong π d₂) : DerivationLift.IsDerivationAlong π (fun m => d₁ m - d₂ m) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · dsimp only; rw [h₁.1, h₂.1]; ring
  · dsimp only; rw [h₁.2, h₂.2]; ring

theorem isDerivationAlong_comp {M : Type v} [CommRing M] (π : M →+* E) {R : Type*} [CommRing R] [Algebra R E]
    (θ : Derivation R E E) : DerivationLift.IsDerivationAlong π (fun m => θ (π m)) := by
  refine ⟨fun a b => by dsimp only; rw [_root_.map_add, _root_.map_add], fun a b => ?_⟩
  dsimp only
  rw [_root_.map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem act_zero {M : Type v} [CommRing M] (Δ : DerivationDatum M) (η : Fin Δ.rank → M) : Δ.action η 0 = 0 := by
  unfold DerivationDatum.action; simp

theorem act_add {M : Type v} [CommRing M] (Δ : DerivationDatum M) (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f + g) = Δ.action η f + Δ.action η g := by
  unfold DerivationDatum.action; simp [mul_add, Finset.sum_add_distrib]

theorem act_mul {M : Type v} [CommRing M] (Δ : DerivationDatum M) (η : Fin Δ.rank → M) (f g : M) :
    Δ.action η (f * g) = f * Δ.action η g + g * Δ.action η f := by
  unfold DerivationDatum.action
  simp only [Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem isDerivationAlong_act {M : Type v} [CommRing M] (π : M →+* E) (Δ : DerivationDatum M) (η : Fin Δ.rank → M) :
    DerivationLift.IsDerivationAlong π (fun m => π (Δ.action η m)) := by
  refine ⟨fun a b => by dsimp only; rw [act_add, _root_.map_add], fun a b => ?_⟩
  dsimp only
  rw [DerivationLift.act_mul, _root_.map_add, _root_.map_mul, _root_.map_mul]

theorem hasTangentLift_baseChange {M M' : Type v} [CommRing M] [CommRing M'] (Δ : DerivationDatum M) (σ : M →+* M')
    (D' : Fin Δ.rank → IntDerivation M') (hC : Δ.CompatibleDerivations σ D') (π : M →+* E) (π' : M' →+* E) (hπ : ∀ f, π' (σ f) = π f)
    (hU : DerivationAlongUnique σ π') {R : Type*} [CommRing R] [Algebra R E] (θ : Derivation R E E)
    (h : HasTangentLift Δ π θ) : HasTangentLift (Δ.baseChange σ D') π' θ := by
  obtain ⟨Th, hTh, hR⟩ := h
  have hσ : ∀ f, (Δ.baseChange σ D').action (fun i => σ (Th i)) (σ f) = σ (Δ.action Th f) := by
    intro f
    show ∑ i, σ (Th i) * D' i (σ f) = σ (∑ i, Th i * Δ.derivation i f)
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hC i f, _root_.map_mul]
  refine ⟨fun i => σ (Th i), fun m => ?_, fun f hf => ?_⟩
  · have h0 : ∀ f, π' ((Δ.baseChange σ D').action (fun i => σ (Th i)) (σ f)) - θ (π' (σ f)) = 0 := by
      intro f; rw [hσ f, hπ, hπ, hTh f, sub_self]
    have hd := hU _ (isDerivationAlong_sub (isDerivationAlong_act π' (Δ.baseChange σ D') (fun i => σ (Th i))) (isDerivationAlong_comp π' θ))
      h0 m
    exact sub_eq_zero.1 hd
  · have hf' : f ∈ Ideal.span (σ '' (Δ.ideal : Set M)) := hf
    clear hf
    show (Δ.baseChange σ D').action (fun i => σ (Th i)) f ∈ Δ.ideal.map σ
    induction hf' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      rw [hσ g]; exact Ideal.mem_map_of_mem σ (hR g hg)
    | zero => rw [act_zero]; exact Ideal.zero_mem _
    | add x y _ _ hx hy => rw [act_add]; exact Ideal.add_mem _ hx hy
    | smul a x hxm hx =>
      rw [smul_eq_mul, DerivationLift.act_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ a hx) (Ideal.mul_mem_right _ _ hxm)

theorem derivationAlongUnique_away {M : Type v} [CommRing M] (h : M) (π' : Localization.Away h →+* E)
    (hh : π' (algebraMap M (Localization.Away h) h) ≠ 0) :
    DerivationAlongUnique (algebraMap M (Localization.Away h)) π' := by
  intro d hd h0 x
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) x
  have hpow : ∀ k : ℕ, d (algebraMap M (Localization.Away h) (h ^ k)) = 0 := fun k => h0 _
  have key := IsLocalization.mk'_spec (Localization.Away h) a (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)
  have e1 := congrArg d key
  rw [hd.2, hpow, mul_zero, zero_add, h0] at e1
  simp only at e1
  rcases mul_eq_zero.1 e1 with h1 | h1
  · exfalso; rw [_root_.map_pow, _root_.map_pow] at h1; exact hh (pow_eq_zero_iff'.1 h1).1
  · exact h1

theorem isDerivationAlong_pow {M : Type v} [CommRing M] {π : M →+* E} {d : M → E} (hd : DerivationLift.IsDerivationAlong π d) (x : M) :
    ∀ n : ℕ, d (x ^ (n + 1)) = ((n + 1 : ℕ) : E) * π x ^ n * d x := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hd.2, ih, _root_.map_pow]
    push_cast; ring

theorem isDerivationAlong_one {M : Type v} [CommRing M] {π : M →+* E} {d : M → E} (hd : DerivationLift.IsDerivationAlong π d) : d 1 = 0 := by
  have h := hd.2 1 1
  rw [mul_one, _root_.map_one, one_mul] at h
  linear_combination -h

theorem derivationAlongUnique_adjoinRoot {M : Type v} [CommRing M] (e : ℕ) (he : 1 ≤ e) (F : M)
    (π' : AdjoinRoot (X ^ e - Polynomial.C F : M[X]) →+* E) (heE : (e : E) ≠ 0)
    (hS : π' (AdjoinRoot.root (X ^ e - Polynomial.C F : M[X])) ≠ 0) :
    DerivationAlongUnique (algebraMap M (AdjoinRoot (X ^ e - Polynomial.C F : M[X]))) π' := by
  intro d hd h0
  set S := AdjoinRoot.root (X ^ e - Polynomial.C F : M[X])
  have hSe : S ^ e = algebraMap M _ F := by
    have h := AdjoinRoot.eval₂_root (X ^ e - Polynomial.C F : M[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at h
    rw [sub_eq_zero] at h
    exact h
  have hdS : d S = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    have h1 := isDerivationAlong_pow hd S m
    rw [hSe, h0] at h1
    have h2 : ((m + 1 : ℕ) : E) * π' S ^ m ≠ 0 := mul_ne_zero heE (pow_ne_zero _ hS)
    exact (mul_eq_zero.1 h1.symm).resolve_left h2
  intro x
  have hx : x ∈ Algebra.adjoin M {S} := by
    rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hdS
  | algebraMap r => exact h0 r
  | add x y _ _ hx hy => rw [hd.1, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [hd.2, hx, hy, mul_zero, mul_zero, add_zero]

end PDer

end Foliation.AllRanks.Global.Stages.DerivationLift

end
