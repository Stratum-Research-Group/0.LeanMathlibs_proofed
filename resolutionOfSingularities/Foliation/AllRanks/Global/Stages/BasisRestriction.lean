import Mathlib

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Matrix

theorem exists_basis_restriction {R M'' : Type*} [CommRing R] [CommRing M''] [Nontrivial M'']
    (τ : R →+* M'') (hτ : Function.Surjective τ) {r r0 r' : ℕ} (hr : r = r0 + 1)
    (Gs : Set (Fin r → R)) (h0G : (0 : Fin r → R) ∈ Gs)
    (hclos : ∀ η ∈ Gs, ∀ ζ ∈ Gs, ∀ f : R, f • η + ζ ∈ Gs)
    (ρ1 : (Fin r → R) → (Fin r' → M''))
    (honto : ∀ η' : Fin r' → M'', ∃ η ∈ Gs, ρ1 η = η')
    (hsemi : ∀ η ∈ Gs, ∀ ζ ∈ Gs, ∀ f : R, ρ1 (f • η + ζ) = τ f • ρ1 η + ρ1 ζ)
    (xt e s : R) (hker : ∀ η ∈ Gs, ρ1 η = 0 → ∃ n : ℕ, ∃ ζ ∈ Gs, s ^ n • η = xt • ζ)
    (hxt : τ xt = 0) (he : τ e = 1) (hs : ∀ c : M'', τ s * c = 0 → c = 0)
    (d : Fin r → R) (i0 : Fin r) (hd : d i0 = e)
    (hG : ∀ i, e • Pi.single i 1 - d i • Pi.single i0 1 ∈ Gs)
    (hdec : ∀ η ∈ Gs, e • η = ∑ i, η i • (e • Pi.single i 1 - d i • Pi.single i0 1)) :
    ∃ h : r' = r0, IsUnit (Matrix.of (fun (j l : Fin r0) =>
      ρ1 (e • Pi.single (Fin.cast hr.symm ((Fin.cast hr i0).succAbove j)) 1 -
        d (Fin.cast hr.symm ((Fin.cast hr i0).succAbove j)) • Pi.single i0 1)
        (Fin.cast h.symm l))).det := by
  subst hr
  simp only [Fin.cast_eq_self]
  set etat : Fin (r0 + 1) → Fin (r0 + 1) → R := fun i => e • Pi.single i 1 - d i • Pi.single i0 1 with hetat

  have hρ0 : ρ1 0 = 0 := by
    obtain ⟨η, hη, -⟩ := honto 0
    have := hsemi η hη η hη (-1)
    rw [show (-1 : R) • η + η = 0 by simp] at this
    rw [this]; simp
  have hetat0 : etat i0 = 0 := by simp [hetat, hd]

  have hsumG : ∀ {ι : Type} (S : Finset ι) (a : ι → R) (v : ι → Fin (r0 + 1) → R), (∀ i, v i ∈ Gs) →
      (∑ i ∈ S, a i • v i) ∈ Gs ∧ ρ1 (∑ i ∈ S, a i • v i) = ∑ i ∈ S, τ (a i) • ρ1 (v i) := by
    intro ι S a v hv
    classical
    induction S using Finset.induction_on with
    | empty => simpa using ⟨h0G, hρ0⟩
    | insert j S hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      exact ⟨hclos _ (hv j) _ ih.1 _, by rw [hsemi _ (hv j) _ ih.1, ih.2]⟩
  have hsum : ∀ (S : Finset (Fin (r0 + 1))) (a : Fin (r0 + 1) → R),
      (∑ i ∈ S, a i • etat i) ∈ Gs ∧ ρ1 (∑ i ∈ S, a i • etat i) = ∑ i ∈ S, τ (a i) • ρ1 (etat i) :=
    fun S a => hsumG S a etat hG
  set emb : Fin r0 → Fin (r0 + 1) := fun j => i0.succAbove j with hemb
  set Pm : Matrix (Fin r0) (Fin r') M'' := Matrix.of fun j l => ρ1 (etat (emb j)) l with hPm
  have hsplit : ∀ (a : Fin (r0 + 1) → R),
      ρ1 (∑ i, a i • etat i) = ∑ j, τ (a (emb j)) • ρ1 (etat (emb j)) := by
    intro a
    rw [(hsum Finset.univ a).2, Fin.sum_univ_succAbove _ i0, hetat0, hρ0]
    simp [hemb]

  have hspan : Function.Surjective (fun c : Fin r0 → M'' => Pm.vecMul c) := by
    intro v
    obtain ⟨η, hη, rfl⟩ := honto v
    refine ⟨fun j => τ (η (emb j)), ?_⟩
    have h1 : ρ1 (e • η) = ρ1 η := by
      have := hsemi η hη 0 h0G e
      rw [add_zero] at this
      rw [this, he, hρ0, one_smul, add_zero]
    rw [← h1, hdec η hη, hsplit]
    funext l
    simp [Matrix.vecMul, dotProduct, hPm, Finset.sum_apply, mul_comm]

  have hker0 : ∀ c : Fin r0 → M'', Pm.vecMul c = 0 → c = 0 := by
    intro c hc
    choose a ha using fun j => hτ (c j)
    have hmem := hsumG Finset.univ a (fun j => etat (emb j)) (fun j => hG _)
    obtain ⟨n, ζ, -, hζ⟩ := hker _ hmem.1 (by
      rw [hmem.2]; rw [← hc]; funext l
      simp [Matrix.vecMul, dotProduct, hPm, Finset.sum_apply, ha])
    funext k
    have hk := congrArg (fun η => τ (η (emb k))) hζ
    have hne : ∀ j, i0 ≠ emb j := fun j => (Fin.succAbove_ne i0 j).symm
    simp [hetat, hxt, Finset.sum_apply, Pi.single_apply, hemb, Fin.succAbove_right_inj, he, ha,
      (Fin.succAbove_ne i0 _)] at hk
    have : ∀ m : ℕ, τ s ^ m * c k = 0 → c k = 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => intro h; exact ih (hs _ (by rw [← _root_.mul_assoc, ← pow_succ']; exact h))
    exact this n (by simpa using hk)
  have hinj : Function.Injective (fun c : Fin r0 → M'' => Pm.vecMul c) := by
    intro c1 c2 h12
    have := hker0 (c1 - c2) (by simp only at h12; rw [Matrix.sub_vecMul, h12, sub_self])
    exact sub_eq_zero.mp this
  let L := LinearEquiv.ofBijective (Matrix.vecMulLinear Pm) ⟨hinj, hspan⟩
  have hrr : r' = r0 := by
    have := L.finrank_eq
    simp only [Module.finrank_fin_fun] at this
    exact this.symm
  refine ⟨hrr, ?_⟩
  subst hrr
  simp only [Fin.cast_eq_self]
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.vecMul_surjective_iff_isUnit]
  exact hspan

end Foliation.AllRanks.Global.Stages
