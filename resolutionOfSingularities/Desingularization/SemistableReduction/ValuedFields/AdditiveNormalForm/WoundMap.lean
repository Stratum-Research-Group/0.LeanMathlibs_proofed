import Desingularization.SemistableReduction.ValuedFields.AdditiveNormalForm.WoundOfMap
open Finset MvPolynomial Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm

lemma map_aeval {κ R S : Type u} [CommRing κ] [CommRing R] [CommRing S] [Algebra κ R] [Algebra κ S]
    (f : R →+* S) (hf : f.comp (algebraMap κ R) = algebraMap κ S) {σ : Type*} (x : σ → R)
    (q : MvPolynomial σ κ) : f (aeval x q) = aeval (fun i => f (x i)) q := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left, hf]
  rfl

lemma isWound_map {p : ℕ} [Fact p.Prime] (hBasicTower : basicTower.{u}) (hCharacterExtension : characterExtension.{u})
    (hSplitCharacter : splitCharacter.{u} p) (hPA : IsAnisotropicPolynomial.{u} p) {κ κ' : Type u} [Field κ] [Field κ']
    [CharP κ p] (φ : κ →+* κ') {j e m : ℕ} {u : Fin j → κ} (b : Fin e → κ')
    (J : Set (MvPolynomial (Fin m) κ)) (hu : IsPullback p u) (hu' : IsPullback p (Sum.elim (fun s => φ (u s)) b))
    (hJ : BoundedDegree J) (hW : IsWound J) : IsWound (MvPolynomial.map φ '' J) := by
  intro γ hγ h0
  obtain ⟨hmo, hUT, hsub, -, -⟩ := hBasicTower
  obtain ⟨mo, hgood⟩ := hmo m
  let F := SeparableClosure κ'
  let ψ : κ' →+* F := algebraMap κ' F
  let _ : Algebra κ (Polynomial F) := ((Polynomial.C.comp ψ).comp φ).toAlgebra
  let _ : Algebra κ F := (ψ.comp φ).toAlgebra
  have : CharP κ' p := charP_of_injective_ringHom φ.injective p
  have hst : Stabilizer (algebraMap κ (Polynomial F)) J γ := by
    refine ⟨hγ.1, ?_⟩
    have := hγ.2
    rw [ext_comp] at this
    exact this
  have hF : IsPullback p (Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s))) := by
    have h := separable (K := κ') (L := F) hu'
    have e : (fun s => algebraMap κ' F (Sum.elim (fun s => φ (u s)) b s)) =
        Sum.elim (fun s => (ψ.comp φ) (u s)) (fun s => ψ (b s)) := by
      funext s; cases s <;> rfl
    rw [e] at h
    exact h
  have hcomp0 : (Polynomial.constantCoeff : Polynomial F →+* F).comp (algebraMap κ (Polynomial F)) =
      algebraMap κ F := by
    refine RingHom.ext fun c => ?_
    change Polynomial.constantCoeff (Polynomial.C (ψ (φ c))) = ψ (φ c)
    simp
  have claim : ∀ (n : ℕ) (T : Tower κ m n), ∀ g ∈ T.image (Polynomial F),
      Stabilizer (algebraMap κ (Polynomial F)) J g → g.map Polynomial.constantCoeff = 1 → g = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro T g hg hgst hg0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨x, hx⟩ := hg
      change T.S.map (aeval x) = g at hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      rw [hx0, range_zero] at hx
      exact hx.symm
    obtain ⟨c, hcC, hcne, hcS, -⟩ := hCharacterExtension κ m n T J mo hgood hn hJ hW
    have hc0 := hcS (Polynomial F) g hg hgst
    obtain ⟨r, e', T', d, α, hr, hre, ha, hchar, hR⟩ := hSplitCharacter κ m n T c hcC hcne
    obtain ⟨hIm, hval⟩ := hR (Polynomial F)
    set y : Fin r → Polynomial F := fun l => aeval (entry g) (T'.ξ (Fin.castAdd e' l)) with hydef
    have hadd : addOne p d α y = 0 := by rw [← hval g hg]; exact hc0
    have hy0 : ∀ l, Polynomial.constantCoeff (y l) = 0 := by
      intro l
      rw [hydef]
      simp only
      rw [map_aeval _ hcomp0]
      have : (fun i : Fin m × Fin m => Polynomial.constantCoeff (entry g i)) = entry (1 : Matrix (Fin m) (Fin m) F) := by
        funext i
        have := congrFun (congrFun hg0 i.1) i.2
        simpa [entry] using this
      rw [this]
      exact charpoly_one T _ (hchar l) F
    let eq := MvPolynomial.uniqueAlgEquiv F (PUnit : Type)
    let α' : Fin r → ℕ → F := fun l i => (ψ.comp φ) (α l i)
    have ha' : Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.IsAnisotropic p d α' := fun x hx => isAnisotropic_of_trivial (ψ.comp φ) hu (fun s => ψ (b s)) hF d α ha x hx
    let f : Fin r → MvPolynomial PUnit F := fun l => eq.symm (y l)
    have hf : addOne p d α' f = 0 := by
      apply eq.injective
      rw [map_zero, ← hadd]
      simp only [addOne, map_sum, map_mul, map_pow, f, AlgEquiv.apply_symm_apply, AlgEquiv.commutes]
      rfl
    have hcc : ∀ l, constantCoeff (f l) = 0 := by
      intro l
      rw [← MvPolynomial.eval_zero]
      show MvPolynomial.eval₂ (RingHom.id F) (0 : PUnit.{1} → F) (eq.symm (y l)) = 0
      rw [MvPolynomial.eval₂_uniqueAlgEquiv_symm, Pi.zero_apply, Polynomial.eval₂_id,
        ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.constantCoeff_apply, hy0 l]
    have hf0 := hPA F r d α' ha' PUnit f hf hcc
    have hyz : ∀ l, y l = 0 := by
      intro l
      have := congrFun hf0 l
      simp only [f, Pi.zero_apply] at this
      have h2 := congrArg eq this
      rwa [AlgEquiv.apply_symm_apply, map_zero] at h2
    obtain ⟨T'', hT''⟩ := hsub κ m r e' T'
    have hgT'' : g ∈ T''.image (Polynomial F) := by
      rw [hT'' (Polynomial F)]
      exact ⟨hIm.symm ▸ hg, hyz⟩
    exact ih e' (by omega) T'' g hgT'' hgst hg0
  obtain ⟨n, T, hT⟩ := hUT κ m
  have hγT : γ ∈ T.image (Polynomial F) := by rw [hT (Polynomial F)]; exact hγ.1
  rw [coeff_zero_eq] at h0
  exact claim n T γ hγT hst h0

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AnisotropicForm
